/*
 * SPDX-FileCopyrightText: 2025 Stalwart Labs <hello@stalw.art>
 *
 * SPDX-License-Identifier: Apache-2.0 OR MIT
 */

macro_rules! code {
    ($($tokens:tt)*) => {
        ::quote::quote_spanned!(::proc_macro2::Span::mixed_site() => $($tokens)*)
    };
}

mod builder;
mod hasher;
mod switch;

use builder::Mphf;
use hasher::{Case, HashWord, SHORT_KEY_MAX_LEN, Words};
use proc_macro2::{Span, TokenStream, TokenTree};
use quote::ToTokens;
use switch::{Leaves, Switch};
use syn::{Expr, LitByteStr, Stmt, Type};

const SWITCH_MAX_KEYS: usize = 3;
const FLAT_MAX_KEYS: usize = 64;
const INLINE_DEFAULT_MAX_TOKENS: usize = 16;

pub(crate) enum Payload<'x> {
    Value {
        ty: &'x Type,
        values: Vec<&'x Expr>,
    },
    Presence,
    Arms {
        arms: Vec<&'x Expr>,
        default: &'x Expr,
    },
}

pub(crate) struct Lookup<'x> {
    keys: Vec<&'x [u8]>,
    payload: Payload<'x>,
    ignore_case: bool,
}

struct Table<H> {
    entries: Vec<usize>,
    min_len: usize,
    max_len: usize,
    case: Case,
    is_sampled: bool,
    mphf: Mphf<H>,
}

impl<'x> Lookup<'x> {
    pub(crate) fn new(
        keys: Vec<&'x [u8]>,
        payload: Payload<'x>,
        ignore_case: bool,
    ) -> Result<Self, TokenStream> {
        let mut sorted = keys.clone();
        sorted.sort_unstable();
        if let Some(pair) = sorted.windows(2).find(|pair| pair[0] == pair[1]) {
            let message = format!("duplicate key {:?}", String::from_utf8_lossy(pair[0]));
            return Err(code! { ::core::compile_error!(#message) });
        }
        Ok(Lookup {
            keys,
            payload,
            ignore_case,
        })
    }

    pub(crate) fn expand(&self, name: &Expr) -> TokenStream {
        if self.keys.len() <= SWITCH_MAX_KEYS {
            return self.switch(name);
        }

        match Self::by_width(self.lookup::<u32>(name), self.lookup::<u64>(name)) {
            Ok(lookup) => self.dispatch(lookup),
            Err(error) => error,
        }
    }

    pub(crate) fn expand_words(&self, name: &Expr, first: &Expr, last: &Expr) -> TokenStream {
        let entries: Vec<usize> = (0..self.keys.len()).collect();
        self.has_distinct_words(&entries)
            .then(|| {
                Self::by_width(
                    self.words_lookup::<u32>(name, first, last),
                    self.words_lookup::<u64>(name, first, last),
                )
                .ok()
            })
            .flatten()
            .unwrap_or_else(|| {
                let lookup = self.expand(name);
                code! {{
                    let _: (::core::primitive::u64, ::core::primitive::u64) = (#first, #last);
                    #lookup
                }}
            })
    }

    fn by_width(
        lookup_32: Option<TokenStream>,
        lookup_64: Option<TokenStream>,
    ) -> Result<TokenStream, TokenStream> {
        match (lookup_32, lookup_64) {
            (Some(lookup_32), Some(lookup_64)) => Ok(code! {{
                #[cfg(target_pointer_width = "64")]
                let __value = #lookup_64;
                #[cfg(not(target_pointer_width = "64"))]
                let __value = #lookup_32;
                __value
            }}),
            (Some(lookup), None) | (None, Some(lookup)) => Ok(lookup),
            (None, None) => {
                Err(code! { ::core::compile_error!("failed to resolve hash collision") })
            }
        }
    }

    fn key(name: &Expr) -> TokenStream {
        code! {
            let __key = #name;
            let __key: &[::core::primitive::u8] = &__key[..];
            let __len = __key.len();
        }
    }

    fn switch(&self, name: &Expr) -> TokenStream {
        let switch = Switch::new(&self.keys, self.ignore_case);
        let key = Self::key(name);
        let missing = self.not_found();
        match &self.payload {
            Payload::Value { ty, values } => {
                let len = values.len();
                let body = switch.tokens(&Leaves {
                    found: &|idx| code! { ::core::option::Option::Some(&__VALUES[#idx]) },
                    missing,
                });
                code! {{
                    static __VALUES: [#ty; #len] = [#(#values),*];
                    #key
                    #body
                }}
            }
            Payload::Presence => {
                let body = switch.tokens(&Leaves {
                    found: &|_| code! { true },
                    missing,
                });
                code! {{ #key #body }}
            }
            Payload::Arms { arms, default } if Self::inline_arms(arms, default) => {
                let body = switch.tokens(&Leaves {
                    found: &|idx| arms[idx].to_token_stream(),
                    missing: default.to_token_stream(),
                });
                code! {{ #key #body }}
            }
            Payload::Arms { .. } => {
                let body = switch.tokens(&Leaves {
                    found: &|idx| code! { #idx },
                    missing,
                });
                self.dispatch(code! {{ #key #body }})
            }
        }
    }

    fn inline_arms(arms: &[&Expr], default: &Expr) -> bool {
        !arms.iter().chain([&default]).all(|arm| is_statement(arm))
            && token_count(default.to_token_stream()) <= INLINE_DEFAULT_MAX_TOKENS
    }

    fn dispatch(&self, index: TokenStream) -> TokenStream {
        let Payload::Arms { arms, default } = &self.payload else {
            return index;
        };
        let arms = arms
            .iter()
            .enumerate()
            .map(|(idx, arm)| code! { #idx => #arm, });
        code! {{
            match #index {
                #(#arms)*
                _ => #default,
            }
        }}
    }

    fn lookup<H: HashWord>(&self, name: &Expr) -> Option<TokenStream> {
        let (short, long): (Vec<usize>, Vec<usize>) =
            (0..self.keys.len()).partition(|&idx| self.keys[idx].len() <= SHORT_KEY_MAX_LEN);
        if !(H::fits(short.len()) && H::fits(long.len())) {
            return None;
        }
        let short = self.words_table::<H>(short, Words::of)?;
        let sampled = self
            .has_sampled_words(&long)
            .then(|| self.words_table::<H>(long.clone(), Words::of))
            .flatten();
        let long = match sampled {
            Some(table) => table,
            None => {
                let case = self.case(&long);
                self.table::<H, _>(
                    long,
                    false,
                    |key| case.normalized_key(key),
                    |key, seeds| H::hash_long(key, seeds),
                    |key, seeds| H::hash_long(key, seeds),
                )?
            }
        };

        let not_found = self.not_found();
        let body = short
            .iter()
            .map(|table| (table, self.short_lookup(table)))
            .chain(long.iter().map(|table| (table, self.long_lookup(table))))
            .rev()
            .fold(code! { { #not_found } }, |otherwise, (table, lookup)| {
                let (min_len, max_len) = (table.min_len, table.max_len);
                code! {
                    if (#min_len..=#max_len).contains(&__len) { #lookup } else #otherwise
                }
            });
        let key = Self::key(name);

        Some(code! {{
            #key
            #body
        }})
    }

    fn case(&self, entries: &[usize]) -> Case {
        Case::new(entries.iter().map(|&idx| self.keys[idx]), self.ignore_case)
    }

    fn has_distinct_words(&self, entries: &[usize]) -> bool {
        let mut words: Vec<(Words, usize)> = entries
            .iter()
            .map(|&idx| (Words::padded(self.keys[idx]), self.keys[idx].len()))
            .collect();
        words.sort_unstable();
        words.windows(2).all(|pair| pair[0] != pair[1])
    }

    fn has_sampled_words(&self, entries: &[usize]) -> bool {
        entries
            .iter()
            .all(|&idx| Words::of(self.keys[idx]).a > u64::from(u32::MAX))
            && self.has_distinct_words(entries)
    }

    fn words_table<H: HashWord>(
        &self,
        entries: Vec<usize>,
        words: impl Fn(&[u8]) -> Words,
    ) -> Option<Option<Table<H>>> {
        let case = self.case(&entries);
        self.table::<H, _>(
            entries,
            true,
            |key| (words(key).normalized(case), key.len()),
            |&(words, len), seeds| H::hash_flat(words, len, seeds),
            |&(words, len), seeds| H::hash_short(words, len, seeds),
        )
    }

    fn table<H: HashWord, K>(
        &self,
        entries: Vec<usize>,
        is_sampled: bool,
        input: impl Fn(&'x [u8]) -> K,
        flat_hash: impl Fn(&K, &[H; 3]) -> H,
        hash: impl Fn(&K, &[H; 3]) -> H,
    ) -> Option<Option<Table<H>>> {
        if entries.is_empty() {
            return Some(None);
        }
        let inputs: Vec<K> = entries.iter().map(|&idx| input(self.keys[idx])).collect();
        let mphf = (inputs.len() <= FLAT_MAX_KEYS)
            .then(|| builder::build_flat(&inputs, flat_hash))
            .flatten()
            .or_else(|| builder::build(&inputs, hash))?;
        let lens = entries.iter().map(|&idx| self.keys[idx].len());
        let min_len = lens.clone().min().unwrap_or_default();
        let max_len = lens.max().unwrap_or_default();
        let case = self.case(&entries);
        Some(Some(Table {
            entries,
            min_len,
            max_len,
            case,
            is_sampled,
            mphf,
        }))
    }

    fn not_found(&self) -> TokenStream {
        match self.payload {
            Payload::Value { .. } => code! { ::core::option::Option::None },
            Payload::Presence => code! { false },
            Payload::Arms { .. } => code! { ::core::primitive::usize::MAX },
        }
    }

    fn found(&self, payload_field: TokenStream) -> TokenStream {
        match self.payload {
            Payload::Value { .. } => {
                code! { ::core::option::Option::Some(&__entry.#payload_field) }
            }
            Payload::Presence => code! { true },
            Payload::Arms { .. } => code! { __entry.#payload_field as ::core::primitive::usize },
        }
    }

    fn payload_row(&self, entry: Option<usize>) -> Option<TokenStream> {
        match &self.payload {
            Payload::Value { values, .. } => Some(match entry {
                Some(entry) => {
                    let value = values[entry];
                    code! { #value }
                }
                None => code! { __FILL },
            }),
            Payload::Presence => None,
            Payload::Arms { .. } => {
                let index = entry.unwrap_or_default() as u32;
                Some(code! { #index })
            }
        }
    }

    fn fill<H>(&self, table: &Table<H>) -> Option<TokenStream> {
        let Payload::Value { ty, values } = &self.payload else {
            return None;
        };
        let value = values[*table.entries.first()?];
        table
            .mphf
            .slots
            .contains(&None)
            .then(|| code! { const __FILL: #ty = #value; })
    }

    fn payload_ty(&self) -> Option<TokenStream> {
        match &self.payload {
            Payload::Value { ty, .. } => Some(code! { #ty }),
            Payload::Presence => None,
            Payload::Arms { .. } => Some(code! { ::core::primitive::u32 }),
        }
    }

    fn locate<H: HashWord>(pilots: &[u8], slots_len: usize) -> TokenStream {
        if pilots.is_empty() {
            let slot = H::top_tokens(slots_len.trailing_zeros());
            code! { let __entry = &__TABLE[#slot]; }
        } else {
            let pilots_len = pilots.len();
            let bucket = H::bucket_tokens(pilots_len);
            let slot = H::slot_tokens(slots_len);
            code! {
                static __PILOTS: [::core::primitive::u8; #pilots_len] = [#(#pilots),*];
                let __pilot = __PILOTS[#bucket];
                let __entry = &__TABLE[#slot];
            }
        }
    }

    fn short_lookup<H: HashWord>(&self, table: &Table<H>) -> TokenStream {
        let Mphf { pilots, slots, .. } = &table.mphf;
        let hash_ty = H::ty();
        let raw = Words::tokens(table.min_len, table.max_len);
        let words = Words::normalized_tokens(table.case);
        let hash = table.mphf.words_hash_tokens();
        let [first, last] = Self::words_match(table.case);
        let slots_len = slots.len();
        let locate = Self::locate::<H>(pilots, slots_len);

        let rows = slots.iter().map(|&slot| {
            let entry = slot.map(|idx| table.entries[idx]);
            let (Words { a, b }, len) = entry.map_or((Words { a: 0, b: 0 }, u8::MAX), |entry| {
                let key = self.keys[entry];
                (Words::of(key), key.len() as u8)
            });
            match self.payload_row(entry) {
                Some(payload) => code! { (#a, #b, #len, #payload) },
                None => code! { (#a, #b, #len) },
            }
        });
        let row_ty = match self.payload_ty() {
            Some(payload_ty) => code! {
                (
                    ::core::primitive::u64,
                    ::core::primitive::u64,
                    ::core::primitive::u8,
                    #payload_ty,
                )
            },
            None => code! {
                (::core::primitive::u64, ::core::primitive::u64, ::core::primitive::u8)
            },
        };
        let found = self.found(code!(3));
        let not_found = self.not_found();

        let fill = self.fill(table);

        code! {{
            #fill
            static __TABLE: [#row_ty; #slots_len] = [#(#rows),*];
            let __raw: (::core::primitive::u64, ::core::primitive::u64) = #raw;
            let __words: (::core::primitive::u64, ::core::primitive::u64) = #words;
            let __hash: #hash_ty = #hash;
            #locate
            if #first
                & #last
                & (__entry.2 as ::core::primitive::usize == __len)
            {
                #found
            } else {
                #not_found
            }
        }}
    }

    fn long_lookup<H: HashWord>(&self, table: &Table<H>) -> TokenStream {
        let Mphf {
            seeds,
            pilots,
            slots,
        } = &table.mphf;
        let hash_ty = H::ty();
        let hash = if table.is_sampled {
            let raw = Words::tokens(table.min_len, table.max_len);
            let words = Words::normalized_tokens(table.case);
            let hash = table.mphf.words_hash_tokens();
            code! {{
                let __raw: (::core::primitive::u64, ::core::primitive::u64) = #raw;
                let __words: (::core::primitive::u64, ::core::primitive::u64) = #words;
                #hash
            }}
        } else {
            H::hash_long_tokens(seeds, table.case)
        };
        let slots_len = slots.len();
        let locate = Self::locate::<H>(pilots, slots_len);

        let rows = slots.iter().map(|&slot| {
            let entry = slot.map(|idx| table.entries[idx]);
            let key = LitByteStr::new(
                entry.map_or(&[][..], |entry| self.keys[entry]),
                Span::mixed_site(),
            );
            match self.payload_row(entry) {
                Some(payload) => code! { (#key, #payload) },
                None => code! { (#key,) },
            }
        });
        let row_ty = match self.payload_ty() {
            Some(payload_ty) => code! { (&[::core::primitive::u8], #payload_ty) },
            None => code! { (&[::core::primitive::u8],) },
        };
        let chunk = Self::chunk_matches(table.case);
        let last = {
            let raw = code!(
                __key
                    .last_chunk::<8>()
                    .map_or(0, |__last| ::core::primitive::u64::from_le_bytes(*__last))
            );
            let expected = code!(
                __entry
                    .0
                    .last_chunk::<8>()
                    .map_or(0, |__last| ::core::primitive::u64::from_le_bytes(*__last))
            );
            table
                .case
                .matches(raw.clone(), table.case.normalize(raw), expected)
        };
        let found = self.found(code!(1));
        let not_found = self.not_found();

        let fill = self.fill(table);

        code! {{
            #fill
            static __TABLE: [#row_ty; #slots_len] = [#(#rows),*];
            let __hash: #hash_ty = #hash;
            #locate
            if __entry.0.len() == __len
                && ::core::iter::Iterator::all(
                    &mut ::core::iter::Iterator::zip(
                        __key.as_chunks::<8>().0.iter(),
                        __entry.0.as_chunks::<8>().0,
                    ),
                    |(__lhs, __rhs)| #chunk,
                )
                && #last
            {
                #found
            } else {
                #not_found
            }
        }}
    }

    fn words_lookup<H: HashWord>(
        &self,
        name: &Expr,
        first: &Expr,
        last: &Expr,
    ) -> Option<TokenStream> {
        if !H::fits(self.keys.len()) {
            return None;
        }
        let key = Self::key(name);
        let raw = code! {
            let __raw: (::core::primitive::u64, ::core::primitive::u64) = (#first, #last);
        };
        let not_found = self.not_found();
        let table = self.words_table::<H>((0..self.keys.len()).collect(), Words::padded)??;
        let Mphf { pilots, slots, .. } = &table.mphf;
        let hash_ty = H::ty();
        let words = Words::normalized_tokens(table.case);
        let hash = table.mphf.words_hash_tokens();
        let slots_len = slots.len();
        let locate = Self::locate::<H>(pilots, slots_len);
        let [first, last] = Self::words_match(table.case);
        let chunk = Self::chunk_matches(table.case);
        let rows = slots.iter().map(|&slot| {
            let key = self.keys[slot.unwrap_or_default()];
            let Words { a, b } = Words::padded(key);
            let key = LitByteStr::new(key, Span::mixed_site());
            let payload = self.payload_row(slot);
            code! { (#a, #b, #key, #payload) }
        });
        let payload_ty = self.payload_ty();
        let fill = self.fill(&table);
        let found = self.found(code!(3));

        Some(code! {{
            #fill
            static __TABLE: [(
                ::core::primitive::u64,
                ::core::primitive::u64,
                &[::core::primitive::u8],
                #payload_ty,
            ); #slots_len] = [#(#rows),*];
            #raw
            #key
            let __words: (::core::primitive::u64, ::core::primitive::u64) = #words;
            let __hash: #hash_ty = #hash;
            #locate
            if #first
                & #last
                & (__entry.2.len() == __len)
                && ::core::iter::Iterator::all(
                    &mut ::core::iter::Iterator::skip(
                        ::core::iter::Iterator::zip(
                            __key.as_chunks::<8>().0.iter(),
                            __entry.2.as_chunks::<8>().0,
                        ),
                        1,
                    ),
                    |(__lhs, __rhs)| #chunk,
                )
            {
                #found
            } else {
                #not_found
            }
        }})
    }

    fn words_match(case: Case) -> [TokenStream; 2] {
        [
            case.matches(code!(__raw.0), code!(__words.0), code!(__entry.0)),
            case.matches(code!(__raw.1), code!(__words.1), code!(__entry.1)),
        ]
    }

    fn chunk_matches(case: Case) -> TokenStream {
        let raw = code!(::core::primitive::u64::from_le_bytes(*__lhs));
        let normalized = case.normalize(raw.clone());
        let expected = code!(::core::primitive::u64::from_le_bytes(*__rhs));
        case.matches(raw, normalized, expected)
    }
}

fn is_statement(expr: &Expr) -> bool {
    let Expr::Block(block) = expr else {
        return false;
    };
    block.block.stmts.last().is_none_or(|stmt| match stmt {
        Stmt::Local(_) | Stmt::Item(_) => true,
        Stmt::Expr(_, semi) => semi.is_some(),
        Stmt::Macro(mac) => mac.semi_token.is_some(),
    })
}

fn token_count(tokens: TokenStream) -> usize {
    tokens
        .into_iter()
        .map(|token| match token {
            TokenTree::Group(group) => 1 + token_count(group.stream()),
            _ => 1,
        })
        .sum()
}
