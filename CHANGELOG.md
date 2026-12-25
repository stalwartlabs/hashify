# Change Log

All notable changes to this project will be documented in this file. This project adheres to [Semantic Versioning](https://semver.org/).

## [0.3.3] - 2026-12-25

### Added
- `map_ignore_case_words!`: a case-insensitive map for callers that already hold the first and last eight bytes of the key as `u64` values.

### Changed
- Case-insensitive lookups fold input with one OR per word when the keys hold only letters, bytes from `0x20` to `0x3f` and ``@[\]^_``.
- Keys longer than 16 bytes are hashed by their first and last eight bytes and their length when that tells them apart and bytes 5 to 8 of no key are all zero. The whole key is still compared.

## [0.3.2] - 2026-11-01

### Fixed
- Tests compile on 32-bit targets (#7).
- Maps and sets of 4 to 16 keys use the flat table instead of a `match` tree, whose jump table mispredicted on random input (#6).
