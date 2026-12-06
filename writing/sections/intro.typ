= Introduction

// TODO. Arc (outline §1):
// - The invariant: a generated destructor must only release
//   allocations owned by the value being destroyed.
// - The setting: scope-based ownership (affine moves + recursive Copy
//   classification + compiler-injected auto_drops) — a minimalist
//   design deliberately below Rust's.
// - The hole: by-value aggregate reads produce shallow aliases; drop
//   glue frees them anyway.
// - The evidence: six documented real failures in the compiler's own
//   code (its authors hit them repeatedly).
// - Contributions list (draft):
//   1. A failure corpus + taxonomy of alias-producing operations in a
//      move+auto-drop system (six instances, four operation classes).
//   2. A small core calculus and an unsoundness proof: scope-based
//      auto-drop without borrower-aware loads is unsound.
//   3. A mechanized/compared repair set (loans, deep-copy ctors, drop
//      suppression) with measured costs.
//   4. An empirical methodology: ASan corpus replay + mutation study
//      (revert each fix — does the suite catch it?).
