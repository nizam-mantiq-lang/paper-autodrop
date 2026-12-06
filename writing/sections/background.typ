= Background: Nizam's Ownership Model

// TODO. Source: ADR 0026 (ownership design), ADR 0048 (NLL), F1/F2/F6
// digest in mantiq/research/paper-ideas.md.
//
// Must cover (and must NOT overclaim — see seed plan scope notes):
// - Affine moves + three-state machine (Owned → Moved/Dropped).
// - Recursive Copy classification: which types are copied bitwise on
//   by-value use; aggregates classified by their fields.
// - Compiler-injected `auto_drops` at scope exit; every drop site
//   null-checks.
// - The borrow checker that EXISTS TODAY: CFG-point NLL, loan kills,
//   origin substitution (ADR 0048) — the paper must not describe the
//   compiler as borrow-free. The hole predates/outlives specific
//   borrowck eras: it is about by-value aggregate READS, which the
//   analysis treats as fresh owners.
// - The frozen-bootstrap era: why some fixes were source-level
//   workarounds (the compiler compiles itself with a builder whose
//   borrowck is baked in).
// - Running example: instance #3 (the byval List read at init) —
//   small enough to carry through the whole paper.
