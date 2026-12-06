= Related Work

// TODO (outline §8). refs.yml seed entries:
// - RustBelt (POPL'18): semantic soundness of Rust — we prove a
//   soundness GAP for a non-Rust point in the design space.
// - Polonius / 'Lifecycle of a Loan' (OOPSLA'20): Datalog NLL —
//   repair (a) borrows its machinery.
// - Hylo/Val mutable value semantics: deep-copy copy constructors —
//   the closest prior design; nobody has published the failure mode
//   of getting this wrong in an auto-drop compiler.
// - Swift move-only classes: exclusion-based ownership.
// - Bug-study literature (empirical framing for ISSTA/ICSE version).
//
// Novelty statement (draft): the empirical bug-family taxonomy + a
// proof that scope-based auto-drop without borrower-aware loads is
// unsound, with measured repairs. No published account of the
// shallow-alias/auto-drop interaction failing in a real compiler.
