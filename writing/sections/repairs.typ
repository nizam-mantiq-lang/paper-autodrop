= Repairs

// TODO (outline §6; RQ2/RQ3). Candidates, each with its cost axis:
//
// (a) Loads produce loans — integrate 0048's NLL: a byval aggregate
//     read creates a loan on the source; drop is suppressed while the
//     loan lives. Cost: borrowck complexity; expressiveness gain.
// (b) Copy constructors deep by construction — Hylo/Val-style mutable
//     value semantics. Cost: runtime copies (measure!); expressiveness:
//     `String.make` boilerplate disappears.
// (c) Field-level refcounts / copy-on-assign fat slots (the dict
//     note's suggestion). Cost: per-field refcount traffic; changes
//     value semantics.
// (d) The shipped `is_aliasing_init` heuristic — syntactic suppression
//     of auto-drop for IndexExpr/deref UnaryExpr inits. Cost: silent
//     LEAKS (dropped-but-not-freed) — quantify the leak side; no
//     soundness claim.
//
// Comparison table: soundness (double-free? leak? both gone?) /
// runtime / code size / expressiveness.
