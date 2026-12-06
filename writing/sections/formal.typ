= A Core Calculus for Move + Auto-Drop

// TODO (outline §5; methodology step 1).
//
// Scope: types = base (Copy) / aggregate (classification recursive on
// fields); programs = let bindings with by-value reads, struct
// construction, scope exit. Operational semantics with an explicit
// heap and per-binding ownership state.
//
// Theorem 1 (unsoundness, draft): in the calculus of §5.1–5.3 (no
// borrower-aware loads), there exist well-typed programs whose
// execution performs a double free / use-after-free. Witnesses: the
// corpus instances, minimised.
//
// Mechanization target: Coq or Lean, ~2–3k LOC (outline open question:
// how much of the recursive Copy classification fits before the model
// stops being small).
//
// Key modeling question: what the struct constructor does — "shallow
// copy of representation, transfer of nothing" — is the entire bug.
