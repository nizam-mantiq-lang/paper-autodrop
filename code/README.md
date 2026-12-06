# code/ — experiments

Every number in the copy must trace to a script here and an output in
`../data/`. Planned (per `../notes/outline.md`):

- `corpus/` — the corpus probe files: minimal .nz reproducers for the
  six documented instances (notes/corpus.md), runnable against a
  pinned mantiq build.
- `asan/` — the before/after ASan harness (build → run → parse report
  → CSV in ../data/).
- `mutation/` — revert-each-fix harness: does the suite catch it?
- `formal/` — the Coq/Lean mechanization (or a pointer to its own
  repo if it outgrows this one).

The mantiq binary used for any measurement is pinned: record its
`nizam version` output and the mantiq commit hash alongside every
output file (the JIT sibling project's convention).
