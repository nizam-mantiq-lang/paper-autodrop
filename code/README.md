# code/ — experiments

Every number in the copy must trace to a script here and an output in
`../data/`. Planned (per `../notes/outline.md`):

- `corpus/` — the corpus probe files: minimal .nz reproducers for the
  six documented instances (notes/corpus.md), runnable against a
  pinned mantiq build.
- `asan/` — the before/after ASan harness (build → run → parse report
  → CSV in ../data/).
- `mutation/` — revert-each-fix harness: does the suite catch it?
- `formal/` — the Lean 4 mechanization of §5 (plain core, no
  Mathlib; compiles clean, axiom-free — see `formal/README.md`).
- `portstress/` — the cost workload and runner for Table 2's
  runtime/code-size columns (four configurations; repairs (a)/(c)
  stay open — see the script header).

The mantiq binary used for any measurement is pinned: record its
`nizam version` output and the mantiq commit hash alongside every
output file (the JIT sibling project's convention).
