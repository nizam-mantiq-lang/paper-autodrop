= Evaluation

All numbers below trace to scripts in `code/` and outputs in `data/`;
every CSV row carries the compiler's version output, commit, and
binary. Subject pinned at mantiq `91a43d2` (v0.2.0).

#heading(level: 2)[Setup: allocator regimes]

Default probe builds run *leak-mode*: `mantiq_free` is a no-op (NULL
check, arena test, return). The probes therefore carry a TU-level
override restoring real freeing (NULL-safe, arena-aware libc free) —
the regime the documented instances crashed under. We report both
regimes; the leak-mode columns are what a default build shows.

#heading(level: 2)[RQ1: Is the family live at the pin?]

#figure(
  table(
    columns: 6,
    align: left,
    [*Probe*], [*leak clean*], [*leak M01*], [*real-free clean*], [*real-free ASan*], [*real-free M01 ASan*],
    [p1 byval read at init], [0], [0], [0], [0], [ASan double-free],
    [p2 struct reassign], [0], [0], [0], [leak 414 B], [leak 414 B],
    [p3 capture list], [0], [0 (glibc assert)], [0], [leak 24 B], [leak 24 B],
    [p4 interned literal], [0], [0], [134 `invalid ptr`], [ASan SEGV], [ASan SEGV],
    [p5 alias return], [0], [0], [134 `double free`], [ASan double-free], [ASan double-free],
  ),
  caption: [Corpus replay (`data/corpus_*.csv`). "0" = clean exit; 134 = SIGABRT.],
) <matrix>

Three findings:

- *Two of six families are live at the pin* (p4, p5): the clean,
  shipped compiler double-frees (`p5`) and frees static storage
  (`p4`) in real-free mode. They appear fixed only because leak-mode
  neuters the allocator.
- *The heuristic's protection is proven at the exact drop site*: with
  mutation M01 (suppression disabled), p1 flips clean → ASan
  double-free, with both frees in `main` — the binding's drop and the
  alias's drop.
- *The leak side is measurable*: p2/p3 exit 1 under LeakSanitizer
  with 414 B and 24 B leaks — the suppressed drops of the clean
  compiler, invisible in leak-mode builds.

#heading(level: 2)[RQ2: Does the suite catch the mutation?]

Mutation M01 disables `is_aliasing_init` (both `return True` sites →
`False`). Detection:

- `test_borrowck.nz` (14 tests), `test_nll_borrowck.nz`,
  `test_cfg_loops_nll.nz`, `test_cfg_branch_disjoint.nz`: all pass
  under the mutant.
- *Self-compilation*: the mutant-built compiler also passes
  `test_borrowck.nz` — instance #3's fix was two-part (source-level
  deep copy + heuristic) and the deep-copy half still guards the
  compiler's own site.
- The corpus: p1 crashes with a textbook ASan double-free.

Detection recall: *suite 0/1, corpus 1/1* for this mutation. The suite
tests the checker's decisions on inputs; the corpus tests the
compiler's emitted code. The family lives in emitted code.

#heading(level: 2)[RQ3: What do the repairs cost?]

Planned (pending): each repair of §6 built at the pin, corpus
replayed under each, runtime/code-size deltas on the portstress and
std workloads. The leak-mode and (d) columns of Table 2 are already
measured by the matrix above; (a)–(c) are the open columns.

#heading(level: 2)[Threats to validity of the numbers]

Five probes is a small corpus; the p3 leak-mode glibc-assert detection
(a glibc abort rather than an ASan report) is allocator-dependent and
reported separately; the
ASan SEGV for p4 depends on the arena-guard stub in probe builds (the
C runtime's interning tables would classify .rodata correctly). All
raw reports are preserved alongside the CSVs.
