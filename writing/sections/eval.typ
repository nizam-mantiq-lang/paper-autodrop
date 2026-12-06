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
    columns: 7,
    align: left,
    [*Probe*], [*leak clean*], [*leak M01*], [*rf clean*], [*rf ASan*], [*rf M01*], [*rf fixed*],
    [p1 byval read at init], [0], [0], [0], [0], [ASan double-free], [0],
    [p2 struct reassign], [0], [0], [0], [leak 414 B], [leak 414 B], [leak 414 B],
    [p3 capture list], [0], [0 (glibc assert)], [0], [leak 24 B], [leak 24 B], [leak 24 B],
    [p4 interned literal], [0], [0], [134 `invalid ptr`], [ASan SEGV], [ASan SEGV], [0],
    [p5 alias return], [0], [0], [134 `double free`], [ASan double-free], [ASan double-free], [0],
  ),
  caption: [Corpus replay (`data/corpus_*.csv`). "0" = clean exit; 134 = SIGABRT. "rf" = real-free mode; "M01" = suppression heuristic disabled; "fixed" = the two repairs of §7.3 applied.],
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

#heading(level: 2)[RQ3: Can the family be fixed in place?]

Two repairs were implemented in the compiler at the pin:

- *p4 (owned literal copies)*: a literal reaching a String-typed
  initializer through a `cstr` cast bypassed the owned-copy path —
  the wrap emitted the rodata pointer directly and the binding's drop
  freed static storage. The fix unwraps the cast so the existing
  clone path owns the copy. Ten lines of codegen; the exact fix class
  of the original instance #4 (drop classification), applied at the
  construction boundary.

- *p5 (alias-return argument moves)*: the narrow alias-return rule —
  when the callee is a resolvable function whose return annotation
  names the same non-base type as the argument's declared
  annotation, the argument is marked moved (its scope drop
  suppressed; later uses are use-after-move errors). This is repair
  (a) scoped to the one interprocedural shape that is provably
  aliasing: returning a parameter.

The broad version of the p5 fix — mark *every* non-Copy argument
moved, the honest loads-produce-loans semantics — was implemented
first and *rejected by the suite*: 26 of 53 test files failed to
compile, because the suite's idioms rely on passing non-Copy values
without transfer. The language's existing contract is
share-on-pass; a sound move-on-pass change is a language revision,
not a bug fix. The narrow rule passes 53/53 and fixes the probe.

After both fixes: all five probes exit 0 in real-free mode (the
"fixed" column of Table 3); p2/p3's suppressed drops remain as
LeakSanitizer leaks — the residual leak side of the shipped
heuristic, exactly as Theorem 2's complement predicts.

#heading(level: 2)[Remaining cost columns]

The runtime/code-size deltas of repairs (a)–(c) on the portstress and
std workloads are the open columns of Table 2. The leak-mode and (d)
columns are measured by the matrix above; (b) is partially measured —
the p4 fix is a per-site deep copy and its probe now pays one
allocation per literal.

#heading(level: 2)[Threats to validity of the numbers]

Five probes is a small corpus; the p3 leak-mode glibc-assert detection
(a glibc abort rather than an ASan report) is allocator-dependent and
reported separately; the
ASan SEGV for p4 depends on the arena-guard stub in probe builds (the
C runtime's interning tables would classify .rodata correctly). All
raw reports are preserved alongside the CSVs.
