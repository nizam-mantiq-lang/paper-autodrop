# Mutation study M01 — `is_aliasing_init` disabled

Date: 2026-12-06. Mantiq pinned: `91a43d2` (v0.2.0).
Patch: `code/mutation/mut01_is_aliasing_init_off.patch` (both
`return True` sites of `BorrowChecker.is_aliasing_init` → `return
False`; a straight early-return mutation is REJECTED by the compiler —
unreachable code after a guaranteed return is a hard error, itself a
finding about mutation-tooling ergonomics).
Mutant binary: built by the promoted (unmutated) toolchain; canary
exact; passes `nizam version`.

## Detection matrix — FULL (real-free mode landed)

**First mechanism finding: default probe builds run leak-mode**
(`mantiq_free` no-op — see below), which masks the entire double-free
family. The corpus probes now carry a TU-level real-free override
(`mantiq_free` → NULL-safe, arena-aware libc free), restoring the
allocator regime the six documented instances crashed under.

| probe | leak base | leak mut | rf_base (clean, real-free) | rf_asan | rf_mut_base | rf_mut_asan |
|---|---|---|---|---|---|---|
| p1 byval read at init | 0 | 0 | 0 | 0 | **134** | **ASan double-free** |
| p2 struct reassign | 0 | 0 | 0 | leaks | 0 | leaks |
| p3 capture list | 0 | 0 | 0 | leaks | 0 | leaks |
| p4 interned literal | 0 | 0 | **134** (`free(): invalid pointer`) | **ASan SEGV** | 134 | ASan SEGV |
| p5 alias return | 0 | 0 | **134** (`double free`) | **ASan double-free** | 134 | ASan double-free |

Leak-mode columns: pre-override data in `data/corpus_{base,asan,
mut_asan}.csv`. In leak-mode the ONLY mutant detection was p3 under
ASan (exit 134, glibc-assert variant) — without the real-free
override, only p3's capture path reaches a real free. In real-free
mode p3's leak-mode crash disappears (its capture fix holds); the
suppressed drops show as LeakSanitizer reports instead.

**Results:**

1. **p4 and p5 are LIVE at `91a43d2`** under the clean compiler in
   real-free mode — masked by leak-mode in every default build. The
   corpus found two unpatched instances of the family at the pinned
   commit. p5's ASan report is textbook (double-free; both frees in
   `main` — the binding's drop and the alias's drop).
2. **The heuristic's protection is proven exactly**: with the mutant,
   p1 flips clean → ASan double-free (rf_mut_asan). The suite does
   NOT catch this mutation (compiler-on-inputs AND self-compilation
   both pass) — the corpus probe is its only detector at this commit.
3. **Leak-vs-crash trade-off made measurable**: the clean compiler's
   suppressed drops show as LeakSanitizer reports (p2/p3: 414 B and
   24 B leaks) — `is_aliasing_init` converts the double-free into a
   leak; the leak is invisible in leak-mode builds.
4. p2/p3 hold under the mutant in real-free mode: their fix classes
   (codegen repair in `add_captured_var`; reassignment ordering) are
   independent of `is_aliasing_init` — consistent with the corpus
   taxonomy (different operation classes).

## Suite recall (unchanged by real-free mode)

`test_borrowck.nz`, `test_nll_borrowck.nz`, `test_cfg_loops_nll.nz`,
`test_cfg_branch_disjoint.nz` pass under the mutant; self-compilation
(mutant-built compiler) + `test_borrowck.nz` passes. Instance #3's
fix was two-part and the source-level `String.make` deep copy still
guards the compiler's own site. Detection recall: **suite 0/1,
corpus 2/5 (p1, p3-variants) for this mutation; corpus 2/5 LIVE bugs
(p4, p5) in the clean compiler** — RQ1/RQ3 data.

## Repair attempts (slice: "fix p4/p5", mantiq commits bcc4b6b + 07ef273)

**p4 (owned literal copies)** — 10-line codegen fix: a `"lit" to
cstr` cast in a String-typed VarDecl init bypassed the StringLiteral
clone path (the cast emits the rodata pointer); the fix unwraps the
cast so `__nizam_str_clone` owns the copy. Probe: 134 → 0. The same
fix class as the original instance #4 repair, applied at the
construction boundary instead of the literal case only.

**p5 (alias-return moves)** — three iterations, each a paper finding:

1. *Broad rule* (mark every non-Copy byval arg moved — honest
   loads-produce-loans semantics): **rejected by the suite, 26/53
   test files fail to compile.** The suite's idioms rely on passing
   non-Copy values without transfer. Share-on-pass is the language's
   existing contract; move-on-pass is a language revision, not a bug
   fix. This is the quantitative cost of repair (a) done honestly.
2. *Narrow rule, node_inferred_type*: does not work — the field is
   not populated at borrowck time (DBG: ret=None, arg=None for every
   arg; 116 stdlib args analyzed with null types).
3. *Narrow rule, resolved_type*: does not work — resolved_type for
   String locals misclassifies as copy-kind at borrowck time (is_copy_type
   says True AND sema_needs_drop_type says False — contradicting the
   pop_scope condition, which uses the OR).

3'. *Narrow rule, textual annotations* (shipped): callee's return
   annotation name == argument's declared annotation name, and the
   name is not a base type. Probe: 134 → 0; IR shows drop(a)
   suppressed, drop(b) fires. 53/53 suite green, promoted.

The rule is conservative-aliasing: any function returning type T with
a T-typed argument has that argument moved — a false positive is a
use-after-move compile error (loud, not a leak). Formal note: this is
exactly repair (a)'s loan on the source, restricted to the one
interprocedural shape where the alias is certain.

**Residual**: p2/p3 suppressed drops remain as LeakSanitizer leaks
(414 B / 24 B) — the shipped heuristic's leak side, unfixed by
design (its fix is repair (a) broadly, or (b)/(c)).

## Mechanism notes (for the formal model)

- `mantiq_free` leak-mode: `std/mem.nz` (and the compiler TU's own
  override) — NULL-safe, arena-guard retained, then RETURN WITHOUT
  FREE. The source comment states the intent: "Neutering free
  extinguishes the whole shallow-copy UAF class; revisit when
  ownership semantics land." Leak-mode is therefore itself the
  first-line repair for this bug family — a repair the paper must
  cost (everything leaks) and position (it is repair (d)'s degenerate
  form).
- p4's SEGV: freeing interned (.rodata) storage — the arena-guard
  (`mantiq_is_arena_ptr`) is a stub in probe builds, so static
  storage is indistinguishable from heap; the C runtime's interning
  tables would classify it correctly. The formal model must treat
  interned/static storage as a separate ownership class.
- ASan tooling: zig 0.17's ASan fails to link
  (`__asan_unregister_elf_globals` undefined) → the probe shims
  (`code/asan/`) disable zig and inject ASan via a clang shim; ASan's
  default exitcode is 1 (not abort) — the runner records exit codes,
  reports distinguish.

## Raw artifacts

- `data/corpus_{base,asan,mut_asan,rf_base,rf_asan,rf_mut_base,
  rf_mut_asan}.csv` — every row carries ver + commit + bin.
- ASan reports: `/tmp/opencode/corpus_*_rf_*.out` (ephemeral; key
  excerpts quoted here — promote to data/ when the report parser
  lands).
- Evidence IR: `/tmp/opencode/p1_mut.ll`, `/tmp/opencode/p1_rf.ll`
  (drop-injection + TU-override excerpts quoted here).
