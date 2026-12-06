# Mutation study M01 — `is_aliasing_init` disabled

Date: 2026-12-06. Mantiq pinned: `91a43d2` (v0.2.0).
Patch: `code/mutation/mut01_is_aliasing_init_off.patch` (both
`return True` sites of `BorrowChecker.is_aliasing_init` → `return
False`; a straight early-return mutation is REJECTED by the compiler —
unreachable code after a guaranteed return is a hard error, itself a
finding about mutation-tooling ergonomics).
Mutant binary: built by the promoted (unmutated) toolchain; canary
exact; passes `nizam version`.

## Detection matrix

| Detector | Result | Evidence |
|---|---|---|
| `test_borrowck.nz` (compiler-on-inputs) | NOT caught | all tests pass, exit 0 |
| `test_nll_borrowck.nz` | NOT caught | all `[PASS]`, exit 0 |
| `test_cfg_loops_nll.nz`, `test_cfg_branch_disjoint.nz` | NOT caught | exit 0 |
| Self-compilation (mutant-built compiler) + `test_borrowck.nz` | NOT caught | passes |
| Corpus p1 (byval read at init) | NOT caught | exit 0 — drop IS injected (`__nizam_drop_String` per iteration in the .ll) but harmless, see mechanism |
| Corpus p2 (struct reassign) | NOT caught | exit 0 |
| Corpus p3 (closure capture list) | **CAUGHT** | exit 134, deterministic heap corruption (glibc `malloc.c` sysmalloc assert), clean compiler + ASan control exits 0 |
| Corpus p4 (interned literal) | NOT caught | exit 0 |
| Corpus p5 (alias return) | NOT caught | exit 0 |

## Mechanism discovery (changes the eval design)

**Default probe builds run leak-mode: `mantiq_free` is a no-op.**
In `p1_mut.ll` (saved evidence), `mantiq_is_arena_ptr` is a stub
(`ret i32 0`) and `mantiq_free` returns WITHOUT freeing on both
branches (arena-ptr → ret; non-arena → also ret). The injected
`__nizam_drop_String` null-checks, then calls `mantiq_free` → nothing
frees. The aliasing hole (double free on a shared buffer) therefore
CANNOT manifest in default-built probes: drops are no-ops, the hole
degenerates to a leak.

The documented instances #1–#6 crashed in builds where real `free()`
ran (the compiler's own runtime paths — C helpers, direct libc
`free` externs). p3's capture path reaches one such real free, hence
the abort.

**Consequence (methodology correction, before more probes):**
- RQ1 frequency claims measured on default-built probes are
  structurally underestimated: the allocator mode masks the entire
  double-free family. The corpus replay must either (a) build probes
  in a real-free mode (find the flag/config that makes `mantiq_free`
  call libc free — likely the std.mem allocator path or a runtime
  variant), or (b) measure the COMPILER itself (self-compilation with
  the hole), which is where all six documented instances lived.
- ASan reporting: the p3 abort was a glibc assert, not an ASan
  report — the non-instrumented `libtree-sitter-mantiq.so` (probe's
  list helpers) allocates through paths ASan didn't report cleanly.
  For clean ASan reports, instrument the .so too (rebuild it with
  `-fsanitize=address`) or route probe allocations through
  instrumented code.

## Paper-relevant readings

- The shipped heuristic (`is_aliasing_init`) is NOT load-bearing for
  the suite or for self-compilation at `91a43d2`: instance #3's fix
  was two-part (source-level `String.make` deep copy + heuristic), and
  the deep-copy half still guards the compiler's own site. The
  heuristic only earns its keep where no deep copy was added —
  p3's shape — which the suite does not cover. Defense-in-depth by
  accident, not by design.
- Detection recall: existing 53-test suite 0/1 for this mutation;
  corpus 1/5 (only the shape with a real free in reach). Both numbers
  are the paper's first hard recall data — and both must be re-stated
  once real-free mode is sorted.

## Raw artifacts

- `data/corpus_base.csv`, `data/corpus_asan.csv`,
  `data/corpus_mut_asan.csv` (base = promoted clean; asan = clean +
  ASan probes; mut_asan = mutant + ASan probes).
- Suite runs under mutant: `/tmp/opencode/tb_mut.out`,
  `/tmp/opencode/test_nll_borrowck_mut.out` (ephemeral — re-run into
  data/ when the runner script lands).
- Evidence IR: `/tmp/opencode/p1_mut.ll` (ephemeral — the drop-injection
  excerpt is quoted in `writing/sections/taxonomy.typ` TODO).
