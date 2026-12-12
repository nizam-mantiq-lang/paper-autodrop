# Mutation study M01: `is_aliasing_init` disabled

Patch: `code/mutation/mut01_is_aliasing_init_off.patch`. It changes both
`return True` sites to `return False`. Base source: `91a43d2`. Mutant
compiler: two-generation build with SHA-256
`48e16ec424acd0cc69a7c771ad572fe7f30b18df25b6bebb6fb14ee2a8a694f6`.
Fresh evidence date: 2026-12-12.

## Detector outcomes

`code/mutation/run_detectors.py` records build and run exits, raw logs,
revision, variant, and compiler hash.

| Detector | Build | Run | M01 killed? | Evidence |
|---|---:|---:|---|---|
| `test_borrowck.nz` | 0 | 0 | no | `data/mutation_m01_targeted.csv` |
| `test_nll_borrowck.nz` | 0 | 0 | no | same |
| `test_cfg_loops_nll.nz` | 0 | 0 | no | same |
| `test_cfg_branch_disjoint.nz` | 0 | 0 | no | same |
| M01 compiler builds itself | 0 | n/a | no | `data/mutation_m01_self.csv` |
| Self-built compiler on `test_borrowck.nz` | 0 | 0 | no | same |

The tested general-detector outcome is therefore 0/1 mutants killed.
This is not a claim that the complete official suite was run under M01.
The optional `--group suite` runner is available for that separate
experiment.

## Differential corpus outcome

The targeted real-free p1 result is:

| Configuration | Plain | ASan/LSan |
|---|---|---|
| clean `91a43d2` | 0 | 0 |
| M01 | 134 | 1, double free |

The preserved ASan report has the attempted second free and the first
free in `main`. This kills M01 at the mutation level: targeted corpus
outcome 1/1. At real-free probe granularity, the differential detection
is 1/5.

p4 and p5 fail under both clean and M01 compilers. They are two
pre-existing residual failures in five clean probes, not differential
M01 detections. p2 and p3 LSan reports likewise are not counted as M01
kills without a clean-versus-mutant detection transition.

In the fresh leak-mode replay, clean and M01 outcomes are the same for
each probe. An earlier p3 glibc abort was not reproduced, so the old
2/5 cross-regime detection statement is withdrawn. No earlier summary
without raw logs overrides the new evidence.

## Repair history

The follow-up source tree is `07ef273`:

- `bcc4b6b` contains the p4 literal-through-cstr owned-copy repair.
- `07ef273` adds the narrow alias-return argument-move rule for p5.

A broad move-on-pass rule was tried during development and rejected
because it conflicted with share-on-pass idioms. The final paper does
not use the historical 26/53 or 53/53 figures as fresh experimental
results. The current pinned `run_tests.sh` list is available through
the optional suite runner, and no full-suite count is asserted without
a preserved run.

At `07ef273`, p4 and p5 change from real-free failures to clean plain
and ASan outcomes. All five plain probes exit 0. p2 and p3 still have
LSan reports, so this is not a leak-freedom result. The two fixes were
run together, not as a complete ablation.

## Allocator and tooling notes

- Leak mode leaves `mantiq_free` as a no-op after its checks. The runner
  derives leak sources by replacing only the probe override's final
  free call with `return`.
- Real-free mode retains the canonical probe override: null-safe,
  arena-aware, then libc `free`.
- p4's ASan SEGV depends on the arena-guard stub in the probe build.
- ASan instruments generated probe binaries, not the compiler itself.
- `ASAN_OPTIONS=detect_leaks=1:exitcode=1` and
  `LSAN_OPTIONS=report_objects=1` are recorded in environment JSON.
- Raw logs are durable under `data/raw/`; no result depends on an old
  `/tmp/opencode` report.

See `notes/research-report-revision.md` for the complete review-action
mapping and verification status.
