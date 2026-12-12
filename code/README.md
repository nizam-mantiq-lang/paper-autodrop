# Experiment and artifact guide

Every empirical number in the paper traces to scripts here and outputs
in `../data/`. The displayed corpus and portstress tables are generated,
not hand-maintained.

## One-command reproduction

Prepare the three pinned source trees and compilers:

```sh
WORK_ROOT=/tmp/opencode/autodrop-repro bash code/bootstrap_pinned.sh
```

Run all corpus, detector, benchmark, proof, table, PDF, and manifest
steps:

```sh
CLEAN_DIR=/tmp/opencode/autodrop-repro/clean \
M01_DIR=/tmp/opencode/autodrop-repro/m01 \
FIXED_DIR=/tmp/opencode/autodrop-repro/fixed \
RUNS=21 WARMUPS=3 bash code/reproduce.sh
```

Set `RUN_OFFICIAL_SUITE=1` for the optional fixed-compiler official
suite. That run is not used for the paper's M01 claim.

## Components

- `bootstrap_pinned.sh`: creates `91a43d2` clean/M01 and `07ef273`
  fixed worktrees, applies the mutation, runs two-generation builds,
  checks the canary, and records binary identities.
- `record_environment.py`: records host, tool, flag, source, and binary
  provenance in `data/environment_*.json`.
- `corpus/`: five user-level probes and `run_corpus.sh`. Ten modes cover
  leak/real-free, plain/ASan+LSan, and clean/M01/fixed compilers. Raw
  logs go to `data/raw/corpus/`.
- `mutation/`: M01 patch and `run_detectors.py`. Targeted and
  self-compilation results are in `data/mutation_m01_*.csv`; optional
  official-suite support uses the exact list in `run_tests.sh`.
- `portstress/`: synthetic repair-(b) cost proxy. `measure.py` retains
  every warm-up and measured trial and computes median, mean, sample
  standard deviation, and range.
- `formal/`: Lean 4 calculus and `check.sh`, which compiles the proofs,
  checks placeholders, and records axiom dependencies.
- `generate_results.py`: parses raw reports and CSVs, then writes
  `writing/generated/{corpus,portstress}.typ` and
  `data/result_summary.json`.
- `check_references.py`: checks duplicate and uncited bibliography
  entries, required sources, DOI metadata fields, and preprint labels.
- `validate_artifacts.py`: checks corpus differentials, detector counts,
  all 96 timing rows, recomputed statistics, raw logs, proof axioms,
  RQ labels, and forbidden characters.
- `compare_reproduction.py`: compares a fresh public clone with the
  published artifact, checks corpus classifications across plain and
  sanitizer configurations plus detector outcomes, regenerates Table 5,
  verifies theorem-source identity, and writes `data/reproduction_r2*`
  plus Appendix A.5's comparison table.
- `reproduction_export.py`: exports fresh CSVs, raw sanitizer and
  detector reports, environment records, and all 96 timing rows, rewrites
  public paths, and revalidates every exported corpus classification.
- `record_selfcheck.py`: validates the r3 driver and exports its complete
  fresh inputs under `data/reproduction_r3_selfcheck/`.
- `generate_manifest.py`: writes full source revisions and SHA-256
  artifact checksums to `data/artifact_manifest.json`.

## Data interpretation

A plain exit of 0 is not sanitizer cleanliness. Corpus table cells pair
plain and ASan+LSan outcomes. Leak sizes come from LSan summaries and
include direct and indirect allocations. The p4 invalid-free outcome
depends on the probe arena-guard stub. Leak presence does not establish
which drop caused it.

Portstress measures an explicit `String.make` clone, not a completed
compiler-wide deep-copy implementation. It uses deterministic input and
no random seed. CPU affinity and frequency isolation are not claimed.

The formal artifact proves results about its restricted calculus only.
Theorem 3 covers all `tcheck2`-accepted statements under `CtxInv` for
repair (b); repairs (a), (c), and (d) remain witness-level.
