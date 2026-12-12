# Who Owns This Buffer?

**Revision r3, dated 2026-12-12.**

Research paper and artifact for *Who Owns This Buffer? A Failure Study
of Shallow Aliases and Automatic Drop in a Self-Hosted Compiler*.

**Public artifact:** <https://github.com/nizam-mantiq-lang/paper-autodrop>

- [Compiled paper](https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/writing/main.pdf)
- [Experimental data](https://github.com/nizam-mantiq-lang/paper-autodrop/tree/master/data)
- [Raw sanitizer and detector logs](https://github.com/nizam-mantiq-lang/paper-autodrop/tree/master/data/raw)
- [Lean mechanization](https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/code/formal/Calculus.lean)
- [Lean verification log](https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/formal_verification.txt)
- [Artifact manifest](https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/artifact_manifest.json)
- [Reproduction scripts](https://github.com/nizam-mantiq-lang/paper-autodrop/tree/master/code)
- [Clean-clone reproduction record](https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/reproduction_r3.json)
- [Clean-clone execution log](https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/reproduction_r3.log)
- [R3 driver verification log](https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/reproduction_r3_selfcheck.log)

The study concerns ownership and automatic destruction in Nizam/Mantiq.
It does not claim that affine types or scope-based drop are unsound in
general, and it excludes the environmental stale-cache double-free.

## Current result structure

- Six historical instances in five operation classes.
- Five user-level probes, with p5 representing two alias-return cases.
- Baseline replay at `91a43d2`; repairs and benchmark at `07ef273`.
- M01 evaluated against four named test files and a self-compilation
  path, plus clean-versus-mutant corpus differentials.
- Lean witness counterexamples, a general no-free theorem, and a
  restricted general preservation theorem for deep-copy repair (b).
- Raw sanitizer logs, full environment provenance, 21-trial benchmark
  summaries, generated result tables, and an artifact manifest.

## Layout

```text
writing/           Typst manuscript, bibliography, generated tables
notes/             Corpus, historical notes, report-action checklist
code/              Probes, runners, benchmark, formal model, generators
data/              CSV/JSON results, raw reports, environments, manifest
figures/           Figures
```

`writing/sections/artifact.typ` is the reader-facing reproduction guide.
`code/README.md` documents the scripts. The report-action checklist is
`notes/research-report-revision.md`.

## Build

```sh
python3 code/generate_results.py
bash code/formal/check.sh
python3 code/check_references.py
python3 code/validate_artifacts.py
typst compile writing/main.typ
python3 code/generate_manifest.py
```

For full pinned-compiler and experiment reproduction, see
`code/README.md` or run `code/bootstrap_pinned.sh` followed by
`code/reproduce.sh` with the worktree variables shown there.

## Evidence rules

Every number in the copy traces to a script in `code/` and an output in
`data/`. Corpus and portstress tables are generated from those outputs.
Plain and sanitizer outcomes are not conflated. Historical incidents,
residual clean-compiler probe failures, and differential M01 detections
are separate populations. Leak mode is not called generally memory
safe, and formal claims are limited to the checked-in calculus.
