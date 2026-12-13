#heading(level: 1, numbering: none)[Appendix A: Public Artifact and Reproduction] <artifact>

#let artifact-repo = "https://github.com/nizam-mantiq-lang/paper-autodrop"

The public artifact is available at
#link(artifact-repo)[github.com/nizam-mantiq-lang/paper-autodrop].
It contains the paper, compiled PDF, five probes, mutation patch,
compiler and detector runners, Lean source, raw reports, per-trial
timings, and generated result tables. No result in this revision depends
on a private CSV or an ephemeral sanitizer log. GitHub `master` links
track the latest published revision; `data/artifact_manifest.json` pins
source revisions and file hashes for this paper.

#heading(level: 2, numbering: none)[A.1. Online resource map] <online-resources>

#figure(
  table(
    columns: 3,
    align: left,
    [*Resource*], [*Repository path*], [*GitHub*],
    [Paper and PDF], [`writing/`, `writing/main.pdf`], [#link("https://github.com/nizam-mantiq-lang/paper-autodrop/tree/master/writing")[source] / #link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/writing/main.pdf")[PDF]],
    [Corpus results], [`data/corpus_*.csv`], [#link("https://github.com/nizam-mantiq-lang/paper-autodrop/tree/master/data")[browse data]],
    [Corpus raw evidence], [`data/raw/corpus/`], [#link("https://github.com/nizam-mantiq-lang/paper-autodrop/tree/master/data/raw/corpus")[logs]],
    [M01 detector results], [`data/mutation_m01_*.csv`], [#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/mutation_m01_targeted.csv")[targeted] / #link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/mutation_m01_self.csv")[self]],
    [M01 detector raw evidence], [`data/raw/detectors/`], [#link("https://github.com/nizam-mantiq-lang/paper-autodrop/tree/master/data/raw/detectors")[logs]],
    [Portstress summary], [`data/portstress.csv`], [#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/portstress.csv")[CSV]],
    [All timing trials], [`data/portstress_runs.csv`], [#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/portstress_runs.csv")[CSV]],
    [Environment records], [`data/environment_*.json`], [#link("https://github.com/nizam-mantiq-lang/paper-autodrop/tree/master/data")[browse data]],
    [Lean mechanization], [`code/formal/Calculus.lean`], [#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/code/formal/Calculus.lean")[source]],
    [Lean verification], [`data/formal_verification.txt`], [#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/formal_verification.txt")[audit]],
    [Parsed result summary], [`data/result_summary.json`], [#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/result_summary.json")[JSON]],
    [Artifact checksums], [`data/artifact_manifest.json`], [#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/artifact_manifest.json")[manifest]],
    [Experiment scripts], [`code/`], [#link("https://github.com/nizam-mantiq-lang/paper-autodrop/tree/master/code")[browse code]],
  ),
  caption: [Public artifact resources. Directory links browse related files; file links open the exact evidence.],
) <resource-table>

The corpus CSVs cover ten allocator, instrumentation, and compiler
configurations. Their rows identify the probe, exit, revision, variant,
compiler hash, and raw output. Raw corpus logs include p1 and p5 double
frees, p4's deallocation SEGV, and LSan allocation details. A `false`
detection field in the M01 CSVs means that check did not kill the
mutant. Portstress summaries include median, mean, sample standard
deviation, range, sizes, revisions, and hashes; the trials CSV includes
all warm-up and measured samples. `data/portstress_protocol.json`
records the schedule and timing scope.

#heading(level: 2, numbering: none)[A.2. Compiler provenance] <compiler-provenance>

The experiments use three explicitly identified compilers. Full source
revisions and additional environment details are also in
`data/artifact_manifest.json` and `data/environment_*.json`.

- *Clean baseline:* Mantiq commit
  #link("https://github.com/nizam-mantiq-lang/mantiq/commit/91a43d21e944e32dce491619804a80db3e42fcea")[`91a43d21e944e32dce491619804a80db3e42fcea`],
  using the committed v0.2.0 release seed. Compiler SHA-256:
  `5aaa80628b2ede2dbbc666b977c938c8c36f3e6b8272fae3703a3a8328f2fe35`.
- *M01:* the same source plus the public
  #link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/code/mutation/mut01_is_aliasing_init_off.patch")[two-site mutation patch].
  Compiler SHA-256:
  `48e16ec424acd0cc69a7c771ad572fe7f30b18df25b6bebb6fb14ee2a8a694f6`.
- *Fixed and benchmark:* Mantiq commit
  #link("https://github.com/nizam-mantiq-lang/mantiq/commit/07ef273046f3e49c52e12022b4a558f1b3cd190e")[`07ef273046f3e49c52e12022b4a558f1b3cd190e`],
  built through two generations. Compiler SHA-256:
  `d0121df41cfb968e6c7275a7481a4333f61e5f0fbcc7b05d584bb146da626a20`.

The historical failure record is the pinned
#link("https://github.com/nizam-mantiq-lang/mantiq/blob/91a43d21e944e32dce491619804a80db3e42fcea/docs/runtime-elimination-notes.md")[runtime-elimination engineering log].
The p4 literal-copy repair is at
#link("https://github.com/nizam-mantiq-lang/mantiq/commit/bcc4b6bc80b23caf22d3fb31d5fc60f5a8a1403a")[`bcc4b6b`],
and the final p5 alias-return rule is at
#link("https://github.com/nizam-mantiq-lang/mantiq/commit/07ef273046f3e49c52e12022b4a558f1b3cd190e")[`07ef273`].

#heading(level: 2, numbering: none)[A.3. Reproduction] <reproduction>

Clone the public artifact and a Mantiq checkout containing commits
`91a43d2` and `07ef273`:

```
git clone https://github.com/nizam-mantiq-lang/paper-autodrop.git
git clone https://github.com/nizam-mantiq-lang/mantiq.git
```

The experiments require Zig 0.14.1, Clang, Lean 4.36.0, Typst,
`patchelf`, and standard POSIX tools. Set `MANTIQ_REPO` to the Mantiq
checkout and `ZIG14` to the Zig 0.14.1 executable. From the
`paper-autodrop` directory, create fresh clean, M01, and fixed worktrees,
check the native canary, and perform the two-generation builds:

```
MANTIQ_REPO=/path/to/mantiq \
WORK_ROOT=/tmp/opencode/autodrop-repro \
ZIG14=/path/to/zig-0.14.1 \
  bash code/bootstrap_pinned.sh
```

The resulting worktrees feed the complete reproduction driver:

```
CLEAN_DIR=/tmp/opencode/autodrop-repro/clean \
M01_DIR=/tmp/opencode/autodrop-repro/m01 \
FIXED_DIR=/tmp/opencode/autodrop-repro/fixed \
RUNS=21 WARMUPS=3 \
  bash code/reproduce.sh
```

The driver replays all ten corpus configurations, runs the targeted and
self-compilation detectors, measures portstress, checks the Lean
development, validates the evidence, regenerates both result tables,
compiles this PDF, and writes the artifact manifest. Set
`RUN_OFFICIAL_SUITE=1` to additionally run every test file listed by the
fixed revision's official `src/tests/run_tests.sh`; that optional run is
not used for the M01 claims in this paper.

Individual experiments can be rerun with
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/code/corpus/run_corpus.sh")[`code/corpus/run_corpus.sh`],
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/code/mutation/run_detectors.py")[`code/mutation/run_detectors.py`],
and
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/code/portstress/run_portstress.sh")[`code/portstress/run_portstress.sh`].
After any data change, run
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/code/generate_results.py")[`code/generate_results.py`]
and
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/code/validate_artifacts.py")[`code/validate_artifacts.py`]
before compiling the paper.

#heading(level: 2, numbering: none)[A.4. Formal and interpretation checks] <artifact-checks>

#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/code/formal/check.sh")[`code/formal/check.sh`]
recompiles the calculus, rejects proof placeholders, records the principal
theorem statements with `#check`, and records axiom dependencies in the public
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/formal_verification.txt")[Lean verification log].
The reported dependencies are only `propext`, `Classical.choice`, and
`Quot.sound` where required. The validator independently checks the
principal corpus differentials, detector counts, all 96 portstress
rows, recomputed statistics, raw logs, RQ labels, and forbidden
characters.

A plain exit of 0 is not equivalent to an ASan/LSan exit of 0. Leak
sizes are read from LSan summaries and include direct and indirect
components. p4's result depends on the arena stub, and p2/p3 leak
causation is not inferred from leak presence. The benchmark's explicit
clone is a repair-(b) proxy. Formal claims are limited to the checked-in
calculus and its stated initial invariants. These distinctions are part
of the artifact contract, not optional reading.

#heading(level: 2, numbering: none)[A.5. Clean-clone reproduction check] <reproduction-verification>

*Terminology and revision boundary.* Here, *reproduction* means that the
author reruns the artifact from a fresh public clone. *Independent
replication* means that another researcher executes it, ideally on
another machine. I claim only the former. The first run below verifies
the r2 experimental artifact; the second run verifies the actual r3
driver. Later commits add raw-evidence exports and editorial
clarifications without changing the corpus outcomes, benchmark data, or
Lean theorem source.

To test the published artifact rather than only its documentation, a
fresh public clone of
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/commit/f0997281649d8bc9c080a65db176612f27d1f156")[r2 commit `f099728`]
was built with new compiler worktrees. The run matched all 50 corpus
classifications across plain and sanitizer configurations and all six
general-detector outcomes: four targeted test files, M01
self-compilation as the fifth outcome, and one end-to-end build-and-run
of `test_borrowck.nz` by the self-built compiler as the sixth outcome.
The build and run together count as one outcome, not two. The run also
regenerated @portstress-table from all 96 raw timing rows, matched the
Lean theorem source, compiled the manuscript PDF, and passed the
complete artifact validator. The public evidence is the
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/reproduction_r2.json")[machine-readable reproduction record],
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/reproduction_r2.log")[full execution log],
and
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/reproduction_r2_compilers.csv")[rebuilt compiler identities].
The fresh timing summary is also available as
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/reproduction_r2_portstress.csv")[`data/reproduction_r2_portstress.csv`].
The complete fresh inputs are exported under
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/tree/master/data/reproduction_r2")[`data/reproduction_r2/`]:
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/tree/master/data/reproduction_r2/raw/corpus")[sanitizer reports],
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/tree/master/data/reproduction_r2/raw/detectors")[detector logs],
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/reproduction_r2/portstress_runs.csv")[all 96 timing rows],
and the
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/reproduction_r2/formal_verification.txt")[fresh Lean audit].
Exported CSV paths point to those fresh files, not to the original r2 logs.

#include "../generated/reproduction.typ"

@reproduction-table compares the published and fresh-clone medians. It
is not a requirement that wall-clock values be identical. The rebuilt
fixed compiler has a different SHA-256 hash from the original, recorded
in the comparison artifact, so bit-for-bit compiler determinism is not
claimed. Source revisions and the Lean theorem source do match.

This verification was run by the author on the same host. It is a
clean-clone reproduction check, not independent third-party replication
or evidence from independent hardware. Independent execution by another
researcher remains a submission-readiness check, not a result claimed
here.

A second fresh public clone then executed the complete r3 driver at
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/commit/b63e88ca0f4154bf7000e5fff4f4e7698d8fb91c")[commit `b63e88c`],
using the compiler worktrees whose bootstrap had already been
verified. That run completed all ten corpus configurations and again
matched all 50 corpus classifications across plain and sanitizer
configurations and all six detector outcomes just defined. It regenerated
the portstress table from all 96 trials, printed the exact Theorem 2 and Theorem 3
statements with `#check`, compiled the manuscript PDF, and passed the
complete artifact validator. Its
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/reproduction_r3_selfcheck.json")[verification record]
and
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/blob/master/data/reproduction_r3_selfcheck.log")[full r3 driver log]
are public. Its fresh CSVs, sanitizer reports, detector logs, environment
records, timing rows, and formal audit are exported under
#link("https://github.com/nizam-mantiq-lang/paper-autodrop/tree/master/data/reproduction_r3_selfcheck")[`data/reproduction_r3_selfcheck/`].
This second run reused verified compilers rather than rebuilding them,
and it has the same third-party and hardware limits.
