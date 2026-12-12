= Evaluation <evaluation>

The baseline replay uses `91a43d2`, M01 uses that revision with the two
heuristic return sites changed, and the p4/p5 repairs and portstress
benchmark use `07ef273`. These are separate experimental subjects, not
one claimed universal pin. Every result row records a revision and a
compiler-binary SHA-256 digest. #link(<artifact>)[Appendix A] lists the raw logs, complete
commands, and machine-readable summaries.

#heading(level: 2)[Setup and reproducibility] <experimental-setup>

The host is an x86-64 Arch Linux system with kernel 7.3.5-arch1-1, an
Intel Core i3 M380 CPU at 2.53 GHz with two physical cores and four
logical CPUs, and 1,910,546,432 bytes of RAM. The compiler reports
`Nizam Self-Hosting Compiler v0.2.0`. Compilers were rebuilt with the
repository's two-generation bootstrap and Zig 0.14.1. Probe builds use
`--no-cache --lib-dir SOURCE`, without `--debug`; the pinned native
compiler's default release link flags are `-O2 -fno-strict-aliasing`.
The exact flags, paths, source status, binary hashes, and tool versions
are in `data/environment_*.json`.

Plain probe links use the system Zig 0.17.1; this is distinct from the
Zig 0.14.1 bootstrap toolchain. AddressSanitizer (ASan) instruments
each generated probe binary, not the compiler process itself
@serebryany-asan. Clang 23.1.5 supplies the sanitizer instrumentation
and LeakSanitizer (LSan) run time @clang-lsan. The checked-in shims
disable the incompatible Zig ASan link path and add
`-fsanitize=address -g` through Clang. Sanitizer runs use
`ASAN_OPTIONS=detect_leaks=1:exitcode=1` and
`LSAN_OPTIONS=report_objects=1`. Raw build and run logs are preserved
under `data/raw/`; leak sizes in the generated table are parsed from
those logs rather than copied from notes.

Default probe builds use *leak mode*: `mantiq_free` performs its checks
but does not free. The canonical probes contain a translation-unit
override that restores real freeing. For leak-mode replay, the runner
mechanically replaces only the override's final `free(ptr_val)` with
`return`, retaining the checks. Thus each allocator regime is explicit
in the CSV schema, and the same checked-in probe can reproduce both.

The workloads are deterministic and use no random inputs or random
seed. Corpus runs are single diagnostic replays, not timing samples.
The portstress protocol is described separately in @rq4. Verification
has two explicit revision boundaries. The r2 experimental artifact at
`f099728` was reproduced first. The actual r3 driver at `b63e88c` was
then executed in a second fresh public clone. Both runs matched all 50
corpus classifications across plain and sanitizer configurations and all
six detector outcomes, regenerated @portstress-table from raw trials,
and compiled the manuscript PDF. Later commits add raw-evidence exports
and editorial clarifications without changing the corpus outcomes,
benchmark data, or Lean theorem source. #link(<reproduction-verification>)[Appendix A.5]
distinguishes these checks from independent third-party replication.

#heading(level: 2)[RQ1: Which probe failures remain at the baseline revision?] <rq1>

#include "../generated/corpus.typ"

Three findings follow from @matrix:

- *Two of five clean probes expose residual free-related failures.*
  In real-free plain runs at `91a43d2`, p4 exits 134 with an invalid
  pointer report and p5 exits 134 with a double free. Under ASan, p4
  is a SEGV in deallocation and p5 is a double free. The p4 outcome is
  conditional on the probe's arena-guard stub, which cannot classify
  the static address correctly; it is not equally environment-
  independent as p5.
- *Leak mode masks invalid frees but does not eliminate leak reports.*
  All plain leak-mode runs exit 0, including p4 and p5. With LSan
  enabled, p1, p2, and p5 still exit 1 with leak reports in both clean
  and M01 leak-mode runs. This is why a plain zero exit must not be
  reported as sanitizer cleanliness.
- *Residual leaks are configuration-specific observations.* Real-free
  p2 and p3 have LSan reports in clean, M01, and fixed runs. The totals
  are shown per cell, including direct and indirect components. Their
  presence alone does not identify a unique drop path or prove that
  `is_aliasing_init` caused them. In contrast, clean real-free p1 has
  no LSan report, so suppression of its alias drop does not leak in
  that probe: the surviving list owner reclaims the buffer.

#heading(level: 2)[RQ2: Does the tested suite detect M01?] <rq2>

M01 disables both `return True` sites in `is_aliasing_init`. Following
standard mutation-testing terminology, a detector kills the mutant if
it fails under M01 while the corresponding clean check passes
@jia-harman-mutation. I report this one killed/not-killed observation,
not a statistical mutation score.

The targeted detector harness builds and runs
`test_borrowck.nz`, `test_nll_borrowck.nz`,
`test_cfg_loops_nll.nz`, and `test_cfg_branch_disjoint.nz` under M01.
It then builds the compiler with M01 and uses that self-built compiler
on `test_borrowck.nz`. Thus the six general-detector outcomes are the
four test files, successful M01 self-compilation as the fifth outcome,
and one end-to-end build-and-run of `test_borrowck.nz` by that self-built
compiler as the sixth outcome. The build and run together form one
outcome, not two. Per-file build logs, run logs, exit codes, and binary hashes are in `data/mutation_m01_*.csv` and
`data/raw/detectors/`. The selected general detectors do not kill M01.

The real-free differential probe does kill it: p1 is clean in the
clean plain and ASan runs, but exits 134 in the M01 plain run and
reports an ASan double free in the M01 sanitizer run. The preserved p1
report places both frees in `main`. This is one differential probe out
of five in the current real-free replay. p4 and p5 fail under both
clean and M01 compilers, so they are *pre-existing residual failures*,
not differential M01 detections. The current leak-mode replay provides
no additional clean-versus-M01 detection; an earlier p3 glibc abort
was not reproduced and is not counted.

Accordingly, the tested general-detector outcome is 0/1 mutants killed
and the targeted real-free corpus outcome is 1/1 mutants killed. At
probe granularity, the differential real-free detection is 1/5. These
units answer different questions and are not interchangeable. This
existence case suggests a coverage gap in the tested detectors; it does
not establish general inadequacy of the full project suite.

#heading(level: 2)[RQ3: Can the two residual probe failures be repaired?] <rq3>

Two compiler changes at `07ef273` target the clean-compiler p4 and p5
failures:

- *p4, owned literal copies.* A literal reaching a String-typed
  initializer through a `cstr` cast bypassed the owned-copy path. The
  repair unwraps the cast so the existing clone path owns a fresh copy
  @mantiq-literal-fix. This is a construction-boundary instance of
  repair (b).
- *p5, narrow alias-return argument moves.* When a resolvable callee's
  return annotation and an argument's declared annotation name the same
  non-base type, the argument is marked moved. Its scope drop is
  suppressed and later use is a use-after-move error. This is a narrow
  ownership-transfer rule related to repair (a), not a compiler-wide
  implementation of deep constructors @mantiq-alias-fix.

A broad move-on-pass attempt was rejected during development because it
changed the language's existing share-on-pass contract. The final rule
is intentionally narrower; this paper does not convert that design
rejection into a general performance or suite-coverage claim.

At `07ef273`, all five real-free plain probes exit 0. Under ASan/LSan,
p1, p4, and p5 also exit 0, while p2 and p3 retain the leak reports in
@matrix. The fixes were evaluated together, so this matrix is not a
full ablation that isolates every interaction between them. It shows
that the targeted invalid-free outcomes disappeared in this harness,
not that the compiler is fully bug-free or leak-free.

#heading(level: 2)[RQ4: What does the deep-copy proxy cost?] <rq4>

The portstress workload builds a 2,048-element `List[String]`, then
performs 400 rounds of by-value element reads and `strlen` checksums,
for 819,200 reads. The clone configurations insert an explicit
`String.make` copy after each read. They are *source-level proxies* for
repair (b), not measurements of automatically implemented deep-copy
semantics. All configurations must produce the same checksum,
`total=11468800`; the measurement script rejects any other output.

Each configuration has 3 warm-ups and 21 measured wall-clock trials.
Configuration order rotates at each trial index to reduce fixed-order
drift. `time.perf_counter_ns` measures process startup, the workload,
and the final stdout write. No CPU affinity, frequency governor, or
background-load isolation is claimed. The script retains warm-up and
measured samples in `data/portstress_runs.csv` and computes the median,
mean, sample standard deviation, minimum, and maximum in
`data/portstress.csv`.

#include "../generated/portstress.typ"

@portstress-table reports both central tendency and variability, with
paired baselines for every ratio and `.text` delta. The clone proxy's
cost is substantially larger than the allocator-only comparison in
this workload. These are *end-to-end configuration ratios*, not an
isolated measurement of deep-copy semantics. They combine at least four
effects: explicit copy work and memory traffic; allocation and allocator
metadata costs; reclamation behavior and working-set growth; and process
startup, dynamic linking, and final-output overhead. Shared startup cost
can dampen a ratio, while allocator behavior can increase or decrease
it. The real-free baseline's lower median in this sample also cautions
against assuming that a no-op free must be faster in every
configuration.

The leak-plus-clone configuration performs 819,200 explicit clones
without reclaiming them during execution, but no heap profile or
allocation-latency trace was collected. I therefore do not claim that
allocator pressure, or copying alone, caused the observed ratios. The
standard deviations describe dispersion among these 21 trials on this
host. They are not between-machine variances, confidence intervals for
other workloads, or evidence of general performance stability. Binary
and `.text` sizes are measurements of one linked artifact per
configuration, not a rebuild distribution, so we do not call their
differences noise.

Repair (a)'s broad form is a language-semantics change and repair (c)
requires a runtime ABI design; neither has a defensible runtime number
at this pin. Repair (d)'s evidence is diagnostic, not a constant leak
cost: p1 shows that a surviving owner can reclaim a suppressed alias's
buffer. The p4 compiler fix is one literal clone, whereas portstress
measures a clone at every loop read. Those costs must not be conflated.

#heading(level: 2)[Evaluation-specific limitations] <eval-limits>

This is one synthetic, p1-heavy workload on one host and toolchain.
The short running times make process startup and system activity
relevant, even with interleaving and warm-ups. Repeated trials describe
this run's variability; they are not a confidence interval for other
machines or workloads. Corpus diagnostics are single replays, and the
non-reproduced historical p3 abort shows that allocator-dependent
outcomes can vary. @threats consolidates the remaining construct,
formal, and external-validity limitations without duplicating the
method details here.
