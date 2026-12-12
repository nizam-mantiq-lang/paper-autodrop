# Research report revision checklist

For the subsequent narrow r3 verification pass, see `notes/revision-r3.md`
and `notes/reproduction-r2.md`.

Source report: `Research Report on _“Who Owns This Buffer_ A Failure Study of Shallow Aliases and Automatic Drop in .pdf`.
Revision date: 2026-12-12. Manuscript revision: r2.

## Action items from the report

- [x] **1. Add missing references.** Added primary RustBelt, Oxide,
  Polonius/NLL, Rust Copy/drop-check/destructor, C++, Swift SE-0390 and
  SE-0437, Val/Hylo, Xu et al., mutation testing, ASan/LSan, and Lean 4
  records. Research papers have venue, volume, page, and DOI metadata.
  Compiler claims also link the pinned engineering log, allocator,
  borrow checker, and repair commits.
- [x] **2. Clarify experimental data and raw artifacts.** Every corpus
  configuration has CSV rows, raw build/run logs, environment JSON, and
  compiler-binary hashes. `data/artifact_manifest.json` maps binary
  identities to full source revisions and artifact checksums.
  `code/bootstrap_pinned.sh` and `code/reproduce.sh` provide the complete
  process.
- [x] **3. Fix count discrepancies.** The terminology is six historical
  instances, five operation classes, and five probes. p5 represents #1
  and #2. Clean residual failures are two of five probes, not two of six
  historical families. Five incidents had historical fixes and #5 was
  pending.
- [x] **4. Renumber and remove duplicates.** Abstract is unnumbered.
  RQ1 through RQ4 occur once, in order. Cross-references use Typst
  labels, not handwritten section/table numbers. General threats are
  consolidated in Discussion; Evaluation retains only method-specific
  limitations.
- [x] **5. Align tables and prose.** `code/generate_results.py` builds
  both empirical tables from CSVs and raw reports. Every corpus cell is
  explicitly plain exit / ASan+LSan outcome. p2/p3 leak totals are
  parsed per configuration. The old p3 `0 (glibc assert)` contradiction
  is gone; its earlier abort was not reproduced and is not counted as a
  current M01 detector.
- [x] **6. Improve benchmark descriptions.** Recorded CPU, cores,
  memory, OS, compiler revision/hash, linker/sanitizer versions,
  optimization flags, deterministic workload, timing scope, and lack of
  isolation controls. Portstress uses 3 warm-ups and 21 measured trials
  per configuration with rotating order. Raw samples are retained.
- [x] **7. Tighten formal semantics.** A1-A4 are explicit model rules.
  The paper describes the implemented three-type, four-expression,
  big-step calculus and its omissions. Theorem 1 is witness-level;
  Theorem 2 is general for the no-free fragment from a clean freed set;
  Theorem 3 is general for `tcheck2`/`CtxInv` under repair (b), not for
  full Nizam. Repairs (a), (c), and (d) remain witness-level. Repair (c)
  now shares addresses and increments counts; a concrete theorem checks
  p1's two owners.
- [x] **8. Moderate mutation claims.** M01 is one hand-crafted mutant
  at one revision. Four named test files and the self-compilation path
  have preserved non-detection logs. Mutation-level, differential-probe,
  and clean-compiler residual counts are separate. No full-suite or
  statistical adequacy claim is made.
- [x] **9. Clarify leak-mode safety.** The paper uses
  dangling-pointer safety in the modeled no-free regime, not general
  memory safety. It distinguishes allocator masking from drop-glue
  behavior, includes LSan outcomes, and states unbounded-growth and
  resource-safety limitations.
- [x] **10. Expand threats and limitations.** Discussion covers small
  retrospective corpus, proxy probes, one mutation, selected detectors,
  multiple revisions, combined fixes, frozen builder, guard stub,
  sanitizer scope, non-reproduced p3 abort, benchmark realism, lack of
  causal memory profiling, formal omissions, and resource safety.
- [x] **11. Remove forbidden em dashes.** No U+2014 occurs under
  `writing/`. Empty table baselines use words rather than dash glyphs.

## Verification evidence

- `typst compile writing/main.typ`: succeeds; the PDF has populated
  references and sequential section/RQ numbering.
- `bash code/formal/check.sh`: succeeds with Lean 4.36.0, zero proof
  placeholders, and only standard Lean axiom dependencies. Output is in
  `data/formal_verification.txt`.
- Ten corpus configurations: `data/corpus_*.csv` and
  `data/raw/corpus/`.
- M01 targeted detectors: 4/4 pass without killing M01. Self-compile and
  self-built `test_borrowck.nz`: 2/2 pass without killing M01. See
  `data/mutation_m01_*.csv` and their JSON summaries.
- Portstress: 96 raw rows, comprising 4 configurations times (3 warmups
  + 21 measured trials). See `data/portstress_runs.csv` and
  `data/portstress.csv`.
- `python3 code/generate_results.py`: regenerates the displayed tables
  and `data/result_summary.json` from those artifacts.

## Report recommendations corrected rather than copied

The source report was not treated as bibliographic ground truth:

- ASan is credited to Serebryany, Bruening, Potapenko, and Vyukov, not
  Kostiainen et al.
- Polonius is not cited as an OOPSLA 2020 paper. NLL and Polonius are
  distinguished, with the 2026 Wu et al. result scoped to Core MIR.
- Hylo is not described as implicitly deep-copying every read. Current
  primary documentation emphasizes independence and explicit copying.
- Theorem 3 was already completed in the artifact. It is described as a
  big-step preservation theorem for the restricted calculus, not as a
  witness-only or small-step full-language proof.
- The subject is Nizam/Mantiq, not the Rust compiler.
- Fresh experiments supersede old minima and incomplete sanitizer
  summaries. In particular, real-free was faster than leak mode in the
  new portstress sample, so the old +1.6% narrative is removed.

## Public appendix follow-up

- [x] Converted the artifact guide into Appendix A, with online resource,
      compiler provenance, reproduction, and verification subsections.
- [x] Added direct GitHub links to the paper, compiled PDF, CSVs, raw
      logs, timing trials, Lean source and audit, scripts, and manifest.
- [x] Added public clone commands and full compiler source provenance.
- [x] Published the revised artifact at
      <https://github.com/nizam-mantiq-lang/paper-autodrop>. The local
      research-report PDF is intentionally not part of the publication.

## Explicit future work, not hidden omissions

General proofs for repairs (a), (c), and (d), a compiler-to-calculus
correspondence theorem, leak-freedom proofs, broader mutant sampling,
additional compiler revisions, a full M01 official-suite run, memory
profiles for causal allocator analysis, and more realistic workloads
remain future work. The manuscript names each boundary rather than
claiming it is already addressed.
