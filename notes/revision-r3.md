# Revision r3 verification and narrow-review checklist

Revision date: 2026-12-12. This is a narrow follow-up to r2, not a
restructuring of the paper.

## P0: reproduction and proof verification

- [x] Cloned the public r2 artifact at
  `f0997281649d8bc9c080a65db176612f27d1f156` into a fresh directory.
- [x] Cloned Mantiq independently and created fresh clean, M01, and
  fixed worktrees using `code/bootstrap_pinned.sh`.
- [x] Completed the two-generation compiler builds and native canary.
  The first attempt stopped on a `/tmp` disk-quota error. Temporary
  experiment worktrees were cleaned and the complete run restarted from
  an empty verification directory; no failed run is counted as evidence.
- [x] Replayed all ten corpus configurations. All 50 corpus
  classifications across plain and sanitizer configurations match the
  published artifact. Leak-total differences: zero in this reproduction.
- [x] Matched all six general-detector outcomes: four targeted files,
  M01 self-compilation as the fifth, and one end-to-end build-and-run of
  `test_borrowck.nz` by the self-built compiler as the sixth. The build
  and run together count as one outcome, not two.
- [x] Regenerated the benchmark table from 96 raw timing rows. The fresh
  artifact validator recomputed all statistics successfully.
- [x] Compiled the published Lean source, with zero placeholders and
  only standard Lean axiom dependencies. The theorem source hash matches.
- [x] Extended `code/formal/check.sh` with `#check` output for the
  principal theorem statements, making their exact formal types visible
  in `data/formal_verification.txt`.
- [x] Recorded the full clean-clone log, machine-readable comparison,
  rebuilt compiler identities, and reproduced portstress CSV in
  `data/reproduction_r2*`.
- [x] Ran the complete r3 driver from a second fresh public clone at
  `b63e88ca0f4154bf7000e5fff4f4e7698d8fb91c`. It completed all corpus
  configurations, regenerated 96 timing rows and the table, printed the
  exact Theorem 2 and Theorem 3 statements with `#check`, and passed the
  complete artifact validator. Evidence: `data/reproduction_r3_selfcheck.*`.
  This second run reused the already verified compiler worktrees.

**Boundary:** this was an author-run clean-clone reproduction on the same
host, not independent third-party replication or independent hardware.
The rebuilt fixed compiler has a different SHA-256 hash from the
original, so bit-for-bit compiler determinism is not claimed. Source
revisions and theorem source match. Third-party execution remains a
submission-readiness check.

## P1: bibliography and formal interpretation

- [x] Marked Wu, Wang, and Chen as a 2026 arXiv preprint in both the
  bibliography and prose. It is not described as peer-reviewed
  consensus. Oxide's record is also explicitly identified as an arXiv
  preprint.
- [x] Added the C++ working draft's `shared_ptr` and `unique_ptr`
  sections. Related Work and repair (c) now distinguish last-owner
  shared release from exclusive noncopyable ownership.
- [x] Added Yang, Chen, Eide, and Regehr's PLDI 2011 Csmith paper,
  connecting the targeted probe to broader randomized differential
  compiler testing without claiming that one probe replaces it.
- [x] Verified DOI metadata through DataCite, Crossref, OpenAlex, ACM,
  USENIX, and publisher pages. This includes the preprint resource type,
  journal venues, pages, and the Csmith DOI `10.1145/1993498.1993532`.
- [x] Added a compiler-correspondence caveat immediately after Theorem
  3. The abstract machine is not claimed to refine or correctly model
  the complete compiler, and there is no end-to-end correctness claim.

## P1/P2: benchmark and repair interpretation

- [x] Described the clone ratios as end-to-end configuration effects,
  including copy work, allocation/metadata costs, reclamation and
  working-set behavior, and process startup/dynamic-link/output costs.
- [x] Stated that the standard deviations are within-host sample
  dispersion, not between-machine variance or general stability.
- [x] Retained the lack of allocator-pressure causation and noted that
  the faster real-free baseline defeats a simplistic no-op-free-is-
  always-faster interpretation.
- [x] Added a conclusion reminder that p4 is a targeted literal-copy
  repair, p5 is a narrow argument-move rule, and repair (b) is the
  broader modeled deep-copy strategy.

## Final consistency follow-up

- [x] Defined the sixth detector outcome as one end-to-end
  `test_borrowck.nz` build-and-run by the self-built compiler, not as two
  separate outcomes. Four targeted files and M01 self-compilation are
  the other five.
- [x] Renamed the r2 reproduction artifacts to `data/reproduction_r2*`
  and `notes/reproduction-r2.md`, while retaining
  `data/reproduction_r3_selfcheck*` for the actual r3 driver.
- [x] Repeated the second run's 50/50 corpus classifications and six
  detector outcomes in Appendix A.5.
- [x] Added `code/check_references.py`: 27 unique cited entries, no
  uncited or duplicate entries, no missing required sources, eight
  unique DOI records, and explicit arXiv-preprint labels.

## Public evidence for r3

- `data/reproduction_r2.json`: complete comparison and limitations.
- `data/reproduction_r2.log`: fresh-clone execution log.
- `data/reproduction_r2_portstress.csv`: fresh 21-trial summary.
- `data/reproduction_r2_compilers.csv`: rebuilt source and binary IDs.
- `data/reproduction_r2/`: fresh CSVs, raw sanitizer and detector reports,
  environment records, all 96 timing rows, and formal audit.
- `data/reproduction_r3_selfcheck/`: the corresponding complete fresh
  inputs for the r3 driver run.
- `notes/reproduction-r2.md`: concise human-readable result.
- `writing/generated/reproduction.typ`: generated published-versus-fresh
  median comparison used in Appendix A.5.

All r3 changes retain the original data and empirical scope. No new
third-party, cross-machine, or full-language correctness claim is made.
