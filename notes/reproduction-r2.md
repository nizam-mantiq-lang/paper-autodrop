# Clean-clone reproduction record for r2

Overall status: **passed**.

Source: `https://github.com/nizam-mantiq-lang/paper-autodrop` at `f0997281649d8bc9c080a65db176612f27d1f156`.

This was a fresh public clone with fresh compiler worktrees on the same host,
run by the author. It is not independent third-party or different-hardware replication.

| Check | Result | Evidence |
|---|---|---|
| Bootstrap and canary | True | Fresh clean, M01, and fixed compilers |
| Corpus classifications | True | 50/50 failure kinds match |
| M01 detector outcomes | True | 6 checks match |
| Statistical regeneration | True | 96 raw rows; Table 5 regenerated |
| Lean verification | True | source match, zero placeholders, standard axioms only |
| Artifact validator | True | fresh clone's complete driver |

## Compiler identity

The source revisions match. The rebuilt fixed compiler is not byte-identical:
published `d0121df41cfb968e6c7275a7481a4333f61e5f0fbcc7b05d584bb146da626a20`; reproduced `68a443c5c8ec2086a641a682600a32bfb4f1e34b4b92e2c39d6020efbe115975`.
Bit-for-bit compiler determinism is therefore not claimed. Full identities are in
`data/reproduction_r2_compilers.csv`.

## Portstress comparison

Exact wall-clock equality is not an expected reproduction criterion.

| Config | Published median, ms | Reproduced median, ms | Reproduced mean +/- SD, ms |
|---|---:|---:|---:|
| leak | 7.22 | 7.33 | 7.62 +/- 0.87 |
| rf | 5.36 | 5.59 | 6.10 +/- 0.90 |
| leak_deep | 62.54 | 62.06 | 63.68 +/- 3.05 |
| rf_deep | 29.90 | 29.78 | 31.76 +/- 4.47 |

Leak-total differences, which do not change failure kinds: 0.
The comparison uses failure classifications for sanitizer reproduction and
recomputed internal consistency for timings, not byte-identical wall-clock results.

Full evidence: `data/reproduction_r2.json`, `data/reproduction_r2.log`,
`data/reproduction_r2_portstress.csv`, and `data/reproduction_r2_compilers.csv`.

Revision boundary: this record targets the r2 experimental artifact at
`f099728`. The actual r3 driver was separately verified at
`b63e88ca0f4154bf7000e5fff4f4e7698d8fb91c`; see
`data/reproduction_r3_selfcheck.json` and its complete exported inputs.
Fresh CSVs, raw sanitizer and detector reports, environment records, all 96
timing rows, and the formal audit are exported under `data/reproduction_r2/`.
