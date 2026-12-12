# Failure corpus and probe mapping

Historical source: `mantiq/docs/runtime-elimination-notes.md` at
`91a43d21e944e32dce491619804a80db3e42fcea`. The manuscript links the
public pinned file. New replay evidence lives in `data/corpus_*.csv` and
`data/raw/corpus/`.

## Six historical instances in five classes

| # | Class | Historical operation and site | Historical status at baseline | Probe |
|---|---|---|---|---|
| 1 | C5 | `strip_generic_base` returned its input alias in `src/typecheck.nz` | fresh-copy codegen repair | p5 |
| 2 | C5 | `drop_type_base` returned its input alias at `src/codegen.nz:2731` | fresh-copy codegen repair | p5 |
| 3 | C1 | by-value List read at initialization in the `src/main.nz` link loop | source deep copy plus `is_aliasing_init` suppression | p1 |
| 4 | C4 | auto-drop of an interned string literal | owned-copy/drop-classification repair | p4 |
| 5 | C2 | shallow BorrowRecord copies followed by `active_borrows` reassignment at `src/borrowck.nz:343` | diagnosed; long-term repair pending | p2 |
| 6 | C3 | capture-list and element copies in `src/symbols.nz::add_captured_var` | copy-free codegen repair | p3 |

Thus there are five probes, not six. p5 represents #1 and #2 together.
The probes are newly authored user-level mechanism reproducers, not
literal replays of the original compiler-internal sites.

## Population rule

All six historical entries are compiler-development artifacts. Some
manifested in compiler processes and others in generated test binaries,
but none is treated as a sampled third-party user-program incident.
The five new probes are a separate user-level synthetic population.
No cross-population frequency estimate is made.

The earlier stale-cache double-free is excluded because it came from
mixed-version cache objects, not this ownership mechanism. Frozen
builder field-index masking is also outside the six-instance count.

## Fresh replay on 2026-12-12

Compiler identities:

- Clean: `91a43d2`, committed release-seed SHA-256
  `5aaa80628b2ede2dbbc666b977c938c8c36f3e6b8272fae3703a3a8328f2fe35`.
- M01: `91a43d2` plus the two-site heuristic mutation, compiler SHA-256
  `48e16ec424acd0cc69a7c771ad572fe7f30b18df25b6bebb6fb14ee2a8a694f6`.
- Fixed: `07ef273`, two-generation build SHA-256
  `d0121df41cfb968e6c7275a7481a4333f61e5f0fbcc7b05d584bb146da626a20`.

Main clean real-free results:

- p1 is clean in plain and ASan/LSan runs. Under M01 it exits 134 in
  plain mode and reports an ASan double free, with both frees in
  `main`.
- p2 and p3 have LSan reports but no clean real-free invalid-free
  failure. Leak totals are parsed per configuration and are not used
  as proof of a unique causal drop path.
- p4 exits 134 with `free(): invalid pointer` in plain mode and has an
  ASan deallocation SEGV. The probe arena-guard stub is a necessary
  qualification for this outcome.
- p5 exits 134 with a double free in plain mode and has an ASan double
  free. It is a residual clean-compiler failure, not an M01-specific
  detection.
- At `07ef273`, all plain probes and p1/p4/p5 ASan runs are clean;
  p2/p3 LSan reports remain.

All plain leak-mode runs exit 0. With LSan explicitly enabled, p1, p2,
and p5 produce leak reports in clean and M01 leak-mode runs. This
supersedes the earlier summary that reported sanitizer zeros without
preserved LSan logs.

`code/generate_results.py` produces the exact per-cell table from the
CSVs and raw reports. Consult that table rather than copying leak sizes
from older notes.

## Incidental probe-authoring issue

A `to cstr` conversion in a List-append element position emitted a raw
pointer where the String struct was expected. This is an implicit
coercion issue outside the aliasing-drop family and is not counted in
the six historical instances or five probes.
