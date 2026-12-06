# The failure corpus — aliasing × auto-drop instances

Extracted from `mantiq/docs/runtime-elimination-notes.md` (pinned commit
`91a43d2`). Each entry: the alias-producing operation, the mechanism,
the symptom, the fix class. The taxonomy axis (§4 of the outline) is
the *alias-producing operation*, not the symptom.

| # | Operation that produced the alias | Where | Symptom | Fix class |
|---|---|---|---|---|
| 1 | Byval struct return of a helper stripping generics — returned the INPUT alias | `src/typecheck.nz` `strip_generic_base` | drop glue freed the input's buffers | codegen repair (return identity / fresh copy) |
| 2 | `drop_type_base(type_name)` returned the INPUT alias | `src/codegen.nz:2731` | `memcpy` from freed memory (drop after double-free of type-name strings) | codegen repair |
| 3 | Byval List read at init: `let lt_name as String = (deref sema).link_targets[lti]` — copy aliases the buffer the List still owns | `src/main.nz` Phase-7 link loop | next iteration `strcmp` reads freed memory; `double free detected in tcache 2` on EVERY suite test (the systematic 0/50 failure) | TWO fixes: source-level deep copy (`String.make(... to cstr)`) because the frozen builder's baked-in borrowck couldn't change; plus the `is_aliasing_init` heuristic in `src/borrowck.nz` (skip auto-drop for IndexExpr/deref UnaryExpr inits) for self-hosted output |
| 4 | Auto-drop of an interned string literal (interned = shared, not owned by the local) | compiler-internal `String` handling | drop frees an interned string still referenced elsewhere | fix in drop classification |
| 5 | Struct-ctor shallow copy on record reassignment: `(deref self).active_borrows = updated_list` where `updated_list` records were built from byval list reads | `src/borrowck.nz` `BorrowChecker_update_borrows_liveness` (src/borrowck.nz:343) | reassignment drops the old list → BorrowRecord drop glue frees the String buffers → new list's records dangle → next borrow-creation hashes a freed buffer → SEGV | pending (long-term: deep-copy Strings in the loop, or disable reassignment drop for active_borrows) |
| 6 | Capture-list copy in closure lowering: `let existing as List[String] = (deref d).captured_vars` (shares the element buffer) + per-element String copies (share char buffers) | `src/symbols.nz` `add_captured_var` | locals killed per call → element array freed mid-call → later allocations reclaim → captured names read as garbage; codegen maps wrong allocas → `%factor` undefined. Single-capture worked by accident (dup loop never ran) | codegen repair in `add_captured_var` |

## Excluded from the corpus (scope discipline)

- **Stale-cache double-free** (suite crash trigger): an environmental
  cache-versioning issue (`.mantiq_cache` entries from an older
  compiler version), NOT an ownership/aliasing defect. Explicitly
  excluded from all counts and claims.
- The frozen-builder-era *masking* bugs (unknown struct fields → index
  0) are evidence about toolchain fragility, not about the aliasing
  hole itself — they appear in the case-study section, not the corpus.

## Populations (kept distinct in the analysis)

- **Compiler-internal**: #1, #2, #4, #6 (the compiler's own `String`/
  `List` values, diagnosed via instrumented compiler + gdb).
- **User-program**: #3 (suite binaries), #5 (compile-time segfault of
  the checker itself — a user of the borrow checker, but still
  compiler-internal data structures; classify carefully).
  NOTE: #5 sits on the boundary — the checker is compiler code; its
  *inputs* are user programs. Decide the population rule before any
  frequency claim.

## Incidental findings from probe authoring (2026-12-06, commit 91a43d2)

- `(ref l).append("beta" to cstr)` — a `to cstr` conversion in a
  List-append element position emits the raw cstr pointer where the
  element struct `{ptr,i64,i64}` is expected → IR verifier error
  (`'%t.N' defined with type 'ptr' but expected '{ ptr, i64, i64 }'`).
  Same construct through `String.make(...)` is fine. Candidate corpus
  entry (implicit-coercion-in-generic-element-position class) — NOT
  part of the aliasing family; do not count it in the six.
- Base-mode replay (fixes active): ALL five probes exit 0 — the
  shipped fixes hold; expected leaks are visible only under ASan
  (mode=asan, pending).

## What the corpus supports

- Six instances across four distinct alias-producing operations
  (byval aggregate reads at init, struct-ctor copies on assignment,
  capture-list lowering copies, interned-literal drops) — the hole is
  systematic, not one-off.
- Every instance is in the COMPILER ITSELF — the authors of the
  system, working daily with the ownership model, repeatedly hit it.
  This is the paper's strongest empirical point: the type-level
  Copy/Move + syntactic move tracking abstraction does not survive
  contact with real aggregate manipulation even for its designers.
- Fix classes are all reactive (heuristic / deep-copy workaround /
  codegen repair) — no repair was principled at the time; the formal
  model §5 is what makes the repair comparison principled.
