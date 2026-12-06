# Working outline — Who Owns This Buffer?

Pinned mantiq commit: `91a43d2` (v0.2.0 release + docs; update when the
described surface changes). Seed plan: `mantiq/research/paper-idea.md`
(scope corrections there are binding). Idea digest:
`mantiq/research/paper-ideas.md` Idea 1 (F1 + F2 + F6).

## Thesis (draft)

Scope-exit destruction is sound only when the compiler can establish
that each value scheduled for destruction owns the storage its
destructor will release. Nizam's type-level Copy/Move classification
plus syntactic move tracking does not establish that fact for shallow
aggregate reads and copies: a by-value read of an aggregate duplicates
the *representation* (struct ctor shallow-copies pointer-bearing
fields), the borrow checker still marks the destination `Owned`, and
auto-drop later frees storage still reachable from the source.

## Story arc

1. **Intro** — the invariant: a generated destructor must only release
   allocations owned by the value being destroyed. One design hole →
   six documented real failures in one self-hosted compiler.
2. **Background** — Nizam's ownership model: affine moves (0026),
   recursive Copy classification, compiler-injected auto_drops with
   null-checking drop sites; what the borrow checker does and does not
   track (0048 NLL exists — do not describe the compiler as
   borrow-free).
3. **Case study subject** — the self-hosted compiler: why a compiler's
   own engineering record is good evidence (multi-binary suites, gdb/
   ASan-grade diagnosis), and where it is not (frozen-builder era
   masks/forces workarounds).
4. **Bug taxonomy** — the corpus (`notes/corpus.md`): six instances,
   the alias-producing operation in each (byval List/Dict reads,
   struct-ctor copies, capture-list copies, interned literals),
   symptom (double-free / UAF / garbage reads), and the fix class
   (heuristic / deep-copy workaround / codegen repair).
5. **Formal model** — small calculus: Copy/Move classification
   (recursive), by-value reads, struct construction, scope-exit drops.
   State + prove the unsoundness of scope-based auto-drop without
   ownership-aware loads (the corpus instances are the
   counterexamples). Mechanize (Coq/Lean, ~2–3k LOC target).
6. **Repairs** — candidates: (a) loads produce loans (0048 NLL
   integration), (b) copy-constructors deep by construction (Hylo/Val
   mutable value semantics), (c) field-level refcounts / copy-on-assign
   fat slots (the dict note), (d) the shipped `is_aliasing_init`
   heuristic. Cost each: runtime, code size, expressiveness (how much
   `String.make` boilerplate disappears).
7. **Evaluation** — corpus replay under ASan before/after each repair;
   mutation-style study (revert each fix → does the suite catch it?);
   suites: `probes/*.nz`, `src/tests/test_borrowck.nz`,
   `test_nll_borrowck.nz`, `test_cfg_loops_nll.nz`, portstress.
8. **Related work** — RustBelt (semantic soundness), Polonius
   (OOPSLA'20), Hylo/Val (deep-copy copy ctors — closest prior design;
   the *failure mode* of getting it wrong in an auto-drop compiler is
   unpublished), Swift move-only classes.
9. **Discussion** — threats to validity: frozen-builder era, heuristic
   vs proof boundary, populations (compiler-internal vs user-program),
   the excluded environmental stale-cache double-free.

## Open questions

- RQ1 frequency claims need a program corpus — is the compiler's own
  source + std + probes enough, or do we need a small third-party
  corpus?
- Does `is_aliasing_init`-style suppression subsume (a)/(b) at lower
  cost, or does it leak (drops silently skipped = memory leaks —
  quantify the leak side)?
- Formal model: how much of the recursive Copy classification can the
  ~2–3k LOC model absorb before it stops being "small"?
- Venue: OOPSLA vs ISSTA framing changes §7's weight.

## Status

- [x] Project scaffold, corpus extracted (`notes/corpus.md`)
- [ ] Formal calculus draft + unsoundness statement
- [ ] Corpus probe files under ASan (before/after harness)
- [ ] Mutation study harness
