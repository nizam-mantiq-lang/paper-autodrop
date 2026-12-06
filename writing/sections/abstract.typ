= Abstract

// TODO (draft claims only — every number must trace to notes/corpus.md
// and, ultimately, a script in code/ + output in data/):

Compilers that combine affine ownership with automatic scope-exit
destruction must keep a binding's ownership *state* aligned with the
ownership of the heap objects reachable through its *representation*.
We study a self-hosted systems compiler in which a by-value read of an
aggregate duplicates the representation — struct constructors
shallow-copy pointer-bearing fields — while the ownership checker
still marks the destination Owned and injects a drop at scope exit.
The drop then frees storage still reachable from the source: double
frees, use-after-free, and garbage reads. The compiler's engineering
record contains six documented instances of this single design hole
across four distinct alias-producing operations, all fixed reactively
with heuristics, deep-copy workarounds, or codegen repairs. We extract
this history into a reproducible failure corpus, formalize the
ownership mismatch in a small calculus, and prove the core system
unsound without ownership-aware loads. We then compare three repair
strategies — loads-produce-loans (NLL integration), deep-by-construction
copy constructors, and conservative drop suppression — on runtime
cost, code size, and source expressiveness.

*Status:* skeleton. Draft claims live in `notes/corpus.md`; re-verify
counts before submission.
