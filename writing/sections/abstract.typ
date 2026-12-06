= Abstract

Compilers that combine affine ownership with automatic scope-exit
destruction must keep a binding's ownership *state* aligned with the
ownership of the heap objects reachable through its *representation*.
We study a self-hosted systems compiler whose design enforces the
first — a recursive Copy/Move classification with syntactic move
tracking — but not the second: a by-value read of an aggregate
duplicates the representation (struct constructors shallow-copy
pointer-bearing fields) while the ownership checker still marks the
destination owned and injects a drop at scope exit. The drop then
releases storage still reachable from the source.

We extract this history into a reproducible failure corpus: six
documented instances across four alias-producing operation classes,
all fixed reactively. Replaying the corpus under address sanitization
against the pinned compiler, we find that two of the six families are
still live — masked by the shipped build mode, in which the
destructor of every heap object is a no-op. Leak-mode, we show, is
itself this bug family's first-line repair: it converts every
double-free into a leak. We then measure a targeted mutation of the
compiler's aliasing-init suppression heuristic and find that the
project's own 53-test suite fails to detect it both on inputs and
under self-compilation, while a five-probe corpus detects it with
textbook double-free reports.

We formalize the mismatch in a small calculus of moves, shallow
reads, and scope-exit drops, state the unsoundness of scope-based
destruction without ownership-aware loads, and position four repair
strategies — loads-produce-loans, deep-by-construction copy
constructors, field-level refcounting, and drop suppression — on a
soundness/cost spectrum whose degenerate endpoint is the shipped
leak-mode.
