#heading(level: 1, numbering: none)[Abstract]

Compilers that combine affine ownership with automatic scope-exit
destruction must keep a binding's ownership *state* aligned with the
ownership of the heap objects reachable through its *representation*.
We study a self-hosted systems compiler whose design enforces the
first, using a recursive Copy/Move classification and syntactic move
tracking, but not the second. A by-value read of an aggregate can
duplicate a pointer-bearing representation while the checker marks the
destination owned and injects a drop at scope exit. That drop can
release storage still reachable from the source.

We extract six documented historical instances in five operation
classes and construct five user-level probes, one per class. One probe
represents two historical alias-return instances, so no operation class
is omitted. Replaying these probes against the pinned compiler shows
that two probes expose invalid frees in our real-free harness; p4's
outcome depends on its arena-guard stub. The shipped allocator masks
those failures because its free operation is a no-op. This leak regime prevents the modeled dangling
pointer violations only by permitting unreclaimed memory; it is not a
general memory-safety result.

For one targeted mutation of the aliasing-init suppression heuristic,
four selected borrow-checker test files and a two-stage self-compilation
path do not detect the change, while a real-free sanitizer probe does.
This single-mutant result suggests a coverage gap, not a general
assessment of the test suite. We formalize the mismatch in a small Lean
calculus. Concrete witnesses establish the modeled violations, a
general theorem establishes violation freedom for every statement from
a clean initial freed set in the modeled leak regime, and a preservation theorem covers all
`tcheck2`-accepted statements under its context invariant in the
restricted deep-copy fragment.
Other repairs are compared at witness level. We report corpus data,
raw sanitizer logs, benchmark trials with variability, and explicit
limits on each empirical and formal claim.
