= Conclusion

We studied one invariant — *a generated destructor must only release
allocations owned by the value being destroyed* — in a self-hosted
compiler that establishes ownership per-type (a recursive
Copy/Move classification) while scheduling destruction per-scope
(compiler-injected auto-drops). The gap between the two is where the
bug family lives: by-value reads of aggregates shallow-copy
representations, the checker marks destinations owned, and the drops
release shared storage.

The contribution is the corpus (six documented instances, four
alias-producing operation classes, extracted into replayable probes),
the reproduction result (two of six families live at the pin, masked
by a build mode whose `free` is a no-op), the mutation result (the
project's own suite does not detect the suppression-heuristic
mutation under self-compilation; the corpus detects it with textbook
double-free reports), and the formal statement (Theorem 1:
A1–A4 — moves, shallow reads, scope-exit drops — is unsound;
Theorem 2: the shipped leak-mode is its degenerate repair).

The repeatable moral: *destruction scheduled by scope requires
ownership established per-value, not per-type.* The four repair
strategies are exactly the four ways to establish it — track the
loan, pay the copy, count the owners, or suppress the drop and leak.
