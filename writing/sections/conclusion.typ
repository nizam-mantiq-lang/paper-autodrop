= Conclusion <conclusion>

We studied one invariant: *a generated destructor must only release
allocations owned by the value being destroyed*. The subject compiler
establishes ownership per type through a recursive Copy/Move
classification while scheduling destruction per scope. In the observed
failure family, by-value aggregate reads shallow-copy representations,
the checker marks destinations owned, and drops release shared or
unowned storage.

The corpus contains six historical instances in five operation classes,
represented by five user-level probes. At baseline `91a43d2`, two of
the five probes expose residual free-related failures in the real-free
harness, with p4's result dependent on its arena-guard stub. Leak mode
masks those failures but retains allocations and can still produce
LSan reports. The targeted p4/p5 repairs at `07ef273` remove the two
invalid-free outcomes in this harness, while p2 and p3 leak reports
remain. These shipped changes are targeted, not complete implementations
of the general repair columns: p4 is a literal-construction copy repair,
p5 is a narrow alias-return argument-move rule, and repair (b) is the
broader modeled deep-copy strategy.

One hand-crafted mutation is not detected by the four selected general
test files or the two-stage self-compilation path, but is detected by the
real-free p1 probe. This suggests a specific coverage gap without
establishing general test-suite inadequacy. New raw logs, binary
hashes, environment records, and 21-trial benchmark summaries make the
reported outcomes inspectable and distinguish central tendency from
sample variability.

The Lean development proves three scoped results: concrete
counterexamples under A1-A4, violation freedom with unchanged memory
for every statement in the no-free fragment from a clean freed set,
and big-step preservation for every `tcheck2`-accepted statement under
`CtxInv` with deep-copy repair (b). It does not prove full-compiler
safety, general safety for the other repairs, or leak freedom.

Independent third-party replication, broader mutation and workload
studies, a compiler-to-calculus correspondence theorem, and
all-statements proofs for the remaining repair variants are the next
steps needed to test and extend these results.

The design lesson is narrower than a universal recipe: destruction
scheduled by scope requires ownership evidence for the value being
destroyed, not only a type-level drop classification. The four
strategies compared here track a loan, pay for a copy, count owners,
or suppress selected drops. They have different proof boundaries and
resource costs, and none should be presented as a universal solution
beyond that evidence.
