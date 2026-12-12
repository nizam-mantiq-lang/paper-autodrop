= Discussion <discussion>

#heading(level: 2)[Threats to validity and limitations] <threats>

*Selection and construct validity.* The six historical incidents are a
retrospective, author-selected record from one compiler, not a sampled
population. Five author-written user-level probes represent five
operation classes, with p5 covering two alias-return incidents. They
are not exact replays of the original compiler-internal sites, and the
five-class granularity is a taxonomy choice. We therefore avoid
frequency estimates and keep historical status, clean-probe outcomes,
and M01 differential outcomes separate. All historical incidents are
classified as compiler-development artifacts; no ambiguous user-program
population claim remains.

*Revision and fix coverage.* Baseline replay uses `91a43d2`, while the
combined p4/p5 repairs and benchmark use `07ef273`. The results need
not describe newer compilers. Five historical incidents had fixes at
the baseline and instance 5 was pending; residual p4/p5 probe failures do not
prove those same original sites were still broken. The two follow-up
fixes were tested together, without a full ablation of interactions.
Source workarounds from the frozen-builder era also complicate causal
attribution to a single compiler change.

*One mutation and selected detectors.* M01 changes two return sites in
one heuristic at one revision. Four named test files and a two-stage
self-compilation path provide the six general-detector outcomes in the
preserved run. The final self-built `test_borrowck.nz` build-and-run is
one end-to-end outcome, not two separate outcomes.
One killed mutant is an existence case, not a mutation score or a
conclusion about every project test. Additional operators, compiler
revisions, independently generated mutants, and a complete suite run
under M01 are needed for generalization. Clean p4/p5 failures are
excluded from differential detection counts.

*Harness and instrumentation dependence.* ASan instruments generated
probe binaries, not the compiler itself. p4's invalid-free outcome
relies on the probe arena-guard stub; a production interning table
could classify that address differently. Allocator assertions and leak
layouts can vary across runs, as shown by the non-reproduced historical
p3 abort and configuration-specific LSan totals. Sanitizer exit codes
and reports are preserved so readers can distinguish clean exits,
invalid frees, and leaks. No sanitizer run establishes the absence of
other unsafe-code defects.

*Benchmark external validity.* Portstress is one short synthetic
p1-heavy workload on one two-core host. Process startup and final output
are included, and CPU frequency and background activity are not
controlled. Three warm-ups, 21 measured trials, and rotating order
reduce but do not eliminate those effects. The reported standard
deviations describe this sample, not other systems. The explicit
`String.make` configuration is a repair-(b) proxy rather than an
automatic compiler repair, and one linked binary per configuration is
not a code-size distribution. Repairs (a) and (c) remain unmeasured.

*Causal attribution.* No memory profile establishes that clone-induced
allocator pressure caused a timing ratio. Identical or similar leaks
across clean, M01, and fixed runs do not isolate
`is_aliasing_init` as their cause. The p4/p5 fixes, the original p1
source-level deep copy, and the suppression heuristic can overlap.
The data support the displayed outcomes, not a unique causal account
for every outcome.

*Formal fidelity.* The calculus has three types, four expression forms,
one address per binding, and no general calls, recursive aggregate
representation, conditionals, loops as syntax, globals, unsafe
foreign-function interface (FFI), interior mutability, concurrency, or
allocation failure. `tcheck2` is a
restricted consumption checker, not the full subject NLL analysis.
Theorem 1 is witness-level. Theorem 2 is general for the modeled
statements but covers only three violation constructors from a clean
freed set. Theorem 3 is general for `tcheck2`-accepted statements under
`CtxInv` and repair (b), not for full Nizam. Repairs (a), (c), and (d)
remain witness-level. No compiler-to-calculus correspondence theorem
is provided.

*Resource safety and repair exhaustiveness.* Leak sizes, exhaustion,
and leak freedom are outside the formal safety results. Leak mode
prevents the modeled free-related violations by leaving memory
unchanged, not by reclaiming resources safely. The four compared
repairs are a selected design set, not an exhaustive list of ownership
or destruction strategies.

#heading(level: 2)[Interpreting leak mode]

Leak mode is a pragmatic mitigation for the observed free-related
failures, not a proof of compiler safety. Drop glue still executes, but
`mantiq_free` does not reclaim storage. In the formal fragment this
prevents the three modeled violation constructors from arising under
Theorem 2's initial-state condition. In the probes it masks the
corresponding invalid-free symptoms while LSan can still report
unreclaimed objects. The trade-off is loss of reclamation and
potentially unbounded memory growth during execution. Bounds errors,
races, unsafe interoperability, and resource exhaustion remain outside
the theorem.

None of the tested `91a43d2` configurations is both free of observed
violations in our harness and free of reported leaks. This empirical
statement is limited to the tested configurations and reports; it is
not a proof that every possible configuration is unsafe or leaking.

#heading(level: 2)[Applicability beyond the subject]

A design inherits Theorem 1's counterexample only when it accepts the
corresponding A1-A4 rules and witness shapes. Value semantics,
Copy/Move classification, and injected destruction alone are not enough
to infer unsoundness: the critical additional rule is that a shallow
read can create a new independently dropped owner without recording
provenance.

Rust prevents the analogous shallow duplication through move, place,
and borrowing rules. Moving an owned value can transfer ownership;
retaining the source while independently duplicating a non-`Copy`
value generally requires an explicit operation such as `.clone()`
@rust-copy. There is no universal `Clone` requirement for every
aggregate read. Hylo instead emphasizes value independence, explicit
copying, and projections rather than our unconditional implicit clone
@hylo-language. These comparisons identify design alternatives, not a
claim that one mechanism is necessary or sufficient in every language.
