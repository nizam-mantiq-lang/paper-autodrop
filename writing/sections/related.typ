= Related Work <related-work>

*Rust ownership and formal safety.* Rust's non-`Copy` assignments move
values, whereas `Copy` types duplicate their representation and leave
the source usable @rust-copy. RustBelt establishes semantic soundness
for λRust, a realistic Rust subset, with verification conditions for
selected libraries that internally use unsafe code @jung-rustbelt.
Oxide gives a source-level Rust-like calculus and a syntactic safety
proof @weiss-oxide. Our counterexamples concern a different calculus
in which shallow reads create independently dropped owners. They show
that affinity is insufficient *in our model*; they are not the negation
of either Rust safety theorem and do not establish a completeness
boundary for Rust's mechanisms.

The Aliasing XOR Mutability (AXM) discipline permits aliasing or
mutability under the rules of the modeled borrowing semantics. A 2026
arXiv preprint by Wu, Wang, and Chen reports a CompCert-mechanized
formalization of Polonius for Core MIR and a proof that accepted
programs do not access invalid references in that model @wu-polonius.
I cite it as recent preprint evidence, not as peer-reviewed consensus.
Its scope is temporal safety for a specified core, not a blanket proof
of all Rust programs, freedom from leaks, or correctness of the subject
compiler's NLL implementation.

Rust also has destructor-specific static checks. The Rustonomicon
explains the strict-outlives condition used for sound generic `Drop`
implementations and its interaction with generic type parameters
@rust-drop-check; the Reference specifies drop scopes and destruction
order @rust-destructors. Those rules address different obligations
from our missing per-value provenance bit. Neither drop checking nor
RAII alone would justify two independent owners of one shallow-copied
buffer in A1-A4.

*NLL and Polonius.* Rust's NLL design uses control-flow and liveness to
move beyond lexical regions @nll-rfc. Polonius reformulates origins as
sets of loans; it is not simply a synonym for NLL or an OOPSLA 2020
result @polonius-book. Our proposed repair (a) borrows this conceptual
vocabulary, but the subject's consumption flags and the model's
scope-swept `loan` marker do not implement Polonius's analysis. The
recent preprint's Core MIR proof therefore provides context, not
evidence for the subject extension.

*C++ resource management.* C++'s RAII tradition ties resource release
to object lifetime @stroustrup-cpp. More directly for our comparison,
the C++ working draft specifies `shared_ptr` as shared ownership in
which the last owner releases the managed resource, while `unique_ptr`
represents exclusive ownership and is not copyable
@cpp-shared-ptr @cpp-unique-ptr. RustBelt contrasts such ownership
idioms with a type system that can enforce stronger guarantees
@jung-rustbelt. This motivates our distinction between destructor
*presence* and destructor *ownership*: running deterministic drop glue
does not establish whether its target is shared or uniquely owned. Our
repair (c) is only a small model of shared-owner reference counting,
not an evaluation of a C++ smart-pointer implementation.

*Hylo and mutable value semantics.* The Val object model emphasizes
independent values and restricted access through parameters
@val-object-model. Implementation work on mutable value semantics
describes stack allocation and copy-on-write for dynamically sized
containers @racordon-mvs. Current Hylo documentation emphasizes value
independence and avoiding hidden implicit copies @hylo-language. Hylo
therefore should not be cited as evidence that every aggregate read
implicitly deep-copies. It motivates both explicit duplication and
projection or borrowing designs. Our repair (b)'s unconditional fresh
allocation is a deliberately simple compared design, not a claim about
Hylo's actual copy semantics.

*Swift ownership.* SE-0390 introduced noncopyable structs and enums in
Swift 5.9, with unique ownership and lifetime-end `deinit` support
@swift-se0390. SE-0437 later generalized standard-library primitives,
including conditional `Copyable` behavior for `Optional` and `Result`,
in Swift 6.0 @swift-se0437. These are structs and enums, not a general
feature called "move-only classes." Noncopyability is relevant to
ownership classification, but it does not directly answer whether an
interned allocation is owned by a local destructor, so we do not map
it onto p4.

*Memory-safety bug studies.* Xu et al. analyzed 186 Rust memory-safety
reports collected through 2020-12-31. All but one compiler bug in that
data set required unsafe code, and the authors separately excluded
memory leaks from their memory-safety bug population @xu-rust-cves.
Their automatic-memory-reclaim category motivates our attention to
destruction, but their Rust/CVE population is not comparable to our
six incidents from one Nizam compiler. In particular, their results
do not support a claim that all Rust safety problems require unsafe
code in every context, or that leaks and dangling pointers are the
same property.

*Mutation, compiler testing, and sanitizers.* Mutation testing evaluates
detectors by introducing faults and checking which mutants they kill
@jia-harman-mutation. Csmith's randomized differential testing shows a
complementary way to find crashes and wrong-code defects in compilers
@yang-csmith. Our hand-authored mechanism probe is targeted evidence,
not a substitute for a generated compiler-testing campaign or a broad
adequacy estimate. ASan supplies address-error diagnostics and LSan
supplies leak reports
@serebryany-asan @clang-lsan. Sanitizer findings remain specific to the
executed harness and allocator configuration; they are not proofs of
universal safety or universal defect absence.

Our contribution within this landscape is a mechanism-level case
study, a small mechanized calculus with explicitly scoped theorems,
and a comparison of repair evidence and costs. We do not claim the
first study of ownership failures, a complete ownership taxonomy, or
a general safety proof for the full compiler.
