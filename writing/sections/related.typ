= Related Work

*RustBelt (POPL'18)* proves semantic soundness for Rust's affine type
system with borrows. We prove the opposite for a different point in
the design space: a system with affine ownership and scope-based
destruction but *borrow-free by-value reads* is unsound, and we give
the witnesses. The two results together bound where the soundness
comes from: it is not affinity alone, it is affinity plus the
borrowing discipline.

*Polonius (OOPSLA'20)* computes NLL as Datalog over CFG points; the
subject compiler's NLL generation (loans killed at program points,
inter-procedural origin substitution) descends from this line. Repair
(a) of §6 is precisely "route aggregate reads through this
machinery" — the machinery exists and is tested; the gap is that
by-value reads of aggregates never create loans.

*Hylo/Val mutable value semantics* is the closest prior design: by
making by-value reads deep-copy by construction (copyable types,
`sublet` moves, no references at all), the alias never forms. The
design has been described and argued for, but we know of no published
account of what happens when a compiler *tries to have both* — shallow
by-value reads and auto-drop — and of the concrete failure family and
repair costs when it does. The subject compiler's leak-mode is, in
Hylo terms, an admission that shallow reads require deep semantics.

*Swift move-only classes* adopt exclusion-based ownership for
performance while keeping reference semantics elsewhere; the corpus's
instance #4 (interned/static storage dropped like owned storage) is
the ownership-classification problem Swift's `~Copyable` machinery
addresses with exclusions at the type level.

*Bug-family studies* (memory-safety failure taxonomies in C/C++
populations, mutation-testing detection studies) supply the empirical
frame: our corpus is small but every instance has a root-cause
diagnosis to mechanism level, which population-scale studies rarely
achieve. The mutation methodology (revert a fix, measure detector
recall) follows standard mutation-testing practice; the novelty is the
detector set — the project's own suite versus a corpus replayed under
sanitization — and the masking regime that must be accounted for
before any "fixed" claim.
