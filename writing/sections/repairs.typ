= Repairs <repairs>

The strategies alter different parts of the model. Their evidence is
not interchangeable: leak mode and repair (b) have all-statements
theorems in the core fragment, while the other strategies have only
the witness results shown below.

#figure(
  table(
    columns: 4,
    align: left,
    [*Strategy*], [*Rule changed*], [*Mechanized evidence*], [*Residual cost or limitation*],
    [leak mode], [A3': free skipped], [Theorem 2: every statement from a clean freed set succeeds with memory unchanged], [drops reclaim nothing; memory growth and allocation failure are outside the safety claim],
    [(d) drop suppression], [A3 skips selected non-fresh reads], [p1 closed; p4 and p5 remain open; control passes], [syntactic coverage is incomplete; suppressed drops can leak],
    [(a) loads produce loans], [A2 records a loan], [p1 and p5 closed; p4 remains open; control passes], [no all-statements proof; analysis complexity and p4 need separate treatment],
    [(b) deep constructors], [A2 allocates a fresh heap buffer], [all three witnesses and control pass; Theorem 3 covers every `tcheck2`-accepted statement under `CtxInv`], [runtime copies; full-language and leak-freedom results are not proved],
    [(c) field refcounts], [construction acquires a reference; drop releases it], [all three witnesses and control pass], [no all-statements proof; count traffic and ABI changes are unevaluated],
  ),
  caption: [Repair evidence and limitations. A closed witness is not a general safety theorem. Leak freedom is not proved for any repair variant.],
) <repair-table>

#heading(level: 2)[(d) The shipped drop-suppression heuristic]

`BorrowChecker.is_aliasing_init` suppresses the auto-drop when a
VarDecl initializer is an `IndexExpr` or a `deref` UnaryExpr, the two
syntactic shapes for which it was written @mantiq-borrowck. With the heuristic disabled
in M01, p1 produces a real-free AddressSanitizer double free. With it
enabled, that particular drop is suppressed. The heuristic does not
cover the call-shaped p5 initializer or p4's variable move of static
storage.

The heuristic is syntactic and does not establish whether a source is
dead. Suppressing a drop can therefore leak when no surviving owner
reclaims the storage. The p2 and p3 LeakSanitizer reports measure
residual leaks in the probes, but do not quantify all false positives
in other programs.

#heading(level: 2)[(a) Loads produce loans]

The subject's NLL machinery already has CFG-point liveness, loans, and
field-projection borrows. A proposed repair could make a by-value
aggregate read create a *loan* on its source rather than a fresh owner.
The source's drop would need to be constrained while that loan is
live. Polonius's origin-as-loan-set formulation and the recent arXiv
preprint's Core MIR soundness proof are relevant prior art, but they
do not prove this
extension of the subject language correct @polonius-book @wu-polonius.

In the core model, this rule closes p1 and p5 and leaves p4 open,
because p4 is a variable move of static storage rather than an
aggregate or alias read. The implementation cost includes analysis
complexity and a semantic change for repeated `list[i]` reads. No
all-statements safety or leak-freedom theorem is claimed for this
variant.

#heading(level: 2)[(b) Deep-by-construction copy constructors]

The mutable-value-semantics position avoids mutable sharing between
independent values; implementation work also describes copy-on-write
as a way to reduce copying costs @val-object-model @racordon-mvs. Our
modeled repair is simpler and potentially more expensive: each
non-variable construction allocates a fresh buffer. The sharing in
A2 therefore does not arise for those constructions.

This rule closes all three formal witnesses. Theorem 3 additionally
proves preservation for every `tcheck2`-accepted statement in the
restricted fragment, subject to `CtxInv`. That theorem does not show
that the complete compiler implements the rule correctly. The
portstress source-level clone is a cost proxy for this strategy, not a
measurement of an automatically inserted compiler-wide repair.

#heading(level: 2)[(c) Field-level reference counting]

A reference-counted design associates counts with pointer-bearing
storage: construction acquires a reference, drop releases one, and the
last release frees. The model gives static storage a permanent
interning-table reference so its count cannot reach zero. C++'s
resource acquisition is initialization (RAII) and shared-ownership
idioms are relevant design background. The C++ specification
distinguishes `shared_ptr`, whose last owner releases the managed
resource, from exclusively owning, noncopyable `unique_ptr`
@cpp-shared-ptr @cpp-unique-ptr. C++ does not generally enforce safe
ownership statically @stroustrup-cpp @jung-rustbelt.

All three witnesses and the control pass in this model, and separate
lemmas check that an aggregate read retains the shared address and
acquires one reference. No general preservation theorem is proved.
The real design would also require count traffic on field copies and
runtime ABI changes, neither of which is measured at the pinned
compiler.

#heading(level: 2)[The mechanized witness matrix] <repair-matrix>

Each repair is a variant of the semantics and every cell below is a
decided computation. "Open" means that the specified witness still
reaches its violation; it does not mean every program is unsafe.

#figure(
  table(
    columns: 5,
    align: left,
    [*Strategy*], [*p1, by-value read*], [*p4, interned move*], [*p5, alias return*], [*A1 control*],
    [(d) suppression], [closed], [*open*, variable move is not suppressed], [*open*, call-shaped init is not suppressed], [no regression],
    [(a) loans], [closed], [*open*, variable moves are unchanged], [closed], [no regression],
    [(b) deep constructors], [closed], [closed], [closed], [no regression],
    [(c) refcounts], [closed], [closed], [closed], [no regression],
  ),
  caption: [Mechanized witness matrix. Repair (b) additionally has Theorem 3 for its restricted fragment. Repairs (a), (c), and (d) do not.],
) <mechanized-matrix>

The matrix explains why one heuristic did not cover the corpus history:
p4 and p5 required different construction or ownership rules. Repair
(b) is the only candidate with a general proof in the modeled fragment.
Repair (c)'s current evidence is only the matrix. Repair (a)'s modeled
loan lifetime is scope-disciplined and does not establish a full NLL
correctness argument. The shipped p4 fix is one clone at literal
construction, and the shipped p5 fix is a narrow alias-return argument
move; neither implements an entire column of this table.
