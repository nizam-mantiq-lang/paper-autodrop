= Discussion

#heading(level: 2)[Threats to validity]

*Single-compiler case study.* Generalization from the corpus to other
auto-drop designs is by the formal model (§5), not by the corpus: the
model isolates the four axioms, and any design instantiating them
inherits Theorem 1. The corpus shows the theorems' hypotheses are not
artificial — a working compiler produced them all.

*The frozen-builder era.* Several fixes were made while the compiler
was compiled by a frozen bootstrap binary, forcing source-level
workarounds. The corpus records the fix class of every instance;
frequency claims do not count workarounds as repairs.

*Populations.* Instances #1–#6 mix compiler-internal values with
user-program patterns; the probes reproduce the user-program shapes
of all classes, but the raw instance sites are compiler-internal. The
population rule is fixed before any frequency quantification.

*The leak-mode confound.* All "fixed" appearances at the pin are
confounded by leak-mode; we report both regimes for every probe. The
masking is itself a finding: a build configuration can make an entire
unsoundness family unobservable without changing the compiler's
soundness in any regime where allocation is real.

*Corpus size.* Six instances, five probes. The claim is not
statistical; it is that the family is real, reproducible, live at the
pin in two of six classes, and detectable where the suite is not.

#heading(level: 2)[What the leak-mode posture means]

Leak-mode is a sound engineering response to a broken ownership
model, and the record is honest about it ("revisit when ownership
semantics land"). But it has a cost the compiler community should
name: a systems language whose shipped build mode *leaks by design*
prices every allocation-heavy program in unbounded growth. The
contribution of this paper is to make the trade-off explicit and
measured: soundness via leak (shipped), soundness via suppression
(shipped heuristic, leaks on false positives), soundness via loans
(NLL machinery, exists), soundness via deep copies (runtime cost,
measurable), soundness via refcounts (traffic cost). There is no
configuration at the pin that is both sound and non-leaking.

#heading(level: 2)[Applicability beyond the subject]

The axioms of §5 are not exotic: any design combining (i) value
semantics with shallow struct construction, (ii) a per-type
Copy/Move classification, and (iii) compiler-injected destruction
instantiates them. Rust avoids the family by requiring `Clone` for
by-value reads of non-`Copy` aggregates — the type system forces the
deep copy to be written. Hylo avoids it by making the deep copy
implicit. The subject compiler avoided it operationally by neutering
`free`. The design space between these three answers is where the
family lives, and the corpus is what it looks like from inside.
