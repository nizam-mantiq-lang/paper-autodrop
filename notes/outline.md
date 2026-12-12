# Current paper outline and scope

Baseline replay: `91a43d2`. Final p4/p5 repairs and portstress:
`07ef273`. The intermediate `bcc4b6b` is cited for the literal-copy
change but is not presented as the final narrow repair result.

## Thesis

Scope-exit destruction is sound only when the compiler establishes
that each value scheduled for destruction owns the storage its
destructor releases. Nizam's type-level Copy/Move classification and
syntactic move tracking do not establish that fact for the modeled
shallow aggregate reads and copies.

## Corpus terminology

- Six historical instances in five operation classes.
- C1: by-value aggregate read at initialization, instance #3, p1.
- C2: struct-constructor copy on reassignment, instance #5, p2.
- C3: closure capture-list lowering copy, instance #6, p3.
- C4: drop of unowned/interned storage, instance #4, p4.
- C5: alias return, instances #1 and #2 together, p5.
- Five user-level mechanism probes, one per class. They are not literal
  replays of six internal sites.
- Five historical incidents had fixes at the baseline; #5 was pending.
  Clean residual probe outcomes are reported separately.

## Story arc

1. Introduction: ownership invariant, scoped contributions, and no
   general claim that affine types or automatic drop are unsound.
2. Background: subject Copy/Move and current NLL implementation,
   shallow construction, and allocator masking.
3. Case study: historical record, frozen builder, fixed population
   rule, excluded stale-cache incident, and provenance.
4. Taxonomy: six instances, five classes, five probes.
5. Formal model: exact three-type big-step calculus, A1-A4, witness
   counterexamples, general no-free theorem, and restricted general
   deep-copy preservation theorem.
6. Repairs: loans, deep copies, reference counts, suppression, and
   leak mode, distinguished by proof scope and resource cost.
7. Evaluation: RQ1 residual probes, RQ2 M01 detection, RQ3 targeted
   fixes, RQ4 source-level clone-proxy benchmark.
8. Related work: primary Rust, Polonius, C++, Hylo/Val, Swift, bug
   study, mutation, sanitizer, and Lean sources with scoped claims.
9. Discussion: consolidated threats and applicability conditions.
10. Conclusion: no claim beyond the recorded evidence.
11. Artifact guide: exact reproduction and evidence map.

## Research questions and answer locations

- RQ1, Section 7.2: p4 and p5 have clean residual real-free failures;
  p4 depends on the arena stub. Plain leak runs mask them, while LSan
  outcomes remain visible in several probes.
- RQ2, Section 7.3: selected general detectors do not kill M01;
  real-free p1 does. p4/p5 are not differential detections. The current
  replay has 1/5 differential probes, not a general mutation score.
- RQ3, Section 7.4: at `07ef273`, all plain probes and p1/p4/p5
  sanitizer runs are clean; p2/p3 LSan reports remain. No full-compiler
  safety conclusion follows.
- RQ4, Section 7.5: 3 warmups and 21 trials per configuration, with
  median, mean, sample standard deviation, range, raw samples, and
  paired baselines. The deep-copy configuration is a source proxy.

## Binding scope corrections

- NLL exists in the pinned compiler. Do not call it borrow-free.
- The stale-cache double-free is environmental and excluded.
- Historical compiler incidents and new user-level probes are separate
  populations.
- Hylo is not evidence for implicit deep copies on every read.
- Leak mode gives only modeled dangling-pointer safety, with potential
  unbounded growth.
- General Theorem 3 applies to repair (b) in the restricted calculus.
  Repairs (a), (c), and (d) are witness-level.
- Four compared repair strategies are not claimed exhaustive.

## Status

- [x] Corpus and taxonomy reconciled.
- [x] Clean/M01/fixed corpus replay with durable raw reports.
- [x] M01 targeted and self-compilation detector logs.
- [x] Formal calculus and axiom audit, including corrected refcount
      sharing semantics.
- [x] Portstress raw trials and statistical summaries.
- [x] Primary citations and labeled cross-references.
- [x] Artifact manifest and reproduction drivers.
- [x] Research report action checklist in
      `notes/research-report-revision.md`.
