= Repairs

The family can be closed by strengthening exactly one axiom of §5.2
per strategy. We position four, plus the shipped degenerate form.

#heading(level: 2)[The repair spectrum]

#figure(
  table(
    columns: 5,
    align: left,
    [*Strategy*], [*Axiom changed*], [*Double-free?*], [*Leak?*], [*Cost*],
    [leak-mode (shipped)], [A3′: free skipped], [no], [everything], [all drop-site traffic wasted; unbounded leak growth],
    [(d) drop suppression (`is_aliasing_init`)], [A3 skips non-fresh reads], [no], [yes — suppressed drops leak], [syntactic heuristic; no soundness claim],
    [(a) loads produce loans (NLL)], [A2 records a loan on the source], [no], [no], [borrowck complexity; per-read loan tracking],
    [(b) deep copy constructors], [A2 allocates fresh buffers], [no], [no], [runtime copies of every byval aggregate read],
    [(c) field refcounts / fat slots], [A3 conditional on the owner set], [no], [no], [per-field refcount traffic; value semantics change],
  ),
  caption: [Repair strategies. Leak-mode is the degenerate endpoint: soundness recovered by making every drop a leak.],
) <repair-table>

#heading(level: 2)[(d) The shipped drop-suppression heuristic]

`BorrowChecker.is_aliasing_init` suppresses the auto-drop when a
VarDecl's initializer is an `IndexExpr` or a `deref` UnaryExpr — the
two syntactic shapes that produce shallow reads. §7 measures its
protection precisely: with the heuristic disabled (mutation M01), the
p1 witness crashes with an address-sanitizer double-free; with it
enabled, the suppressed drop becomes a leak invisible in leak-mode
builds. The heuristic is syntactic: it cannot see whether the read is
the *last* use of the source, so it must suppress conservatively —
and every false positive is a leak.

#heading(level: 2)[(a) Loads produce loans]

The NLL machinery already landed (§2.4): CFG-point liveness, loans,
field-projection borrows. Extending it so that a byval aggregate read
creates a *loan* on the source — drop of the source is suppressed
while the loan lives, and the loan dies at the last use of the
destination — closes A2's gap with machinery that exists. The cost is
borrow-checker complexity at every aggregate read, and a semantic
change: `list[i]` twice now borrows the list twice. Expressiveness
gain: no heuristic, no leak side, a soundness claim.

#heading(level: 2)[(b) Deep-by-construction copy constructors]

The Hylo/Val position: by-value reads of aggregates *allocate* — the
constructor deep-copies pointer-bearing fields, so A2's sharing never
happens. Sound by construction, but every `list[i]` read of a String
now copies `len` bytes of buffer. The compiler's own corpus shows
what this costs in practice: the instance-#3 fix was a source-level
hand-written deep copy, and it is the guard that still holds under
mutation M01 (§7). Measure: §7's probes run unmodified in this mode.

#heading(level: 2)[(c) Field-level refcounting]

Fat slots: every pointer-bearing field carries a refcount;
construction increments, drop decrements, zero frees. Closes the
family unconditionally, at the cost of refcount traffic on every
field copy and a change to the value semantics (copies are no longer
free). The dict note's suggestion; the closest to what the C++
ecosystem does.

#heading(level: 2)[Positioning]

Leak-mode and (d) are the shipped answers: the allocator makes the
family unobservable, and the heuristic suppresses the most common
drop site. Both leak. (a) reuses existing machinery for a soundness
claim at borrowck cost; (b) and (c) move the cost to runtime, where
it is measurable by the §7 probes. The formal obligations are in
§5.4: each strategy strengthens one axiom and must close the
p1/p4/p5 witnesses without opening a new violation.

#heading(level: 2)[The mechanized obligation]

Each repair is mechanized as a one-rule variant of the semantics
(`code/formal/Calculus.lean`) and the witnesses are decided under
it — every cell below is a computation, not a proof sketch:

#figure(
  table(
    columns: 5,
    align: left,
    [*Strategy*], [*p1 (byval read)*], [*p4 (interned)*], [*p5 (alias ret.)*], [*A1 control*],
    [(d) suppression], [closed], [*open* — call-shaped init], [*open* — var-move init], [no regression],
    [(a) loans], [closed], [*open* — moves unaffected], [closed — alias reads borrow], [no regression],
    [(b) deep constructors], [closed], [closed — literals clone], [closed — byval clones], [no regression],
    [(c) refcounting], [closed], [closed — count floors at 1], [closed], [no regression],
  ),
  caption: [Mechanized witness matrix (decided, axiom-free). "Open" means the witness still reaches its violation under the repair: (d)'s syntactic rule only sees IndexExpr initializers, and (a) leaves variable moves — including p4's move of an interned buffer — untouched.],
) <mechanized-matrix>

The matrix is the paper's argument in miniature: (d) — the shipped
heuristic — closes only the shape it was written for, which is
exactly the corpus history (p4 and p5 each needed a dedicated fix:
the codegen clone and the narrow alias-return rule). (a) closes the
alias return too — an alias return is a byval read — but leaves
p4's move-of-interned open. Only (b) and (c) close all three, and
(b) is the repair the shipped fixes actually implement. The (c)
model encodes interned storage as a permanent interning-table
reference (count floors at 1, never freed) — the guard the probe
builds' arena stub lacked. In this scope-disciplined fragment,
(a)'s loan-liveness and (c)'s refcount accounting coincide: the
loan's scope always exits first, so the source's drop still fires
exactly once.
