= A Calculus for Move + Shallow Read + Scope-Exit Drop

This section states the formal object; the mechanization (Lean 4,
`code/formal/Calculus.lean`) compiles with zero errors and no axioms
beyond Lean's three standard ones.

#heading(level: 2)[Syntax]

Types: base types `int`, `ptr` (Copy); aggregate `S{f:T,...}`;
classification `copy(T)` defined recursively (base types Copy;
`copy(S{...})` = conjunction over fields). A heap of buffers `H`,
each with an owner set `O(h)` (a multiset of bindings, possibly
including `static` for interned storage and `shared` for interned
aggregates). Bindings map names to values (representations) with an
ownership state `owned`, `moved`, `dropped`.

Programs: `let x = e` (with `e` a variable read, an aggregate
read `e[f]`, a field read, a constructor `S{...}`, or a call);
sequencing; blocks (scopes); and at scope exit, for every binding
still `owned` with non-Copy type, the injected `drop(x)`.

#heading(level: 2)[The axioms that produce the family]

- A1 (move): reading a Move-typed variable `y` into `x` sets `y` to
  `moved` and `x` to `owned`.
- A2 (shallow read): reading an aggregate `e[f]` or a struct
  constructor copies the *representation*; heap buffers reachable
  from the representation are shared, not transferred: the owner set
  gains `x` but the buffer is not duplicated.
- A3 (scope drop): at scope exit, for each `owned` non-Copy `x`,
  execute `free(b)` for every buffer `b` reachable from `x`'s
  representation, and mark `x` `dropped`.
- A4 (classification): `copy(T)` is decided by the type alone;
  nothing at read time records whether the representation was
  freshly constructed or read out of another aggregate.

#heading(level: 3)[Theorem 1 (unsoundness of A1–A4)]

*There is a well-typed program under A1–A4 whose execution performs
`free` twice on one buffer, or `free` on storage never allocated
(static), or a read of freed storage.*

Witness (p1's shape): with `l : List[String]` a live binding,

```
let s = l[0];        // A2: O(buf(s.data)) += s, representation shared
// scope exit of the iteration: A3 frees buf(s.data)
use l[0];            // reads freed storage
// l's scope exit: A3 frees buf(s.data) again — double free
```

Well-typedness holds because `s`'s type is Move and its read is an
aggregate read (permitted; only variable moves are tracked), and
`s`'s drop is justified because `s` is `owned` (per A2, the owner set
gained `s`). The failure is exactly the corpus instances #3, #5
(reassignment variant), #6 (lowering-internal variant). The static
witness (p4) instantiates A3 with a buffer whose owner set contains
`static` — the system has no rule that excludes it from scope drops.

#heading(level: 3)[Theorem 2 (leak-mode masking)]

*Under the degenerate axiom A3′ (drop executes but `free` is
skipped), A1–A4 is memory-safe: no double-free, no use-after-free —
every violation becomes a leak.*

This is the shipped regime (§2.5). Theorem 2 formalizes what the
compiler's own comment claims ("neutering free extinguishes the whole
shallow-copy UAF class") and prices it: soundness is recovered by
making every drop a leak. The corpus replay confirms both theorems'
empirical content (§7).

#heading(level: 2)[Mechanization status and remaining obligations]

Obligations (i)–(iii) are mechanized in Lean 4.36 (plain core, no
Mathlib; `code/formal/Calculus.lean`): (i) a big-step operational
semantics over a heap of buffers with per-address storage class (heap
vs. interned) and per-binding ownership; (ii) Theorem 1 by the p1, p4
and p5 witnesses plus the A1 control — each proved by computation
(`decide`), since the witnesses are concrete machines: the p1 and p5
witnesses reduce to `doubleFree(1)`, the p4 witness to
`freeStatic(2)`, and the variable-move control to a clean final state
whose freed set is exactly `[1]`; (iii) Theorem 2 by induction on
statements with the stronger invariant that the leak regime never
modifies memory at all — no violation is even reachable.

Obligation (iv) is mechanized at witness level: each §6 repair is a
variant of `exec` with exactly one rule changed, and each of the
three witnesses plus the A1 control is decided under it (§6.8). Every
theorem in the file is checked axiom-free (`#print axioms`: only
`propext`, `Classical.choice`, `Quot.sound`).

What remains open: the general (all-programs) safety theorem per
repair — (a)'s loan-liveness and (c)'s refcount accounting coincide
in this scope-disciplined fragment, and separating them (or proving
safety beyond the witnesses) is future work, as is absorbing more of
the recursive classification before the model stops being "small."
