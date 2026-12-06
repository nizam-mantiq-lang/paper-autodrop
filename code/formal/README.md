# `code/formal/` — mechanization of §5

`Calculus.lean` mechanizes the calculus of §5 ("A Calculus for Move +
Shallow Read + Scope-Exit Drop") of the paper in plain Lean 4 core
(no Mathlib). It compiles with zero errors and no axioms beyond Lean's
three standard ones (`propext`, `Classical.choice`, `Quot.sound`) —
no `sorry`, no postulates.

## What is mechanized

- **Model**: a big-step operational semantics over a heap of buffers,
  each with a storage class (heap vs. interned/static — p4's witness
  needs the interned class), and per-binding ownership states
  (`owned` / `moved` / `dropped`). Machine states are pure data
  (assoc lists), so witness executions are decidable by computation.
- **Axioms A1–A4** as the binding rules of the semantics:
  - A1 (move): `let b = a` from a variable read transfers ownership —
    the source becomes `moved`, its scope drop suppressed. (This part
    of the shipped compiler is right.)
  - A2 (shallow read): `let s = l[i]` copies the representation (the
    buffer address) and marks the destination `owned` — the buffer is
    shared, nothing records the sharing. (This is the hole.)
  - A3 (scope drop): at block exit, every `owned` drop-type binding
    executes `free()` on its buffer.
  - A4 (classification): drop-ness is a property of the type alone.
- **free() as a regime parameter** (`Regime`): `freeReal` (the
  C-runtime regime: NULL-safe, arena-guarded, frees otherwise; the
  guard is modeled as a storage-class check, which the probe builds'
  guard stub lacks) and `freeLeak` (the shipped leak-mode: the drop
  site runs, nothing is freed).

## Theorems (all mechanically checked)

| Theorem | Statement | Proof |
|---|---|---|
| `thm1a` | The p1 witness program is well-typed under A1–A4 and its execution ends in `doubleFree(1)` | `decide` |
| `thm1b` | The p4 witness (interned literal through a variable move) is well-typed and ends in `freeStatic(2)` | `decide` |
| `thm1c` | The A1 control — the same shape over heap storage — is memory-safe: `b` dropped, `a` moved, freed set exactly `[1]` | `decide` |
| `thm2` | Under the leak regime, ANY statement sequence from a clean freed-set executes without any violation, and memory is never modified | induction |

`thm1a`/`thm1b` are proved by computation over the concrete machine —
that is the point: the witnesses are small enough that the double-free
and static-free are direct computations, not subtle proofs.
`thm2` uses a stronger invariant than §5.3 states: the leak regime
never modifies memory at all, so no violation is even reachable.

## Verify

```sh
curl -sSfL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y
lean Calculus.lean          # zero output = compiles, zero errors
# axiom check (append to a copy):
#print axioms thm1a   # → [propext, Classical.choice, Quot.sound]
```

Verified with Lean 4.36.0. Note for future Lean versions: the
`lemma` keyword no longer exists (use `theorem`), and core Lean has
no `DecidableEq (Except α β)` instance (this file supplies one).

## Not mechanized (future work)

§5's obligation (iv): soundness of each repair of §6 by strengthening
exactly one axiom (loads-produce-loans, deep constructors,
refcounting, suppression), each shown to close the p1/p4/p5 witnesses
without opening a leak-or-crash elsewhere.
