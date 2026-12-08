# `code/formal/` — mechanization of §5

`Calculus.lean` mechanizes the calculus of §5 ("A Calculus for Move +
Shallow Read + Scope-Exit Drop") of the paper in plain Lean 4 core
(no Mathlib). It compiles with zero errors, no `sorry`, and no axioms beyond
Lean's three standard ones (`propext`, `Classical.choice`,
`Quot.sound`).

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
| `execB_assign` | The repair-(b) machine's assign step, as a closed-form `rfl` equation (drop glue, then read, then deep bind) | `rfl` |
| `inv_sgl` | Per-name type uniqueness: two context entries for one name agree on the type | induction |
| `inv_drop_core` | Dropping a name preserves the consumption invariant `CtxInv`, given per-entry freed-set bookkeeping | structured intro |
| `inv_assign_move_free` / `_nofree` / `inv_assign_var_share` / `inv_assign_clone` | The invariant transfer for each assign shape (drop-glue fires / consumed source / share / clone) — the §5 glue of #5 | structured intro |
| `sweep_inv` | The A3 block-exit sweep preserves `CtxInv` on every unswept name: freed-set geometry, address disjointness, and per-entry liveness all survive | induction on the sweep list |
| `sweep_binds_names` | The sweep only rewrites ownership: every binding of the swept state comes from the original one | induction |
| `tcheck2_sgl` / `tcheck2_mem_type` / `tcheck2_type_stable` | The checker preserves single-entry typing, entry survival, and per-name type stability | induction on statements |
| `execB_preserves_scope` | Theorem 3's `scope` case: the checker maps the context through the block's consumption flags; the sweep touches only block-local names, so outer entries' invariant clauses survive verbatim | `sweep_inv` + checker-survival lemmas |
| `execB_preserves` (**Theorem 3**) | Every NLL-well-typed program (`tcheck2`) runs under repair (b) to a state satisfying `CtxInv` — i.e. **no well-typed program double-frees** | induction; **all cases proved, no `sorry`** |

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

## The repairs (§6 obligation (iv), witness level)

Each repair is a one-rule variant of `exec` (`execD`, `execA`,
`execB`, `execC`), and each of the three witnesses plus the A1
control is **decided** under it — every cell of the matrix below is
a computation:

| Strategy | p1 (byval read) | p4 (interned) | p5 (alias return) | A1 control |
|---|---|---|---|---|
| (d) suppression (`execD`) | closed | **open** | **open** | no regression |
| (a) loans (`execA`) | closed | **open** | closed | no regression |
| (b) deep constructors (`execB`) | closed | closed | closed | no regression |
| (c) refcounting (`execC`) | closed | closed | closed | no regression |

The openness cells are findings, matching the corpus history:
(d)'s syntactic rule only suppresses IndexExpr initializers (p5's
call-shaped init and p4's var-move are invisible to it), and (a)
leaves variable moves untouched (p4's move of an interned buffer).
Only (b) and (c) close all three; (b) is what the shipped fixes
actually implement. (c) encodes interned storage as a permanent
interning-table reference (owner count floors at 1). Theorem names:
`thm{D,A,B,C}_{p1,p4,p5,ctrl}`.

## Not mechanized (future work)

The general (all-programs) safety theorem per repair; separating
(a)'s static loan-liveness from (c)'s runtime refcount accounting
(they coincide in this scope-disciplined fragment); absorbing more
of the recursive classification into the model.
