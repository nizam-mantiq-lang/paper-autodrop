# Lean mechanization

`Calculus.lean` mechanizes the restricted calculus in the paper using
plain Lean 4 core, without Mathlib. The verified version is Lean 4.36.0.
The file has no `sorry`, `admit`, or user-declared axioms.

## Model

- Types are `i64`, `str`, and `lst`; drop-ness is `Ty.isDrop`. Recursive
  struct classification is not modeled.
- Expressions are variable reads, aggregate reads, literals, and alias
  returns. Statements are let, assignment, explicit drop, sequence,
  scope, and skip.
- A binding has a name, type, one address, and ownership state. Memory
  has a heap/static storage table and a freed set. Violations are
  `doubleFree`, `freeStatic`, and `useFreed`.
- A1 transfers drop-typed variable reads. A2 permits shallow owned
  aliases. A3 drops owned bindings, including old values before
  assignment RHS reads. A4 makes drop classification type-only.
- `freeReal` rejects static and repeated frees. `freeLeak` returns
  memory unchanged.

## Principal results

| Theorem | Exact scope | Proof |
|---|---|---|
| `thm1a` | `P1` is `tcheck`-well-typed and ends in `doubleFree(1)` | `decide` |
| `thm1b` | `P4` is well-typed and ends in `freeStatic(2)` | `decide` |
| `thm1d` | `P5` is well-typed and ends in `doubleFree(1)` | `decide` |
| `thm1c` | Heap-backed variable-move control frees address 1 once | `decide` |
| `thm2` | Every statement from an empty freed set succeeds under `freeLeak`, with unchanged freed set; the stronger helper proves all memory unchanged | induction |
| `execB_preserves` | For every `P`, context, and state, `tcheck2 gamma P = some gamma''` and `CtxInv gamma s` imply successful `execB freeReal` execution and `CtxInv gamma'' s'` | induction, all cases |

`execB_preserves` is a general big-step preservation theorem for the
restricted `tcheck2`/`CtxInv` fragment. It is not witness-only, a
small-step progress proof, a full Nizam safety theorem, or a leak-freedom
result. Its literal-address, heap-freshness, ownership, and uniqueness
preconditions are explicit in `CtxInv` and `tcheck2`.

## Repair witnesses

| Strategy | p1 | p4 | p5 | A1 control | General theorem |
|---|---|---|---|---|---|
| (d) suppression | closed | open, static free | open, double free | no regression | no |
| (a) loans | closed | open, static free | closed | no regression | no |
| (b) deep constructors | closed | closed | closed | no regression | yes, restricted fragment |
| (c) refcounts | closed | closed | closed | no regression | no |

Repair (c) shares the source address and acquires a reference for
aggregate reads, alias returns, and literals. Static addresses begin
with a permanent interning-table reference. Variable moves transfer a
reference rather than incrementing it. `bindRC_idx_aliases` checks that
an aggregate read retains the address; `thmC_p1_two_owners` computes
that p1's list and shallow-read binding hold two references before
scope exit.

## Verify

From the repository root:

```sh
bash code/formal/check.sh
```

The script writes `data/formal_verification.txt` with the Lean version,
source hash, zero-placeholder check, compiler output, and `#print axioms`
results for the principal theorems and witnesses. The audit reports only
`propext`, `Classical.choice`, and `Quot.sound` where required. The p1
count computation needs only `propext`.

Pre-existing style and deprecation warnings may be printed. Errors are
not accepted by the script.

## Not mechanized

General safety for repairs (a), (c), and (d); recursive aggregates and
multiple buffers per value; general calls, conditionals, loops as
syntax, globals, unsafe FFI, interior mutability, concurrency, and
allocation failure; translation correctness from `.nz` to `Stmt`; and
leak freedom or resource-exhaustion properties.
