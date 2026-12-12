= A Calculus for Move, Shallow Read, and Scope-Exit Drop <formal-model>

The mechanization uses Lean 4.36.0 @lean4 and is available as
`code/formal/Calculus.lean`. It contains no `sorry` or user-declared
axioms. The recorded axiom audit reports only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound` dependencies. The file
uses a big-step operational semantics, so Theorem 3 below is a
big-step preservation result, not a small-step progress-and-
preservation proof for Rust or for the complete Nizam language. Oxide
and the Polonius formalization illustrate the substantially broader
semantics and metatheory needed for those stronger claims
@weiss-oxide @wu-polonius.

#heading(level: 2)[Syntax and machine model] <formal-syntax>

The modeled types are `i64`, `str`, and `lst`. `i64` is non-drop;
`str` and `lst` are drop types. This finite type grammar is a deliberate
simplification: the compiler's recursive struct classification is not
mechanized. Expressions are variable reads `var(x)`, aggregate reads
`idx(x)`, literals `lit(a)`, and alias returns `alias(x)`. Statements
are let binding, assignment, explicit drop, sequencing, lexical scope,
and skip.

A binding contains a name, type, buffer address, and ownership state.
The base states are `owned`, `moved`, and `dropped`; repair variants add
`held` and `loan`. Memory maps addresses to heap or static storage and
records a freed-address set. A violation is `doubleFree(a)`,
`freeStatic(a)`, or `useFreed(a)`. The model represents one address per
binding, not a graph of nested allocations. Allocation supply and
reference-count fields are used only by repair variants.

The real-free regime rejects a static address or an address already in
the freed set; otherwise it adds the address to that set. The leak
regime returns memory unchanged. Reading any expression checks whether
its resulting address is already in the freed set.

#heading(level: 2)[A1-A4: the modeling rules that produce the family] <formal-assumptions>

A1-A4 are rules of this core machine, not assumptions about all Rust
programs and not facts proved about the compiler implementation.

- *A1, variable move.* Binding a drop-typed variable read transfers
  ownership: the destination becomes `owned` and the source becomes
  `moved`. Non-drop variable reads share without a move.
- *A2, shallow construction.* Aggregate reads, alias returns, and
  literals bind their result address as `owned` without recording
  provenance. Aggregate and alias reads leave the source owner intact,
  so two bindings can own one address. A literal may denote static
  storage.
- *A3, automatic destruction.* Dropping an `owned` drop-typed binding
  applies the selected free regime to its address and marks it
  `dropped`. Scope exit sweeps block-local bindings. Assignment runs
  the old value's drop glue *before* reading the right-hand side.
- *A4, type-only drop classification.* Drop behavior is determined by
  `Ty.isDrop`. No read-time bit distinguishes fresh, borrowed,
  interned, or aliased storage.

#heading(level: 3)[Theorem 1: concrete well-typed counterexamples]

*There are `tcheck`-well-typed statements whose real-free execution
raises a modeled violation.*

The theorem is existential and is proved by computation on three
witnesses, not by a universal claim that every accepted program fails:

- `P1` binds a list, shallow-reads an element in an inner scope, drops
  the element, and then drops the list. `thm1a` proves both
  `wellTyped(P1)` and `doubleFree(1)`.
- `P4` moves a static literal through a variable and drops the final
  owner. `thm1b` proves `wellTyped(P4)` and `freeStatic(2)`.
- `P5` binds an alias return while leaving the argument owned.
  `thm1d` proves `wellTyped(P5)` and `doubleFree(1)`.

The `PC` control uses a heap-backed variable move instead. `thm1c`
computes a successful final state in which the source is moved, the
destination is dropped, and the freed set is exactly `[1]`. Thus A1
alone does not create the witnessed double free.

#heading(level: 3)[Theorem 2: dangling-pointer safety in the no-free regime]

*For every statement `P` and every machine state `s` whose freed set is
empty, there is a state `s'` such that `exec freeLeak s P = ok s'` and
`mem(s') = mem(s)`.*

`thm2` is proved by induction on statements. Its stronger intermediate
result, `exec_leak_safe`, establishes memory equality; the exported
theorem records equality of the freed sets. Since the freed set starts
empty and never changes, no read can observe a freed address and no
free can be repeated or applied to a newly freed address.

This theorem is deliberately narrower than "memory safety." It says
nothing about leaks, allocation failure, out-of-bounds access, data
races, unsafe FFI, or features absent from the calculus. Its cost is
that no allocation is reclaimed by the modeled drops. In the full
system, allocations can therefore accumulate without bound.

#heading(level: 2)[Theorem 3: deep-copy preservation in the restricted fragment] <theorem-3>

Repair (b), `execB`, clones every non-variable construction into a
fresh heap address while retaining A1 variable moves. The refined
checker `tcheck2` tracks consumption, rejects reads and drops of
consumed names, rejects cross-type variable bindings, restricts
literal addresses, disallows rebinding in its single-entry context,
and checks assignment right-hand sides after consuming the target.
It is not the subject compiler's complete NLL checker.

The machine-checked statement is:

```
for all P, gamma, gamma'', s,
  tcheck2 gamma P = some gamma''  ->
  CtxInv gamma s                  ->
  exists s', execB freeReal s P = ok s' /\ CtxInv gamma'' s'
```

*Compiler-correspondence caveat.* The mechanized results establish
properties of the specified abstract machine and its repair variants.
They do not establish a refinement relation between that machine and
the complete Nizam/Mantiq compiler. Consequently, Theorems 1 through 3
demonstrate the formal behavior of the modeled ownership mechanisms,
not end-to-end compiler correctness.

`CtxInv` requires, among other clauses, that context entries and
bindings agree on types and heap addresses; live drop-typed bindings
are uniquely owned and not freed; consumed entries are moved or
dropped; bindings and freed addresses lie below the allocation supply;
and fresh heap addresses are at least 3. `tcheck2` separately requires
literal addresses below 3. These are explicit preconditions, not
properties inferred for arbitrary machine states.

The proof induction covers every statement constructor, including
assignment and scope. Because successful `ok` execution excludes all
three constructors of `Viol`, the result covers double free, static
free, and use of a freed address *within this fragment and under this
invariant*. It is a general all-statements theorem for repair (b) in
the core calculus, not merely a witness theorem. Recursive aggregate
classification, absence of leaks, and safety of the full source language
remain outside its statement.

#heading(level: 2)[Mechanization boundary and artifact checks] <formal-limits>

Theorems 1 and 2 and Theorem 3 are checked directly by Lean. Repair
variants (a), (c), and (d) have only the decided p1/p4/p5/control
matrix in @mechanized-matrix. For repair (c), the model shares the
original address and increments its reference count; static storage
starts with a permanent interning-table reference. This is distinct
from repair (b)'s fresh allocation.

The empirical `.nz` probes are not extracted from, or proved equivalent
to, these `Stmt` witnesses. Only p1, p4, and p5 have direct formal
witness counterparts. In particular, the clean p2 and p3 leak reports
must not be described as five double-freeing formal witnesses. The
model omits general function calls, conditionals and loops as syntax,
recursive aggregates, multiple buffers per value, globals, unsafe code
and foreign-function interface (FFI), interior mutability, concurrency,
allocation failure, and
resource-exhaustion semantics. General all-statements safety for
repairs (a), (c), and (d), a compiler correspondence theorem, and a
leak-freedom theorem remain future work.

`code/formal/check.sh` recompiles the development, checks for
placeholders, prints the dependencies of the principal theorems, and
stores the output in `data/formal_verification.txt`.
