/-
  Calculus.lean — A calculus for move + shallow read + scope-exit drop.

  Mechanization of §5 of "Who Owns This Buffer?" (paper-autodrop).
  Plain Lean 4 core; no Mathlib.

  Model (§5.1):
  - A heap of buffers, each with a storage class (Heap or Static —
    the interned class is p4's witness requirement: the arena-guard
    stub in probe builds cannot distinguish static from heap, so
    static storage reaches free()).
  - Bindings map names to buffer addresses and an ownership state
    (owned / moved / dropped), with the binding's type (A4 decides
    drop-ness by TYPE alone).
  - Statements: let-binding, assignment (the #5 reassignment
    mechanism: the OLD value's drop glue fires), explicit drop,
    sequencing, and blocks with compiler-injected auto-drops at
    exit (A3).

  The axioms that produce the family (§5.2):
  - A1 (move): reading a variable transfers ownership — the source
    becomes moved (its scope drop suppressed). This part WORKS: it
    is what the shipped compiler does right (probe p4's IR: only
    `b`'s drop fires after `let b = a`).
  - A2 (shallow read): reading an aggregate element copies the
    REPRESENTATION (the address) without transferring the buffer —
    the destination is marked owned, the source stays owned, the
    buffer is shared. Nothing records the sharing (A4).
  - A3 (scope drop): at block exit, every OWNED binding of drop
    type executes free() on its buffer.
  - A4 (classification): drop-ness is a property of the type alone;
    no read-time provenance.

  Theorems (§5.3), all mechanically checked in this file:
  - Theorem 1a (the p1 witness): probe p1's shape is well-typed
    under A1–A4 and its execution ends in a double free.
  - Theorem 1b (the p4 witness): the interned-literal shape is
    well-typed and ends in free() on static storage.
  - Theorem 1c (the A1 control): the same shape through a VARIABLE
    move instead of an aggregate read is memory-safe — isolating
    the hole to A2, not to A1 or A3.
  - Theorem 2 (leak-mode masking): under the degenerate regime A3'
    (drop sites run, free is skipped), NO statement sequence in
    this fragment produces any violation — every double-free and
    static-free becomes a leak. This is the shipped regime
    (std/mem.nz: "neutering free extinguishes the whole shallow-copy
    UAF class"), priced by Theorem 2's cost side: soundness by leak.
-/

namespace AutoDrop

/- ## Syntax -/

/-- Types. Drop-ness is decided by the type alone (A4): `i64` is a
base (bitwise-copy) type; `str`/`lst` are drop types. The real
system's classification is recursive over struct fields; the
fragment keeps the distinction directly on types. -/
inductive Ty where
  | i64 : Ty
  | str : Ty
  | lst : Ty
  deriving BEq, Repr

def Ty.isDrop : Ty → Bool
  | .i64 => false
  | _ => true

abbrev Var := String
abbrev Addr := Nat

/-- Expressions: a variable read (A1 territory), an aggregate
element read `l[i]` (A2 territory — the family's origin), a literal
(fresh storage; the only genuinely owned origin), and an alias
return: a call returning its byval parameter as-is (p5's shape —
the callee's internal move is not propagated to the caller, so the
caller's binding owns a buffer someone else still owns). -/
inductive Exp where
  | var : Var → Exp
  | idx : Var → Exp
  | lit : Addr → Exp
  | alias : Var → Exp

/-- Statements. -/
inductive Stmt where
  | letE : Var → Ty → Exp → Stmt   -- `let x : T = e`
  | assign : Var → Exp → Stmt      -- `x = e`: old value's drop fires (#5)
  | dropS : Var → Stmt             -- explicit drop
  | seq : Stmt → Stmt → Stmt
  | scope : Stmt → Stmt            -- block: A3 auto-drops at exit
  | skip : Stmt

infixr:60 " ;; " => Stmt.seq

/- ## Machine state -/

inductive Storage where
  | heap : Storage
  | static : Storage
  deriving BEq, Repr

/-- Ownership state of a binding. `held` marks the (d) repair's
suppressed drop (the syntactic heuristic bound the buffer as a
non-fresh read and skipped its auto-drop); `loan` marks the (a)
repair's loan (an aggregate or alias read borrowed the buffer
instead of owning it). Both are skipped by the sweep — that is
precisely the leak column of the repair table. -/
inductive Own where
  | owned : Own
  | moved : Own
  | dropped : Own
  | held : Own
  | loan : Own
  deriving BEq, Repr, DecidableEq

/-- Memory: storage class per address and the freed set. The
storage table is an assoc list (unlisted addresses default to
static — the interned/.rodata default; only genuinely heap-allocated
buffers are listed), so machine states are pure data and the
witness theorems below are decidable. -/
structure Mem where
  storage : List (Addr × Storage)
  freed : List Addr

def Mem.storageOf (m : Mem) (a : Addr) : Storage :=
  (m.storage.lookup a).getD .static

def Mem.isFreed (m : Mem) (a : Addr) : Bool := m.freed.contains a
def Mem.freeMark (m : Mem) (a : Addr) : Mem := { m with freed := a :: m.freed }

/-- Bindings: assoc list of name, type, address, ownership state.
An assoc list (not a function) so the A3 sweep is constructible. -/
abbrev Binds := List (Var × Ty × Addr × Own)

structure State where
  binds : Binds
  mem : Mem
  -- Allocation supply (next fresh address) and refcount table,
  -- carried for the §6 repairs; the base semantics ignores them.
  fresh : Nat
  rc : List (Addr × Nat)

def lookupOwn (b : Binds) (v : Var) : Own :=
  match b.lookup v with
  | some (_, _, o) => o
  | none => .dropped

def lookupAddr (b : Binds) (v : Var) : Addr :=
  match b.lookup v with
  | some (_, a, _) => a
  | none => 0   -- unreachable in well-typed programs (typeCheck)

def State.addrOf (s : State) (v : Var) : Addr := lookupAddr s.binds v
def State.ownOf (s : State) (v : Var) : Own := lookupOwn s.binds v

def State.setOwn (s : State) (v : Var) (o : Own) : State :=
  let upd := fun (b : Var × Ty × Addr × Own) =>
    if b.1 = v then (b.1, b.2.1, b.2.2.1, o) else b
  { s with binds := s.binds.map upd }

def State.bind (s : State) (v : Var) (t : Ty) (a : Addr) : State :=
  { s with binds := (v, t, a, .owned) :: s.binds }

/- ## Violations -/

inductive Viol where
  | doubleFree : Addr → Viol
  | freeStatic : Addr → Viol
  | useFreed : Addr → Viol
  deriving DecidableEq

-- Machine states are pure data, so witness executions below are
-- decidable by direct computation.
deriving instance DecidableEq for Ty, Storage, Mem, State

-- Core Lean has no DecidableEq for Except; `decide` on witness
-- executions needs it.
instance {α β : Type} [DecidableEq α] [DecidableEq β] : DecidableEq (Except α β)
  | .error a, .error b =>
      match decEq a b with
      | .isTrue h  => .isTrue (by rw [h])
      | .isFalse h => .isFalse (fun h' => h (Except.error.inj h'))
  | .error _, .ok _    => .isFalse (fun h => by cases h)
  | .ok _,    .error _ => .isFalse (fun h => by cases h)
  | .ok a,    .ok b    =>
      match decEq a b with
      | .isTrue h  => .isTrue (by rw [h])
      | .isFalse h => .isFalse (fun h' => h (Except.ok.inj h'))

abbrev Run := Except Viol State

/- ## free(): the two allocator regimes (§2.5) -/

/-- The real-free regime: arena-guarded (modeled — the C runtime's
interning tables catch static storage; the probe-build guard stub
does not) and freeing otherwise. -/
def freeReal (m : Mem) (a : Addr) : Except Viol Mem := do
  if m.storageOf a == .static then
    throw (.freeStatic a)
  if m.isFreed a then
    throw (.doubleFree a)
  pure (m.freeMark a)

/-- The shipped leak-mode regime (std/mem.nz and the compiler TU
override): the drop site runs, the checks pass, nothing is freed. -/
def freeLeak (m : Mem) (_a : Addr) : Except Viol Mem := pure m

/-- The allocator regime is a parameter of the semantics. -/
abbrev Regime := Mem → Addr → Except Viol Mem

/- ## Reading expressions (A1/A2) -/

/-- Reading an expression yields the address of its representation.
A variable whose buffer is freed reads freed storage. -/
def readExp (s : State) (e : Exp) : Except Viol Addr :=
  let a := match e with
    | .var v => s.addrOf v
    | .idx v => s.addrOf v   -- A2: the element's representation is
                             -- the shared buffer, not a copy
    | .lit a => a
    | .alias v => s.addrOf v -- p5: the call returns the param's buffer
  if s.mem.isFreed a then throw (.useFreed a) else pure a

/-- Binding `x : t = e` with resolved address `a`:
- from a VARIABLE read: source moved, `x` owns (A1);
- otherwise (aggregate read, literal): `x` owns, source untouched —
  the representation was duplicated, the buffer was not (A2; A4
  records nothing). -/
def bindVar (s : State) (x : Var) (t : Ty) (e : Exp) (a : Addr) : State :=
  match e with
  | .var v => if t.isDrop then (s.bind x t a).setOwn v .moved else s.bind x t a
  | _ => s.bind x t a

/- ## The A3 sweep: compiler-injected auto-drops at scope exit -/

/-- At scope exit, every OWNED binding of drop type frees its
buffer. `vs` lists the bindings being swept (those bound inside the
block, in innermost-first order). -/
def sweep (r : Regime) (s : State) : List Var → Run
  | [] => pure s
  | v :: rest =>
    match s.binds.lookup v with
    | some (t, a, o) =>
      if o = .owned && t.isDrop then
        match r s.mem a with
        | .error e => .error e
        | .ok m => sweep r ({ s with mem := m } |>.setOwn v .dropped) rest
      else sweep r s rest  -- moved/dropped/held/loan: no drop fires
                           -- (held/loan ARE the leak column)
    | none => sweep r s rest

/- ## Big-step execution -/

def exec (r : Regime) (s : State) : Stmt → Run
  | .skip => pure s
  | .seq a b => do
      let s1 ← exec r s a
      exec r s1 b
  | .letE x t e => do
      let a ← readExp s e
      pure (bindVar s x t e a)
  | .assign x e => do
      -- #5's mechanism: reassignment runs the OLD value's drop glue
      match s.binds.lookup x with
      | some (t, a, o) =>
        if o == .owned && t.isDrop then
          let m ← r s.mem a
          let a' ← readExp { s with mem := m } e
          pure (bindVar { s with mem := m } x t e a')
        else
          let a' ← readExp s e
          pure (bindVar s x t e a')
      | none =>
        -- unreachable for well-typed programs (tcheck requires the
        -- target to be bound); the type is a non-drop placeholder
        let a' ← readExp s e
        pure (bindVar s x .i64 e a')
  | .dropS x => do
      -- drop glue: only an owned, non-Copy binding frees
      match s.binds.lookup x with
      | some (t, a, o) =>
        if o == .owned && t.isDrop then
          let m ← r s.mem a
          pure ({ s with mem := m } |>.setOwn x .dropped)
        else
          pure (s.setOwn x .dropped)
      | none => pure s
  | .scope b => do
      let pre := (s.binds.map (·.1))
      let s1 ← exec r s b
      -- A3: drop everything bound inside the block, innermost first
      let inner := (s1.binds.filter (fun e => !(pre.contains e.1))).map (·.1)
      sweep r s1 inner

/- ## The type system (A4: per-type classification, no provenance) -/

/-- Expression well-formedness in context `γ`. The aggregate read
`l[i]` requires `l : lst` — and is PERMITTED unconditionally: no
borrow, no loan, no provenance. This permission is the hole. -/
def expOk (γ : List (Var × Ty)) : Exp → Bool
  | .var v => γ.any (fun g => g.1 = v)
  | .idx v => γ.any (fun g => g.1 = v && g.2 = .lst)
  | .alias v => γ.any (fun g => g.1 = v && g.2.isDrop)
  | .lit _ => true

/-- Type checking: thread the context, accept aggregate reads.
Shadowing does not occur in this fragment. -/
def tcheck (γ : List (Var × Ty)) : Stmt → Option (List (Var × Ty))
  | .skip => some γ
  | .letE x t e => if expOk γ e then some ((x, t) :: γ) else none
  | .assign x e => if expOk γ e && γ.any (fun g => g.1 = x) then some γ else none
  | .dropS x => if γ.any (fun g => g.1 = x) then some γ else none
  | .seq a b => do let γ1 ← tcheck γ a; tcheck γ1 b
  | .scope b => tcheck γ b   -- block-local names: the checker keeps
                             -- them (they cannot escape; harmless)

def wellTyped (P : Stmt) : Bool := (tcheck [] P).isSome

/- ## The NLL checker (tcheck2): consumed-tracking, flow-sensitive

The A4 checker above accepts p1 and p5; the hole is that it cannot
see SHARING. The NLL checker threads a consumed flag per name (NLL:
a name is alive or consumed — moved, dropped, or freed-through-its
owner) and rejects:
- reads of consumed names (use-after-move / use-after-drop),
- drops of consumed names (double drop),
- assignment whose old-value drop would free a buffer the RHS
  reads (`x = x`: the machine frees x's old buffer BEFORE
  evaluating the RHS, so a self-referencing RHS is use-after-free),
and it propagates consumption OUT of blocks (moves survive scope
exit — flow-sensitive, like NLL). -/

/-- Checker context: name, type, alive flag. -/
abbrev Ctx2 := List (Var × Ty × Bool)

def ctxLookup (γ : Ctx2) (v : Var) : Option (Ty × Bool) :=
  γ.lookup v

def ctxAlive (γ : Ctx2) (v : Var) : Bool :=
  match γ.lookup v with | some (_, a) => a | none => false

/-- Mark a name consumed. -/
def ctxKill (γ : Ctx2) (v : Var) : Ctx2 :=
  γ.map (fun g => if g.1 = v then (g.1, g.2.1, false) else g)

/-- Expression well-formedness under NLL: reads require liveness;
`idx` additionally requires the list type (as `expOk`). -/
def expOk2 (γ : Ctx2) : Exp → Bool
  | .var v => γ.any (fun g => g.1 = v && g.2.2)
  | .idx v => γ.any (fun g => g.1 = v && g.2.2 && g.2.1 = .lst)
  | .alias v => γ.any (fun g => g.1 = v && g.2.2 && g.2.1.isDrop)
  | .lit _ => true

/-- Literal-address discipline: literals denote INTERNED storage
(.rodata), whose addresses are disjoint from the heap addresses the
machine allocates (fresh ≥ 3). Without this, a literal read could
collide with a freed clone's address and trip `useFreed` — an
artifact of the untyped address space, not of the family. -/
def expLitOk : Exp → Bool
  | .lit a => a < 3
  | _ => true

/-- Consume the RHS's source exactly when the machine's binders
would move it: a variable read bound at a drop type. -/
def ctxBind (γ : Ctx2) (e : Exp) (t : Ty) : Ctx2 :=
  match e with
  | .var v => if t.isDrop then ctxKill γ v else γ
  | _ => γ

/-- Type agreement for variable reads: the binding's declared type
must equal the source's. Without it, a drop-typed buffer could be
bound at an i64 name — which shares the address (var-copies do not
move) yet is never freed and is still readable, so a later read
could observe freed storage. Real checkers reject the mismatch
outright; the fragment's checker must too. -/
def tAgree (γ : Ctx2) (e : Exp) (t : Ty) : Bool :=
  match e with
  | .var v => (γ.lookup v).map (·.1) == some t
  | _ => true

/-- The NLL statement checker. Shadowing does not occur in this
fragment: `letE` rejects re-binding a live name (the machine's
`bind` prepends a shadowing entry; the checker's single-entry model
cannot represent it). -/
def tcheck2 (γ : Ctx2) : Stmt → Option Ctx2
  | .skip => some γ
  | .letE x t e =>
      if expOk2 γ e && expLitOk e && tAgree γ e t
         && ¬γ.any (fun g => g.1 = x) then
        some ((x, t, true) :: ctxBind γ e t)
      else none
  | .assign x e =>
      -- the old value's drop glue fires BEFORE the RHS is read, so
      -- the RHS must be well-formed with x already consumed (#5).
      -- The result context DEDUPS x: the machine's bind shadows the
      -- old entries, and the checker's context keeps one entry per
      -- name (the invariant's per-name facts read the newest entry).
      if (γ.lookup x).isSome && expLitOk e
         && expOk2 (ctxKill γ x) e then
        let ty := match γ.lookup x with | some (t, _) => t | none => .i64
        if tAgree (ctxKill γ x) e ty then
          some ((x, ty, true) ::
            ctxBind (γ.filter (fun g => g.1 ≠ x)) e ty)
        else none
      else none
  | .dropS x => if γ.any (fun g => g.1 = x && g.2.2) then some (ctxKill γ x) else none
  | .seq a b => do let γ1 ← tcheck2 γ a; tcheck2 γ1 b
  | .scope b =>
      -- run the block; propagate consumption of OUTER names out of
      -- the block (moves survive scope exit); inner names vanish
      match tcheck2 γ b with
      | none => none
      | some γ' => some (γ.map (fun g =>
          match γ'.lookup g.1 with
          | some (_, c') => (g.1, g.2.1, c')
          | none => g))

def wellTyped2 (P : Stmt) : Bool := (tcheck2 [] P).isSome

/- ## The initial machine -/

/-- Buffers: address 1 is heap storage; every other address (2 in
p4's witness) defaults to static/interned (.rodata). Freed set
empty. -/
def mem0 : Mem :=
  { storage := [(1, .heap)], freed := [] }

def state0 : State := { binds := [], mem := mem0, fresh := 3, rc := [] }

/- ## The witnesses (corpus probes as programs) -/

/-- p1's shape: `let l = <fresh heap buffer>`; an inner block reads
an aggregate element into `s` (A2: shared, `s` owned); the block
exit drops `s` (frees the shared buffer); the outer exit drops `l`
(frees it again). -/
def P1 : Stmt :=
  .scope (.letE "l" .lst (.lit 1) ;; .scope (.letE "s" .str (.idx "l")))

/-- p4's shape: a literal whose storage is static/interned, moved
into `b` (A1 — which works), and `b`'s scope drop frees the static
buffer. -/
def P4 : Stmt :=
  .scope (.letE "a" .str (.lit 2) ;; .letE "b" .str (.var "a"))

/-- p5's shape: `let a = <heap buffer>`; `let b = passthrough(a)` —
a call returning the byval parameter as-is. The callee's internal
move is not propagated across the call boundary (A4: no provenance),
so `b` binds the shared buffer as owned while `a` stays owned; both
drops fire. The corpus probe's ASan report shows both frees in
main. -/
def P5 : Stmt :=
  .scope (.letE "a" .str (.lit 1) ;; .letE "b" .str (.alias "a"))

/-- The A1 control: the same shape as P4 but with HEAP storage —
memory-safe, proving the hole is A2 (+static storage), not A1 or
A3. This is the program the shipped compiler gets RIGHT (probe p4's
IR: only `b`'s drop fires). -/
def PC : Stmt :=
  .scope (.letE "a" .str (.lit 1) ;; .letE "b" .str (.var "a"))

/- ## Theorems -/

/-- Theorem 1a (p1 witness): P1 is well-typed AND its execution
under the real-free regime ends in a double free of buffer 1.
Both conjuncts are decided by direct computation over the machine. -/
theorem thm1a :
    wellTyped P1 = true ∧ exec freeReal state0 P1 = .error (.doubleFree 1) := by
  constructor <;> decide

/-- Theorem 1b (p4 witness): P4 is well-typed AND its execution
frees static storage — no rule distinguishes interned literals. -/
theorem thm1b :
    wellTyped P4 = true ∧ exec freeReal state0 P4 = .error (.freeStatic 2) := by
  constructor <;> decide

/-- Theorem 1d (p5 witness): the alias-return shape is well-typed AND
its execution ends in a double free of buffer 1 — `b`'s drop frees
it, then `a`'s drop frees it again. Both frees are in main, matching
the corpus probe's ASan report. -/
theorem thm1d :
    wellTyped P5 = true ∧ exec freeReal state0 P5 = .error (.doubleFree 1) := by
  constructor <;> decide

/-- Theorem 1c (A1 control): the same program shape over HEAP
storage through a variable move is memory-safe. A1 and A3 are
innocent; the hole is A2 (shallow reads) plus the missing static
ownership class. The witness is PC's actual final machine state:
`b` dropped (buffer 1 freed once), `a` moved (its drop suppressed),
freed set exactly [1] — no violation raised. -/
theorem thm1c : exec freeReal state0 PC =
    .ok { binds := [("b", .str, 1, .dropped), ("a", .str, 1, .moved)],
          mem := { storage := [(1, .heap)], freed := [1] },
          fresh := 3, rc := [] } := by
  decide

/- ### The NLL checker's decision matrix (all decided by computation) -/

-- The family's shapes pass the NLL checker (they are well-typed;
-- the hole is in the machine, not the types).
theorem t2_accept_family :
    wellTyped2 P1 = true ∧ wellTyped2 P4 = true ∧ wellTyped2 P5 = true ∧
    wellTyped2 PC = true := by decide

-- Use-after-move rejected: the second var-read of a moved name.
def PUAM : Stmt := .scope (.letE "a" .str (.lit 1) ;;
  .letE "b" .str (.var "a") ;; .letE "c" .str (.var "a"))
theorem t2_reject_use_after_move : wellTyped2 PUAM = false := by decide

-- Double drop rejected.
def PDD : Stmt := .scope (.letE "a" .str (.lit 1) ;;
  .dropS "a" ;; .dropS "a")
theorem t2_reject_double_drop : wellTyped2 PDD = false := by decide

-- Self-assignment rejected: the old value's drop fires before the
-- RHS is read, so `x = x` frees then reads.
def PSELF : Stmt := .scope (.letE "a" .str (.lit 1) ;; .assign "a" (.var "a"))
theorem t2_reject_self_assign : wellTyped2 PSELF = false := by decide

-- Moves propagate out of blocks: a name moved inside a block stays
-- consumed after it.
def PMOVEOUT : Stmt :=
  .scope (.letE "l" .lst (.lit 1) ;;
    .scope (.letE "m" .lst (.var "l")) ;; .letE "n" .lst (.var "l"))
theorem t2_reject_move_out_of_block : wellTyped2 PMOVEOUT = false := by decide

-- Cross-type binding rejected: `let n : i64 = x` where `x : str`
-- would alias the buffer at a name that is never freed (i64 drop
-- glue never fires) yet is still readable — the checker rejects it.
def PXTYPE : Stmt :=
  .scope (.letE "x" .str (.lit 1) ;;
    .letE "n" .i64 (.var "x") ;; .dropS "x" ;; .letE "z" .i64 (.var "n"))
theorem t2_reject_cross_type : wellTyped2 PXTYPE = false := by decide

/-- freeLeak never throws and never modifies memory: the drop site
runs, the checks pass, and NOTHING happens. -/
theorem freeLeak_ok (m : Mem) (a : Addr) : freeLeak m a = .ok m := rfl

/-- Except-bind on `ok` reduces (core Lean lacks `Except.bind_ok`;
stated at the `Bind.bind` level so it matches do-notation). -/
theorem bind_ok {ε : Type} {α β : Type} (v : α) (f : α → Except ε β) :
    (Except.ok v : Except ε α) >>= f = f v := rfl

/-- setOwn and bindVar never touch memory (ownership lives on
bindings, not on buffers). -/
theorem setOwn_mem (s : State) (v : Var) (o : Own) :
    (State.setOwn s v o).mem = s.mem := rfl

theorem bindVar_mem (s : State) (x : Var) (t : Ty) (e : Exp) (a : Addr) :
    (bindVar s x t e a).mem = s.mem := by
  cases e with
  | var v => simp only [bindVar]; split <;> rfl
  | idx v => rfl
  | lit a => rfl
  | alias v => rfl

/-- Under the leak regime the A3 sweep never violates and never
modifies memory — no empty-freed hypothesis needed, because the
sweep never calls readExp and freeLeak never throws. -/
theorem sweep_leak (s : State) (vs : List Var) :
    ∃ s', sweep freeLeak s vs = .ok s' ∧ s'.mem = s.mem := by
  induction vs generalizing s with
  | nil => exact ⟨s, rfl, rfl⟩
  | cons v rest ih =>
      unfold sweep
      split
      · next t a o =>
          split
          · rename_i hcond
            rw [freeLeak_ok]
            show ∃ s', sweep freeLeak ({ s with mem := s.mem } |>.setOwn v .dropped) rest =
                .ok s' ∧ s'.mem = s.mem
            obtain ⟨s2, h2, hm2⟩ := ih ({ s with mem := s.mem } |>.setOwn v .dropped)
            rw [setOwn_mem] at hm2
            exact ⟨s2, h2, hm2⟩
          · obtain ⟨s2, h2, hm2⟩ := ih s
            exact ⟨s2, h2, hm2⟩
      · obtain ⟨s2, h2, hm2⟩ := ih s
        exact ⟨s2, h2, hm2⟩

/-- readExp in a clean (empty freed-set) state never throws. -/
theorem readExp_leak_ok (s : State) (hf : s.mem.freed = []) (e : Exp) :
    ∃ a, readExp s e = .ok a := by
  have hf' : ∀ a, s.mem.isFreed a = false := by
    intro a; simp [Mem.isFreed, hf]
  cases e with
  | var v => simp [readExp, hf']; exact ⟨s.addrOf v, rfl⟩
  | idx v => simp [readExp, hf']; exact ⟨s.addrOf v, rfl⟩
  | lit a => simp [readExp, hf']; exact ⟨a, rfl⟩
  | alias v => simp [readExp, hf']; exact ⟨s.addrOf v, rfl⟩

/-- Theorem 2 (leak-mode masking): under the leak regime, ANY
statement sequence starting from a clean freed-set executes without
any violation, and memory is NEVER MODIFIED — no double-free, no
static-free, no use-after-free is even REACHABLE; nothing is ever
freed. Soundness is recovered by making every drop a leak; this is
the theorem's cost side (§6's degenerate repair, "soundness by
leak"). -/
theorem exec_leak_safe : ∀ (P : Stmt) (s : State), s.mem.freed = [] →
    ∃ s', exec freeLeak s P = .ok s' ∧ s'.mem = s.mem := by
  intro P
  induction P with
  | skip => intro s _; exact ⟨s, rfl, rfl⟩
  | letE x t e =>
      intro s hf
      obtain ⟨a, ha⟩ := readExp_leak_ok s hf e
      refine ⟨bindVar s x t e a, ?_, bindVar_mem s x t e a⟩
      simp only [exec, ha, bind_ok]; rfl
  | assign x e =>
      intro s hf
      match hl : s.binds.lookup x with
      | some (t, a, o) =>
          simp only [exec, hl]
          split
          · rename_i hcond
            rw [freeLeak_ok, bind_ok]
            obtain ⟨a', ha'⟩ := readExp_leak_ok { s with mem := s.mem } hf e
            rw [ha', bind_ok]
            exact ⟨bindVar { s with mem := s.mem } x t e a', rfl, bindVar_mem _ _ _ _ _⟩
          · obtain ⟨a', ha'⟩ := readExp_leak_ok s hf e
            rw [ha', bind_ok]
            exact ⟨bindVar s x t e a', rfl, bindVar_mem _ _ _ _ _⟩
      | none =>
          obtain ⟨a', ha'⟩ := readExp_leak_ok s hf e
          simp only [exec, hl]
          rw [ha', bind_ok]
          exact ⟨bindVar s x .i64 e a', rfl, bindVar_mem _ _ _ _ _⟩
  | dropS x =>
      intro s _
      cases hl : s.binds.lookup x with
      | some p =>
        obtain ⟨t, a, o⟩ := p
        simp only [exec, hl]
        split
        · rename_i hcond
          refine ⟨s.setOwn x .dropped, ?_, setOwn_mem s x .dropped⟩
          rw [freeLeak_ok, bind_ok]
          rfl
        · exact ⟨s.setOwn x .dropped, rfl, setOwn_mem s x .dropped⟩
      | none =>
        simp only [exec, hl]
        exact ⟨s, rfl, rfl⟩
  | seq a b iha ihb =>
      intro s hf
      obtain ⟨s1, h1, hm1⟩ := iha s hf
      obtain ⟨s2, h2, hm2⟩ := ihb s1 (by rw [hm1]; exact hf)
      refine ⟨s2, ?_, hm2.trans hm1⟩
      simp only [exec, h1, bind_ok]
      rw [h2]
  | scope b ih =>
      intro s hf
      obtain ⟨s1, h1, hm1⟩ := ih s hf
      obtain ⟨s2, h2, hm2⟩ := sweep_leak s1
        ((s1.binds.filter (fun e => !((s.binds.map (·.1)).contains e.1))).map (·.1))
      refine ⟨s2, ?_, hm2.trans hm1⟩
      simp only [exec, h1, bind_ok]
      rw [h2]

/-- Theorem 2, as stated in §5.3: leak-mode masking. -/
theorem thm2 : ∀ (P : Stmt) (s : State), s.mem.freed = [] →
    ∃ s', exec freeLeak s P = .ok s' ∧ s'.mem.freed = s.mem.freed :=
  fun P s hf =>
    let ⟨s', h1, h2⟩ := exec_leak_safe P s hf
    ⟨s', h1, by rw [h2]⟩

/- ## §6 repairs — one axiom strengthened per strategy

Each repair is a variant of `exec` with exactly one rule changed.
The witnesses decide, so each closure/openness claim below is a
computation over the concrete machine. -/

/-- A run is memory-safe if it completes without any violation. -/
def safeRun : Run → Bool
  | .ok _ => true
  | .error _ => false

/-- (d) drop suppression — the shipped heuristic. The syntactic rule
suppresses the auto-drop exactly when the initializer is an
IndexExpr (or deref) — p1's shape. Call-shaped initializers (p5's
alias return) and variable moves (p4) are NOT suppressed: the rule
cannot see them. A held binding is skipped by the sweep — the
shared buffer now relies entirely on the surviving owner's drop. -/
def bindSup (s : State) (x : Var) (t : Ty) (e : Exp) (a : Addr) : State :=
  match e with
  | .var v => (s.bind x t a).setOwn v .moved
  | .idx _ => (s.bind x t a).setOwn x .held
  | _ => s.bind x t a

def execD (r : Regime) (s : State) : Stmt → Run
  | .skip => pure s
  | .seq a b => do
      let s1 ← execD r s a
      execD r s1 b
  | .letE x t e => do
      let a ← readExp s e
      pure (bindSup s x t e a)
  | .assign x e => do
      match s.binds.lookup x with
      | some (t, a, o) =>
        if o == .owned && t.isDrop then
          let m ← r s.mem a
          let a' ← readExp { s with mem := m } e
          pure (bindSup { s with mem := m } x t e a')
        else
          let a' ← readExp s e
          pure (bindSup s x t e a')
      | none =>
          let a' ← readExp s e
          pure (bindSup s x .i64 e a')
  | .dropS x => do
      -- drop glue: only an owned, non-Copy binding frees
      match s.binds.lookup x with
      | some (t, a, o) =>
        if o == .owned && t.isDrop then
          let m ← r s.mem a
          pure ({ s with mem := m } |>.setOwn x .dropped)
        else
          pure (s.setOwn x .dropped)
      | none => pure s
  | .scope b => do
      let pre := (s.binds.map (·.1))
      let s1 ← execD r s b
      let inner := (s1.binds.filter (fun e => !(pre.contains e.1))).map (·.1)
      sweep r s1 inner

/-- (d) closes the p1 witness: `s`'s drop is suppressed (held), the
list frees the buffer once. -/
theorem thmD_p1 : safeRun (execD freeReal state0 P1) = true := by decide

/-- (d) leaves the p5 witness OPEN: the alias-return's initializer is
a call, not an IndexExpr — no suppression, both drops fire. This
matches the corpus: p5 crashed under the shipped heuristic alone and
required the separate narrow alias-return rule. -/
theorem thmD_p5 : execD freeReal state0 P5 = .error (.doubleFree 1) := by decide

/-- (d) leaves the p4 witness OPEN: a variable move is not an
IndexExpr — `b` owns the interned buffer and frees it. Matches the
corpus: p4 required the codegen clone fix, not the heuristic. -/
theorem thmD_p4 : execD freeReal state0 P4 = .error (.freeStatic 2) := by decide

/-- (d) does not regress the A1 control: the move still works, the
buffer frees exactly once. -/
theorem thmD_ctrl : safeRun (execD freeReal state0 PC) = true := by decide

/-- (a) loads produce loans — the NLL position. A byval aggregate
read (or an alias return: the callee received the buffer byval)
creates a LOAN on the source instead of an owned binding; the sweep
skips loans. The loan dies at the last use of the destination; drop
of the source is suppressed while the loan lives — in this
scope-disciplined fragment the loan's scope exits first, so the
source's own drop still fires (and only once). -/
def bindLoan (s : State) (x : Var) (t : Ty) (e : Exp) (a : Addr) : State :=
  match e with
  | .var v => (s.bind x t a).setOwn v .moved
  | .idx _ => (s.bind x t a).setOwn x .loan
  | .alias _ => (s.bind x t a).setOwn x .loan
  | _ => s.bind x t a

def execA (r : Regime) (s : State) : Stmt → Run
  | .skip => pure s
  | .seq a b => do
      let s1 ← execA r s a
      execA r s1 b
  | .letE x t e => do
      let a ← readExp s e
      pure (bindLoan s x t e a)
  | .assign x e => do
      match s.binds.lookup x with
      | some (t, a, o) =>
        if o == .owned && t.isDrop then
          let m ← r s.mem a
          let a' ← readExp { s with mem := m } e
          pure (bindLoan { s with mem := m } x t e a')
        else
          let a' ← readExp s e
          pure (bindLoan s x t e a')
      | none =>
          let a' ← readExp s e
          pure (bindLoan s x .i64 e a')
  | .dropS x => do
      -- drop glue: only an owned, non-Copy binding frees
      match s.binds.lookup x with
      | some (t, a, o) =>
        if o == .owned && t.isDrop then
          let m ← r s.mem a
          pure ({ s with mem := m } |>.setOwn x .dropped)
        else
          pure (s.setOwn x .dropped)
      | none => pure s
  | .scope b => do
      let pre := (s.binds.map (·.1))
      let s1 ← execA r s b
      let inner := (s1.binds.filter (fun e => !(pre.contains e.1))).map (·.1)
      sweep r s1 inner

/-- (a) closes the p1 witness: `s` borrows, the list frees once. -/
theorem thmA_p1 : safeRun (execA freeReal state0 P1) = true := by decide

/-- (a) closes the p5 witness: the alias return borrows, `a` frees
once at its own scope exit. (In the shipped compiler this shape was
closed instead by the narrow alias-return rule marking the source
moved — the borrowck sibling of the loan.) -/
theorem thmA_p5 : safeRun (execA freeReal state0 P5) = true := by decide

/-- (a) leaves the p4 witness OPEN: a variable MOVE of an interned
buffer is unaffected by loans — `b` owns and frees the static
storage. Literal construction must clone (the (b) rule or the
shipped codegen fix) to close p4. -/
theorem thmA_p4 : execA freeReal state0 P4 = .error (.freeStatic 2) := by decide

/-- (a) does not regress the A1 control. -/
theorem thmA_ctrl : safeRun (execA freeReal state0 PC) = true := by decide

/-- (b) deep-by-construction constructors — the Hylo/Val position.
By-value reads of aggregates ALLOCATE: the binding gets a fresh heap
buffer instead of the shared representation. Literal construction
clones too — this is what closes p4 (and is exactly the shipped
codegen fix: the VarDecl clone via `__nizam_str_clone`). The
allocation supply (`State.fresh`) hands out addresses; each is
registered as heap storage. -/
def allocHeap (s : State) : Addr × State :=
  let a := s.fresh
  (a, { s with fresh := s.fresh + 1,
               mem := { s.mem with storage := (a, .heap) :: s.mem.storage } })

def bindDeep (s : State) (x : Var) (t : Ty) (e : Exp) (a : Addr) : State :=
  match e with
  | .var v => if t.isDrop then (s.bind x t a).setOwn v .moved else s.bind x t a
  | _ => let (a', s') := allocHeap s; s'.bind x t a'  -- construct: clone

def execB (r : Regime) (s : State) : Stmt → Run
  | .skip => pure s
  | .seq a b => do
      let s1 ← execB r s a
      execB r s1 b
  | .letE x t e => do
      let a ← readExp s e
      pure (bindDeep s x t e a)
  | .assign x e => do
      match s.binds.lookup x with
      | some (t, a, o) =>
        if o == .owned && t.isDrop then
          let m ← r s.mem a
          let a' ← readExp { s with mem := m } e
          pure (bindDeep { s with mem := m } x t e a')
        else
          let a' ← readExp s e
          pure (bindDeep s x t e a')
      | none =>
          let a' ← readExp s e
          pure (bindDeep s x .i64 e a')
  | .dropS x => do
      -- drop glue: only an owned, non-Copy binding frees
      match s.binds.lookup x with
      | some (t, a, o) =>
        if o == .owned && t.isDrop then
          let m ← r s.mem a
          pure ({ s with mem := m } |>.setOwn x .dropped)
        else
          pure (s.setOwn x .dropped)
      | none => pure s
  | .scope b => do
      let pre := (s.binds.map (·.1))
      let s1 ← execB r s b
      let inner := (s1.binds.filter (fun e => !(pre.contains e.1))).map (·.1)
      let s2 ← sweep r s1 inner
      -- pop the block's symbol entries (the compiler's scope stack);
      -- their buffers were just dropped, the entries are dead weight
      pure ({ s2 with binds := s2.binds.filter (fun e => pre.contains e.1) })

/-- (b) closes the p1 witness: `s`'s buffer is a fresh clone, `l`
frees its own. -/
theorem thmB_p1 : safeRun (execB freeReal state0 P1) = true := by decide

/-- (b) closes the p5 witness: byval passing clones at the call
boundary — `a` and `b` never share. -/
theorem thmB_p5 : safeRun (execB freeReal state0 P5) = true := by decide

/-- (b) closes the p4 witness: literal construction clones out of
interned storage — no static buffer is ever bound, none is ever
freed. This is the shipped p4 fix (the VarDecl clone), mechanized. -/
theorem thmB_p4 : safeRun (execB freeReal state0 P4) = true := by decide

/-- (b) does not regress the A1 control: moves do not copy, the
buffer frees once. -/
theorem thmB_ctrl : safeRun (execB freeReal state0 PC) = true := by decide

/-- (c) field refcounting — fat slots. Every pointer-bearing buffer
carries an owner count: construction (including byval reads and
alias returns) increments, drop decrements, zero frees. The owner
count starts at 0 for heap buffers and 1 for interned/static ones —
the interning table holds a permanent reference, so interned
storage never reaches zero and is never freed (immortal by design;
this is the arena-guard the probe builds' stub lacked). -/
def rcDefault (s : State) (a : Addr) : Nat :=
  if s.mem.storageOf a == .heap then 0 else 1

def rcOf (s : State) (a : Addr) : Nat :=
  (s.rc.lookup a).getD (rcDefault s a)

def State.setRC (s : State) (a : Addr) (n : Nat) : State :=
  { s with rc := (a, n) :: s.rc }

def State.incRC (s : State) (a : Addr) : State := s.setRC a (rcOf s a + 1)

/-- The (c) drop interface: decrement the owner count, free at zero.
Returns the updated state; the caller marks the binding's ownership. -/
def decFreeRC (s : State) (a : Addr) : Except Viol State := do
  let n := rcOf s a
  if n <= 1 then
    let m ← freeReal s.mem a
    pure { s with mem := m, rc := (a, 0) :: s.rc }
  else
    pure (s.setRC a (n - 1))

def bindRC (s : State) (x : Var) (t : Ty) (e : Exp) (a : Addr) : State :=
  match e with
  | .var v => if t.isDrop then (s.bind x t a).setOwn v .moved else s.bind x t a
  | _ =>
    -- Construction, aggregate reads, and alias returns share the
    -- address and acquire one reference. Heap addresses have a default
    -- count of zero; static addresses start at one for the permanent
    -- interning-table reference. A variable move transfers the existing
    -- reference instead of acquiring another one.
    (s.bind x t a).incRC a

/-- Unlike repair (b), repair (c) does not clone an aggregate read. -/
theorem bindRC_idx_aliases (s : State) (x v : Var) (t : Ty) (a : Addr) :
    (bindRC s x t (.idx v) a).addrOf x = a := by
  simp [bindRC, State.bind, State.incRC, State.setRC, State.addrOf, lookupAddr]

/-- In p1's construction, the list owner and shallow-read owner share
address 1 and hold two references before either scope exit. -/
theorem thmC_p1_two_owners :
    rcOf (bindRC (bindRC state0 "l" .lst (.lit 1) 1)
      "s" .str (.idx "l") 1) 1 = 2 := by
  decide

/-- The (c) sweep: drop of an owned binding decrements; the free
fires only at zero. -/
def sweepRC (r : Regime) (s : State) : List Var → Run
  | [] => pure s
  | v :: rest =>
    match s.binds.lookup v with
    | some (t, a, o) =>
      if o == .owned && t.isDrop then
        let n := rcOf s a
        if n <= 1 then
          match r s.mem a with
          | .error e => .error e
          | .ok m => sweepRC r (({ s with mem := m } |>.setRC a 0) |>.setOwn v .dropped) rest
        else
          sweepRC r (s.setRC a (n - 1) |>.setOwn v .dropped) rest
      else
        sweepRC r (setOwn' s v) rest
    | none => sweepRC r s rest
where
  -- non-owned bindings are marked dead (their claim released) but
  -- free nothing
  setOwn' : State → Var → State := fun s v => s.setOwn v .dropped

def execC (r : Regime) (s : State) : Stmt → Run
  | .skip => pure s
  | .seq a b => do
      let s1 ← execC r s a
      execC r s1 b
  | .letE x t e => do
      let a ← readExp s e
      pure (bindRC s x t e a)
  | .assign x e => do
      match s.binds.lookup x with
      | some (t, a, o) =>
        if o == .owned && t.isDrop then
          let s' ← decFreeRC s a
          let a' ← readExp s' e
          pure (bindRC s' x t e a')
        else
          let a' ← readExp s e
          pure (bindRC s x t e a')
      | none =>
          let a' ← readExp s e
          pure (bindRC s x .i64 e a')
  | .dropS x => do
      match s.binds.lookup x with
      | some (t, a, o) =>
        if o == .owned && t.isDrop then
          let s' ← decFreeRC s a
          pure (s'.setOwn x .dropped)
        else
          pure (s.setOwn x .dropped)
      | none => pure s
  | .scope b => do
      let pre := (s.binds.map (·.1))
      let s1 ← execC r s b
      let inner := (s1.binds.filter (fun e => !(pre.contains e.1))).map (·.1)
      sweepRC r s1 inner

/-- (c) closes the p1 witness: two owners, two decrements, one free. -/
theorem thmC_p1 : safeRun (execC freeReal state0 P1) = true := by decide

/-- (c) closes the p5 witness: the alias return increments, both
drops decrement, one free. -/
theorem thmC_p5 : safeRun (execC freeReal state0 P5) = true := by decide

/-- (c) closes the p4 witness: the interned buffer's count floors at
1 (the interning table's permanent reference) and never reaches
zero — interned storage is never freed. -/
theorem thmC_p4 : safeRun (execC freeReal state0 P4) = true := by decide

/-- (c) does not regress the A1 control: the move transfers the
reference, one free. -/
theorem thmC_ctrl : safeRun (execC freeReal state0 PC) = true := by decide

/- ## Theorem 3: repair (b) is safe for ALL NLL-well-typed programs

Preservation: for any program accepted by `tcheck2` (from the empty
context) with literals in the interned range, `execB` under the
real-free regime completes without violation.

The invariant, per checker context `γ`:
- (A) every checked name is bound with its declared type, at a heap
  address in [3, fresh), owned when alive, moved-or-dropped when
  consumed, and (when alive) not yet freed;
- (B) two distinct alive bindings never share an address unless
  BOTH are base (non-drop) types — base bindings never free, so
  their sharing is harmless; a drop-typed buffer has a unique alive
  owner;
- (C) every binding (including shadowed stale entries) carries a
  heap address below the allocation supply;
- (D) every freed address is a heap address in [3, fresh) — so a
  literal read (address < 3, the interned range) can never observe
  freed storage. -/

def CtxInv (γ : Ctx2) (s : State) : Prop :=
  (∀ v t c, (v, t, c) ∈ γ →
     match s.binds.lookup v with
     | none => False
     | some (t', a, o) =>
         t' = t ∧ 3 ≤ a ∧ a < s.fresh ∧ s.mem.storageOf a = .heap ∧
         (c = true → o = .owned ∧ ¬s.mem.isFreed a) ∧
         (c = false → o = .moved ∨ o = .dropped)) ∧
  (∀ v1 t1 c1 v2 t2 c2, (v1, t1, c1) ∈ γ → (v2, t2, c2) ∈ γ →
     v1 ≠ v2 → (t1.isDrop || t2.isDrop) = true → c1 = true → c2 = true →
     s.addrOf v1 ≠ s.addrOf v2) ∧
  (∀ (b : Var × Ty × Addr × Own), b ∈ s.binds →
     3 ≤ b.2.2.1 ∧ b.2.2.1 < s.fresh ∧ s.mem.storageOf b.2.2.1 = .heap) ∧
  (∀ a, a ∈ s.mem.freed → 3 ≤ a ∧ a < s.fresh ∧ s.mem.storageOf a = .heap) ∧
  -- (E) domain: every binding has a context entry (the checker's
  -- context tracks every live symbol-table entry)
  (∀ (b : Var × Ty × Addr × Own), b ∈ s.binds → ∃ t c, (b.1, t, c) ∈ γ) ∧
  -- (F) the allocation supply starts at 3 (state0) and only grows
  3 ≤ s.fresh

/- ### State-lemma toolkit for the preservation proof -/

/-- Var equality is symmetric at the `BEq` level. -/
theorem beq_symm_var {a b : Var} (h : (a == b) = true) : (b == a) = true := by
  have he : a = b := beq_iff_eq.mp h
  subst he
  simp

theorem beq_refl_var (a : Var) : (a == a) = true := by simp

theorem beq_tran_var {a b c : Var} (h1 : (a == b) = true) (h2 : (b == c) = true) :
    (a == c) = true := by
  have e1 : a = b := beq_iff_eq.mp h1
  have e2 : b = c := beq_iff_eq.mp h2
  subst e1; subst e2
  simp

/-- The `by_cases` negative form (`¬(x = true)`) as a `= false`. -/
theorem beq_false_of_not {a b : Var} (h : ¬((a == b) = true)) : (a == b) = false := by
  cases hb : a == b with
  | true => exact absurd hb h
  | false => rfl

theorem beq_symm_false {a b : Var} (h : (a == b) = false) : (b == a) = false := by
  cases hb : b == a with
  | true => exact absurd (beq_symm_var hb) (by rw [h]; simp)
  | false => rfl

theorem beq_ne_trans {a b c : Var} (h1 : (a == b) = false) (h2 : (b == c) = true) :
    (a == c) = false := by
  cases hc : a == c with
  | true =>
      have e2 : b = c := beq_iff_eq.mp h2
      have eac : a = c := beq_iff_eq.mp hc
      have : a = b := eac.trans e2.symm
      exact absurd (beq_iff_eq.mpr this) (by rw [h1]; simp)
  | false => rfl

/-- Prepending a binding shadows same-named entries in `lookup`. -/
theorem lookup_bind (s : State) (x v : Var) (t : Ty) (a : Addr) :
    (s.bind x t a).binds.lookup v =
      if x == v then some (t, a, Own.owned) else s.binds.lookup v := by
  unfold State.bind
  cases h : x == v with
  | true =>
      have h' : (v == x) = true := beq_symm_var h
      simp only [List.lookup, h', if_pos]
  | false =>
      have h' : (v == x) = false := by
        cases hv : v == x with
        | true => exact absurd (beq_symm_var hv) (by rw [h]; simp)
        | false => rfl
      simp only [List.lookup, h', if_neg]
      rfl

/-- `setOwn` rewrites the ownership of exactly one name. -/
theorem lookup_setOwn (s : State) (v u : Var) (o : Own) :
    (s.setOwn v o).binds.lookup u =
      if u = v then
        (match s.binds.lookup u with
         | some (t, a, _) => some (t, a, o)
         | none => none)
      else s.binds.lookup u := by
  simp only [State.setOwn]
  induction s.binds with
  | nil => simp only [List.map, List.lookup]; split <;> rfl
  | cons hd tl ih =>
      rw [List.map_cons]
      by_cases hv : hd.1 = v
      · rw [if_pos hv]
        by_cases hu : hd.1 = u
        · simp only [List.lookup, beq_iff_eq.mpr hu.symm,
                    beq_iff_eq.mpr hu, if_pos (show u = v from hu.symm.trans hv)]
        · have huf' : (u == hd.1) = false := by
            cases hb : u == hd.1 with
            | true => exact absurd (beq_iff_eq.mp hb).symm hu
            | false => rfl
          have hne : ¬(u = v) := fun he => hu (hv.trans he.symm)
          simp only [huf', if_neg hne, List.lookup, huf', ih]
      · rw [if_neg hv]
        by_cases hu : hd.1 = u
        · have hne : ¬(u = v) := fun he => hv (he ▸ hu)
          simp only [List.lookup, beq_iff_eq.mpr hu.symm, if_neg hne,
                     List.lookup, beq_iff_eq.mpr hu.symm]
        · have huf' : (u == hd.1) = false := by
            cases hb : u == hd.1 with
            | true => exact absurd (beq_iff_eq.mp hb).symm hu
            | false => rfl
          have huf2 : (hd.1 == u) = false := by
            cases hb : hd.1 == u with
            | true => exact absurd (beq_iff_eq.mp hb) hu
            | false => rfl
          by_cases huv : u = v
          · simp only [List.lookup, huf2, huf', if_pos huv, ih]
          · simp only [List.lookup, huf2, huf', if_neg huv, ih]

/-- `setOwn` on another name leaves `v`'s lookup untouched. -/
theorem lookup_setOwn_ne (s : State) (v u : Var) (o : Own) (h : u ≠ v) :
    (s.setOwn u o).binds.lookup v = s.binds.lookup v := by
  rw [lookup_setOwn]
  rw [if_neg (fun he : v = u => h he.symm)]

/-- Membership: bindings added by `bind` are either the new entry or
pre-existing. -/
theorem mem_bind (s : State) (x : Var) (t : Ty) (a : Addr)
    (b : Var × Ty × Addr × Own) :
    b ∈ (s.bind x t a).binds → b = (x, t, a, Own.owned) ∨ b ∈ s.binds := by
  intro h
  simp only [State.bind, List.mem_cons] at h
  cases h with
  | inl he => exact Or.inl he
  | inr he => exact Or.inr he

/-- Membership survives `setOwn`: names and addresses are preserved
(only the ownership component changes). -/
theorem mem_setOwn_addr (s : State) (v : Var) (o : Own)
    (b : Var × Ty × Addr × Own) :
    b ∈ (s.setOwn v o).binds →
      ∃ o', (b.1, b.2.1, b.2.2.1, o') ∈ s.binds := by
  intro h
  have h1 : (s.setOwn v o).binds =
      s.binds.map (fun c => if c.1 = v then (c.1, c.2.1, c.2.2.1, o) else c) := rfl
  rw [h1, List.mem_map] at h
  obtain ⟨a, ha, hfab⟩ := h
  refine ⟨a.2.2.2, ?_⟩
  rw [← hfab]
  by_cases hv : a.1 = v
  · rw [if_pos hv]; exact ha
  · rw [if_neg hv]; exact ha

/- ### Theorem 3 toolkit II: state-geometry lemmas -/

theorem setOwn_fresh (s : State) (v : Var) (o : Own) :
    (s.setOwn v o).fresh = s.fresh := rfl

/-- `addrOf` agrees with the lookup fact supplied by the invariant. -/
theorem addrOf_eq (s : State) (v : Var) (t : Ty) (a : Addr) (o : Own)
    (h : s.binds.lookup v = some (t, a, o)) : s.addrOf v = a := by
  simp [State.addrOf, lookupAddr, h]

/-- `setOwn u o` never changes any name's address. -/
theorem lookupAddr_setOwn (s : State) (u w : Var) (o : Own) :
    lookupAddr (s.setOwn u o).binds w = lookupAddr s.binds w := by
  have h1 : (s.setOwn u o).binds =
      s.binds.map (fun b => if b.1 = u then (b.1, b.2.1, b.2.2.1, o) else b) := rfl
  rw [h1]
  induction s.binds with
  | nil => rfl
  | cons hd tl ih =>
    by_cases hv : hd.1 = u
    · rw [List.map_cons, if_pos hv]
      simp only [lookupAddr, List.lookup]
      cases hw : w == hd.1 with
      | true => rfl
      | false => exact ih
    · rw [List.map_cons, if_neg hv]
      simp only [lookupAddr, List.lookup]
      cases hw : w == hd.1 with
      | true => rfl
      | false => exact ih

theorem addrOf_setOwn (s : State) (u w : Var) (o : Own) :
    (s.setOwn u o).addrOf w = s.addrOf w :=
  lookupAddr_setOwn s u w o

/-- Freeing a heap address that is not yet freed succeeds and records
the free. -/
theorem freeReal_ok (m : Mem) (a : Addr) (hh : m.storageOf a = .heap)
    (hf : m.isFreed a = false) :
    freeReal m a = .ok (m.freeMark a) ∧ (m.freeMark a).freed = a :: m.freed := by
  constructor
  · have hns : (m.storageOf a == Storage.static) = false := by rw [hh]; rfl
    simp only [freeReal, hns, hf]
    rfl
  · rfl

/-- A variable read at a bound, un-freed address never throws. -/
theorem readExp_var_ok (s : State) (v : Var) (t : Ty) (a : Addr) (o : Own)
    (h : s.binds.lookup v = some (t, a, o)) (hf : s.mem.isFreed a = false) :
    readExp s (.var v) = .ok (s.addrOf v) := by
  simp only [readExp, addrOf_eq s v t a o h, hf]
  rfl

/-- An aggregate/alias read is the same machine step as the variable
read (A2: shared representation). -/
theorem readExp_idx_ok (s : State) (v : Var) (t : Ty) (a : Addr) (o : Own)
    (h : s.binds.lookup v = some (t, a, o)) (hf : s.mem.isFreed a = false) :
    readExp s (.idx v) = .ok (s.addrOf v) :=
  readExp_var_ok s v t a o h hf

theorem readExp_alias_ok (s : State) (v : Var) (t : Ty) (a : Addr) (o : Own)
    (h : s.binds.lookup v = some (t, a, o)) (hf : s.mem.isFreed a = false) :
    readExp s (.alias v) = .ok (s.addrOf v) :=
  readExp_var_ok s v t a o h hf

/-- A literal read in the interned range never throws: freed
addresses are all ≥ 3 (invariant clause (D)). -/
theorem readExp_lit_ok (s : State) (a : Addr) (h3 : a < 3)
    (hD : ∀ x, x ∈ s.mem.freed → 3 ≤ x) :
    readExp s (.lit a) = .ok a := by
  have hf : s.mem.isFreed a = false := by
    cases hb : s.mem.isFreed a with
    | true =>
        have hm : a ∈ s.mem.freed :=
          List.mem_of_elem_eq_true (by rw [Mem.isFreed] at hb; exact hb)
        exact absurd (hD a hm) (Nat.not_le_of_gt h3)
    | false => rfl
  simp only [readExp, hf]
  rfl

/-- `lookup v = some x` means the entry `x` (with `v` prepended) is in
the binding list. -/
theorem lookup_some_mem' : ∀ (l : Binds) (v : Var) (t : Ty) (a : Addr) (o : Own),
    l.lookup v = some (t, a, o) → (v, t, a, o) ∈ l := by
  intro l
  induction l with
  | nil => intro v t a o h; rw [List.lookup_nil] at h; exact absurd h (by simp)
  | cons hd tl ih =>
    intro v t a o h
    rw [List.mem_cons]
    simp only [List.lookup] at h
    cases hd with
    | mk n r =>
        obtain ⟨ty2, r2⟩ := r
        obtain ⟨a2, o2⟩ := r2
        by_cases hb : v == n
        · have hbt : (v == n) = true := hb
          simp only [hbt] at h
          simp at h
          obtain ⟨he1, he2, he3⟩ := h
          have hn : n = v := (beq_iff_eq.mp hbt).symm
          subst he1; subst he2; subst he3; subst hn
          exact Or.inl rfl
        · have hbf : (v == n) = false := beq_false_of_not hb
          simp only [hbf] at h
          exact Or.inr (ih v t a o h)

theorem lookup_some_mem (s : State) (v : Var) (t : Ty) (a : Addr) (o : Own)
    (h : s.binds.lookup v = some (t, a, o)) : (v, t, a, o) ∈ s.binds :=
  lookup_some_mem' s.binds v t a o h

/-- Freeing an un-freed, distinct address does not affect the freed
status of other addresses. -/
theorem isFreed_freeMark_ne (m : Mem) (a b : Addr) (h : b ≠ a)
    (hf : m.isFreed b = false) : (m.freeMark a).isFreed b = false := by
  have h1 : (b == a) = false := by
    cases hb : b == a with
    | true => exact absurd (beq_iff_eq.mp hb) h
    | false => rfl
  simp only [Mem.isFreed, Mem.freeMark, List.contains_cons, h1]
  exact hf

/- ### Theorem 3 toolkit IV: the sweep under the invariant

`swept` lists the names already consumed by earlier sweep steps; the
invariant's clause (A) is carried only for not-yet-swept names (a
swept name's ownership is `dropped`, so its alive clause is void).
Clauses (B)–(D) are address facts, preserved verbatim by the sweep. -/

theorem sweep_inv : ∀ (vs swept : List Var) (γ : Ctx2) (s : State),
    -- (A), side-condition form: unswept names only
    (∀ v t c, (v, t, c) ∈ γ → v ∉ swept →
       match s.binds.lookup v with
       | none => False
       | some (t', a, o) =>
           t' = t ∧ 3 ≤ a ∧ a < s.fresh ∧ s.mem.storageOf a = .heap ∧
           (c = true → o = .owned ∧ ¬s.mem.isFreed a) ∧
           (c = false → o = .moved ∨ o = .dropped)) →
    -- (B) over the full context (address facts: sweep-invariant)
    (∀ v1 t1 c1 v2 t2 c2, (v1, t1, c1) ∈ γ → (v2, t2, c2) ∈ γ →
       v1 ≠ v2 → (t1.isDrop || t2.isDrop) = true → c1 = true → c2 = true →
       s.addrOf v1 ≠ s.addrOf v2) →
    -- (C)
    (∀ b, b ∈ s.binds → 3 ≤ b.2.2.1 ∧ b.2.2.1 < s.fresh ∧
       s.mem.storageOf b.2.2.1 = .heap) →
    -- (D)
    (∀ a, a ∈ s.mem.freed → 3 ≤ a ∧ a < s.fresh ∧ s.mem.storageOf a = .heap) →
    -- swept names' newest entry is dropped (or absent)
    (∀ w, w ∈ swept →
       match s.binds.lookup w with
       | some (_, _, o) => o = .dropped
       | none => True) →
    -- domain: every binding has a context entry
    (∀ b, b ∈ s.binds → ∃ t c, (b.1, t, c) ∈ γ) →
    ∃ s', sweep freeReal s vs = .ok s' ∧ s'.fresh = s.fresh ∧
      (∀ v t c, (v, t, c) ∈ γ → v ∉ swept → v ∉ vs →
         match s'.binds.lookup v with
         | none => False
         | some (t', a, o) =>
             t' = t ∧ 3 ≤ a ∧ a < s'.fresh ∧ s'.mem.storageOf a = .heap ∧
             (c = true → o = .owned ∧ ¬s'.mem.isFreed a) ∧
             (c = false → o = .moved ∨ o = .dropped)) ∧
      (∀ v1 t1 c1 v2 t2 c2, (v1, t1, c1) ∈ γ → (v2, t2, c2) ∈ γ →
         v1 ≠ v2 → (t1.isDrop || t2.isDrop) = true → c1 = true → c2 = true →
         s'.addrOf v1 ≠ s'.addrOf v2) ∧
      (∀ b, b ∈ s'.binds → 3 ≤ b.2.2.1 ∧ b.2.2.1 < s'.fresh ∧
         s'.mem.storageOf b.2.2.1 = .heap) ∧
      (∀ a, a ∈ s'.mem.freed → 3 ≤ a ∧ a < s'.fresh ∧ s'.mem.storageOf a = .heap) := by
  intro vs
  induction vs with
  | nil =>
      intro swept γ s hA hB hC hD hsw hdom
      exact ⟨s, rfl, rfl,
        fun v t c hγ hw' _ => hA v t c hγ hw', hB, hC, hD⟩
  | cons v rest ih =>
      intro swept γ s hA hB hC hD hsw hdom
      unfold sweep
      cases hl : s.binds.lookup v with
      | none =>
          obtain ⟨s', h1, h2, h3, h4, h5, h6⟩ := ih swept γ s hA hB hC hD hsw hdom
          refine ⟨s', ?_, h2, ?_, h4, h5, h6⟩
          · exact h1
          · intro w t c hγ hw' hnv
            exact h3 w t c hγ hw'
              (fun hmem => hnv (List.mem_cons.mpr (Or.inr hmem)))
      | some p =>
          obtain ⟨t, a, o⟩ := p
          simp only [hl]
          by_cases hc1 : o = .owned
          · by_cases hc2 : t.isDrop
            · -- the drop fires
              have hcond : (o = .owned && t.isDrop) = true := by
                rw [hc1, hc2]; simp
              rw [if_pos hcond]
              -- the swept name was never swept before (its entry is owned)
              have hvns : v ∉ swept := by
                intro hmem
                have h1 := hsw v hmem
                simp only [hl] at h1
                simp [h1] at hc1
              -- the swept name's invariant facts
              have hdomv : (v, t, a, o) ∈ s.binds := lookup_some_mem s v t a o hl
              obtain ⟨t₀, c₀, hγv⟩ := hdom (v, t, a, o) hdomv
              have hvA := hA v t₀ c₀ hγv hvns
              simp only [hl] at hvA
              obtain ⟨hvt, hv2, hv3, hv4, hv5, hv6⟩ := hvA
              have hc0 : c₀ = true := by
                cases hc₀ : c₀ with
                | true => rfl
                | false =>
                    rcases hv6 hc₀ with h | h
                    · rw [h] at hc1; simp at hc1
                    · rw [h] at hc1; simp at hc1
              have hnf : ¬(s.mem.isFreed a = true) := (hv5 hc0).2
              have hnotfreed : s.mem.isFreed a = false := by
                cases hb : s.mem.isFreed a with
                | true => exact absurd hb hnf
                | false => rfl
              -- the free succeeds; the state afterwards
              obtain ⟨hfr_ok, hfr_freed⟩ := freeReal_ok s.mem a hv4 hnotfreed
              simp only [hfr_ok]
              -- s1's geometry (binds/fresh/mem)
              have hfresh1 : ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).fresh =
                  s.fresh := setOwn_fresh _ _ _
              have hmem1 : ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).mem =
                  s.mem.freeMark a := rfl
              have hlk1 : ∀ w : Var, w ≠ v →
                  ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).binds.lookup w =
                    s.binds.lookup w := by
                intro w hw
                have h0 := lookup_setOwn_ne ({ s with mem := s.mem.freeMark a }) w v
                  .dropped (Ne.symm hw)
                simp only [h0]
              have haddr1 : ∀ w : Var,
                  ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).addrOf w = s.addrOf w :=
                fun w => lookupAddr_setOwn { s with mem := s.mem.freeMark a } v w .dropped
              -- recursive hypotheses
              have hA1 : ∀ w tw cw, (w, tw, cw) ∈ γ → w ∉ v :: swept →
                  match ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).binds.lookup w with
                  | none => False
                  | some (t', a', o') =>
                      t' = tw ∧ 3 ≤ a' ∧
                      a' < ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).fresh ∧
                      ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).mem.storageOf a' = .heap ∧
                      (cw = true → o' = .owned ∧
                        ¬({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).mem.isFreed a') ∧
                      (cw = false → o' = .moved ∨ o' = .dropped) := by
                intro w tw cw hγ hw'
                have hwv : w ≠ v := by
                  intro he; exact hw' (he ▸ List.mem_cons_self ..)
                have hws : w ∉ swept := fun hmem => hw' (List.mem_cons_of_mem v hmem)
                have hf := hA w tw cw hγ hws
                split at hf
                · exact hf.elim
                · rename_i tw' aw ow' hx
                  rw [hlk1 w hwv, hx]
                  refine ⟨hf.1, hf.2.1, ?_, ?_, ?_, hf.2.2.2.2.2⟩
                  · rw [hfresh1]; exact hf.2.2.1
                  · rw [hmem1]; exact hf.2.2.2.1
                  · intro hcw
                    obtain ⟨ho, hnf'⟩ := hf.2.2.2.2.1 hcw
                    refine ⟨ho, ?_⟩
                    -- w's address differs from the freed one (clause (B))
                    have hne : aw ≠ a := by
                      intro he
                      have hbw := hB v t₀ c₀ w tw cw hγv hγ (fun he' => hwv he'.symm)
                        (by rw [← hvt, hc2]; rfl) hc0 hcw
                      rw [addrOf_eq s v t a o hl, addrOf_eq s w tw' aw ow' hx] at hbw
                      exact hbw he.symm
                    rw [hmem1,
                      isFreed_freeMark_ne s.mem a aw hne (by
                        cases hb : s.mem.isFreed aw with
                        | true => exact absurd hb hnf'
                        | false => rfl)]
                    simp
              have hB1 : ∀ v1 t1 c1 v2 t2 c2, (v1, t1, c1) ∈ γ → (v2, t2, c2) ∈ γ →
                  v1 ≠ v2 → (t1.isDrop || t2.isDrop) = true → c1 = true → c2 = true →
                  ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).addrOf v1 ≠
                    ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).addrOf v2 := by
                intro v1 t1 c1 v2 t2 c2 h1' h2' h3' h4' h5' h6'
                have := hB v1 t1 c1 v2 t2 c2 h1' h2' h3' h4' h5' h6'
                rw [← haddr1 v1, ← haddr1 v2] at this
                exact this
              have hC1 : ∀ b : Var × Ty × Addr × Own,
                  b ∈ ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).binds →
                  3 ≤ b.2.2.1 ∧
                  b.2.2.1 < ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).fresh ∧
                  ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).mem.storageOf b.2.2.1 = .heap := by
                intro b hb
                obtain ⟨o', hmem'⟩ :=
                  mem_setOwn_addr { s with mem := s.mem.freeMark a } v .dropped b hb
                have := hC (b.1, b.2.1, b.2.2.1, o') hmem'
                exact ⟨this.1, by rw [hfresh1]; exact this.2.1,
                  by rw [hmem1]; exact this.2.2⟩
              have hD1 : ∀ a' : Addr,
                  a' ∈ ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).mem.freed →
                  3 ≤ a' ∧
                  a' < ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).fresh ∧
                  ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).mem.storageOf a' = .heap := by
                intro a' hain
                rw [hmem1, hfr_freed, List.mem_cons] at hain
                rcases hain with he | hmem'
                · rw [he]
                  exact ⟨hv2, by rw [hfresh1]; exact hv3, hv4⟩
                · obtain ⟨r1, r2, r3⟩ := hD a' hmem'
                  exact ⟨r1, by rw [hfresh1]; exact r2, r3⟩
              have hsw1 : ∀ w : Var, w ∈ v :: swept →
                  match ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).binds.lookup w with
                  | some (_, _, o') => o' = .dropped
                  | none => True := by
                intro w hwin
                rcases List.mem_cons.mp hwin with he | hmem'
                · subst he
                  have hlkv : ({ s with mem := s.mem.freeMark a } |>.setOwn w .dropped).binds.lookup w =
                      some (t, a, .dropped) := by
                    have h0 := lookup_setOwn ({ s with mem := s.mem.freeMark a }) w w .dropped
                    rw [h0, if_pos rfl, hl]
                  rw [hlkv]
                · rw [hlk1 w (fun he' => hvns (he' ▸ hmem'))]
                  exact hsw w hmem'
              have hdom1 : ∀ b : Var × Ty × Addr × Own,
                  b ∈ ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped).binds →
                  ∃ t' c', (b.1, t', c') ∈ γ := by
                intro b hb
                obtain ⟨o', hmem'⟩ :=
                  mem_setOwn_addr { s with mem := s.mem.freeMark a } v .dropped b hb
                exact hdom (b.1, b.2.1, b.2.2.1, o') hmem'
              -- the recursive sweep
              obtain ⟨s2, hok, hfresh2, hA2, hB2, hC2, hD2⟩ :=
                ih (v :: swept) γ ({ s with mem := s.mem.freeMark a } |>.setOwn v .dropped)
                  hA1 hB1 hC1 hD1 hsw1 hdom1
              refine ⟨s2, hok, ?_, ?_, hB2, hC2, hD2⟩
              · rw [hfresh2, hfresh1]
              · intro w tw cw hγ hw' hnv
                have hwr : w ∉ rest := fun hmem =>
                  hnv (List.mem_cons.mpr (Or.inr hmem))
                have hw's : w ∉ v :: swept := by
                  intro hmem
                  rcases List.mem_cons.mp hmem with he | hmem2
                  · exact hnv (List.mem_cons.mpr (Or.inl he))
                  · exact hw' hmem2
                exact hA2 w tw cw hγ hw's hwr
            · -- owned but Copy type: no drop fires
              have hcond : ¬((decide (o = Own.owned) && t.isDrop) = true) := fun hc =>
                hc2 ((Bool.and_eq_true _ _).mp hc).2
              rw [if_neg hcond]
              obtain ⟨s', h1, h2, h3, h4, h5, h6⟩ := ih swept γ s hA hB hC hD hsw hdom
              refine ⟨s', h1, h2, ?_, h4, h5, h6⟩
              intro w t c hγ hw' hnv
              exact h3 w t c hγ hw' (fun hmem => hnv (List.mem_cons.mpr (Or.inr hmem)))
          · -- moved/dropped/held/loan: no drop fires
            have hcond : ¬((decide (o = Own.owned) && t.isDrop) = true) := fun hc =>
              hc1 (of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).1)
            rw [if_neg hcond]
            obtain ⟨s', h1, h2, h3, h4, h5, h6⟩ := ih swept γ s hA hB hC hD hsw hdom
            refine ⟨s', h1, h2, ?_, h4, h5, h6⟩
            intro w t c hγ hw' hnv
            exact h3 w t c hγ hw' (fun hmem => hnv (List.mem_cons.mpr (Or.inr hmem)))

theorem bind_fresh (s : State) (x : Var) (t : Ty) (a : Addr) :
    (s.bind x t a).fresh = s.fresh := rfl

theorem bind_mem (s : State) (x : Var) (t : Ty) (a : Addr) :
    (s.bind x t a).mem = s.mem := rfl

theorem allocHeap_addr (s : State) : (allocHeap s).1 = s.fresh := rfl

theorem allocHeap_fresh (s : State) : (allocHeap s).2.fresh = s.fresh + 1 := rfl

theorem allocHeap_heap (s : State) :
    (allocHeap s).2.mem.storageOf (s.fresh) = .heap := by
  simp [allocHeap, Mem.storageOf, List.lookup]

theorem allocHeap_storageOf_ne (s : State) (a : Addr) (h : a ≠ s.fresh) :
    (allocHeap s).2.mem.storageOf a = s.mem.storageOf a := by
  have h' : (a == s.fresh) = false := by
    cases hb : a == s.fresh with
    | true => exact absurd (beq_iff_eq.mp hb) h
    | false => rfl
  simp [allocHeap, Mem.storageOf, List.lookup, h']

theorem allocHeap_freed (s : State) :
    (allocHeap s).2.mem.freed = s.mem.freed := rfl

theorem allocHeap_binds (s : State) :
    (allocHeap s).2.binds = s.binds := rfl

/- ### Theorem 3 toolkit V: checker contexts (Batch D)

Type/name discipline of the checker's result contexts. -/

/-- At most one type per name (the checker's contexts are
single-entry per name). -/
def SglEntry (γ : Ctx2) : Prop :=
  ∀ v t₁ c₁ t₂ c₂, (v, t₁, c₁) ∈ γ → (v, t₂, c₂) ∈ γ → t₁ = t₂

theorem ctxLookup_mem' : ∀ (γ : Ctx2) (v : Var) (t : Ty) (c : Bool),
    γ.lookup v = some (t, c) → (v, t, c) ∈ γ := by
  intro γ
  induction γ with
  | nil => intro v t c h; rw [List.lookup_nil] at h; exact absurd h (by simp)
  | cons hd tl ih =>
      intro v t c h
      rw [List.mem_cons]
      simp only [List.lookup] at h
      cases hd with
      | mk n r =>
          obtain ⟨t2, c2⟩ := r
          by_cases hb : v == n
          · have hbt : (v == n) = true := hb
            simp only [hbt] at h
            simp at h
            obtain ⟨he1, he2⟩ := h
            have hn : n = v := (beq_iff_eq.mp hbt).symm
            subst he1; subst he2; subst hn
            exact Or.inl rfl
          · have hbf : (v == n) = false := beq_false_of_not hb
            simp only [hbf] at h
            exact Or.inr (ih v t c h)

theorem ctxLookup_mem (γ : Ctx2) (v : Var) (t : Ty) (c : Bool)
    (h : γ.lookup v = some (t, c)) : (v, t, c) ∈ γ :=
  ctxLookup_mem' γ v t c h

/-- `ctxBind` entries come from `γ` with name and type intact. -/
theorem ctxBind_mem (γ : Ctx2) (e : Exp) (τ : Ty) (v : Var) (t : Ty) (c : Bool)
    (h : (v, t, c) ∈ ctxBind γ e τ) : ∃ c₀, (v, t, c₀) ∈ γ := by
  cases e with
  | var u =>
      by_cases hd : τ.isDrop = true
      · -- ctxKill path: the map preserves names and types
        have h1 : ctxBind γ (.var u) τ = ctxKill γ u := by
          simp only [ctxBind, hd]; rfl
        rw [h1] at h
        have h2 : ctxKill γ u =
            γ.map (fun g => if g.1 = u then (g.1, g.2.1, false) else g) := rfl
        rw [h2, List.mem_map] at h
        obtain ⟨g, hg, hfab⟩ := h
        by_cases hu : g.1 = u
        · rw [if_pos hu] at hfab
          have e1 : g.1 = v := congrArg Prod.fst hfab
          have e2 : g.2.1 = t := congrArg Prod.fst (congrArg Prod.snd hfab)
          refine ⟨g.2.2, ?_⟩
          rw [← e1, ← e2]
          exact hg
        · rw [if_neg hu] at hfab
          exact ⟨c, by rw [← hfab]; exact hg⟩
      · have h1 : ctxBind γ (.var u) τ = γ := by
          simp only [ctxBind, hd]; rfl
        rw [h1] at h
        exact ⟨c, h⟩
  | _ => exact ⟨c, h⟩

/-- `ctxBind` covers `γ`: every entry survives (possibly killed). -/
theorem ctxBind_covers (γ : Ctx2) (e : Exp) (τ : Ty) (v : Var) (t : Ty) (c : Bool)
    (h : (v, t, c) ∈ γ) : (v, t, c) ∈ ctxBind γ e τ ∨ (v, t, false) ∈ ctxBind γ e τ := by
  cases e with
  | var u =>
      by_cases hd : τ.isDrop = true
      · have h1 : ctxBind γ (.var u) τ = ctxKill γ u := by
          simp only [ctxBind, hd]; rfl
        have h2 : ctxKill γ u =
            γ.map (fun g => if g.1 = u then (g.1, g.2.1, false) else g) := rfl
        by_cases hu : v = u
        · refine Or.inr ?_
          rw [h1, h2, List.mem_map]
          exact ⟨(v, t, c), h, by rw [if_pos hu]⟩
        · refine Or.inl ?_
          rw [h1, h2, List.mem_map]
          exact ⟨(v, t, c), h, by rw [if_neg hu]⟩
      · have h1 : ctxBind γ (.var u) τ = γ := by
          simp only [ctxBind, hd]; rfl
        rw [h1]
        exact Or.inl h
  | _ => exact Or.inl h

/-- A context map that preserves names and types cannot hide
entries. -/
theorem ctxMap_mem (γ : Ctx2) (f : Var × Ty × Bool → Var × Ty × Bool)
    (hf : ∀ g, (f g).1 = g.1 ∧ (f g).2.1 = g.2.1)
    (v : Var) (t : Ty) (c : Bool) (h : (v, t, c) ∈ γ.map f) :
    ∃ c₀, (v, t, c₀) ∈ γ := by
  rw [List.mem_map] at h
  obtain ⟨g, hg, hfab⟩ := h
  have e1 : (f g).1 = v := congrArg Prod.fst hfab
  have e2 : (f g).2.1 = t := congrArg Prod.fst (congrArg Prod.snd hfab)
  have h1' : g.1 = v := (hf g).1.symm.trans e1
  have h2' : g.2.1 = t := (hf g).2.symm.trans e2
  refine ⟨g.2.2, ?_⟩
  rw [← h1', ← h2']
  exact hg

/-- ...and cannot introduce names or types. -/
theorem ctxMap_sgl (γ : Ctx2) (f : Var × Ty × Bool → Var × Ty × Bool)    (hf : ∀ g, (f g).1 = g.1 ∧ (f g).2.1 = g.2.1)
    (hsg : SglEntry γ) : SglEntry (γ.map f) := by
  intro v t1 c1 t2 c2 h1 h2
  obtain ⟨c₁₀, hm1⟩ := ctxMap_mem γ f hf v t1 c1 h1
  obtain ⟨c₂₀, hm2⟩ := ctxMap_mem γ f hf v t2 c2 h2
  exact hsg v t1 c₁₀ t2 c₂₀ hm1 hm2

/-- ...and covers `γ`: every entry reappears (with a fresh flag). -/
theorem ctxMap_covers (γ : Ctx2) (f : Var × Ty × Bool → Var × Ty × Bool)
    (hf : ∀ g, (f g).1 = g.1 ∧ (f g).2.1 = g.2.1)
    (v : Var) (t : Ty) (c : Bool) (h : (v, t, c) ∈ γ) :
    ∃ c₀, (v, t, c₀) ∈ γ.map f := by
  have hfg : f (v, t, c) = ((f (v, t, c)).1, (f (v, t, c)).2.1, (f (v, t, c)).2.2) := rfl
  refine ⟨(f (v, t, c)).2.2, List.mem_map.mpr ⟨(v, t, c), h, ?_⟩⟩
  rw [hfg, (hf (v, t, c)).1, (hf (v, t, c)).2]

/-- The checker preserves the single-entry discipline. -/
theorem tcheck2_sgl : ∀ (P : Stmt) (γ γ'' : Ctx2), tcheck2 γ P = some γ'' →
    SglEntry γ → SglEntry γ'' := by
  intro P
  induction P with
  | skip =>
      intro γ γ'' h hsg
      simp only [tcheck2] at h
      injection h with hγ'
      rw [← hγ']
      exact hsg
  | letE x τ e =>
      intro γ γ'' h hsg
      simp only [tcheck2] at h
      split at h
      · rename_i heq
        injection h with hγ'
        rw [← hγ']
        -- the guard excludes rebinding x
        have hgx : γ.any (fun g => g.1 = x) = false := by
          cases hb : γ.any (fun g => g.1 = x) with
          | true => rw [hb] at heq; simp at heq
          | false => rfl
        intro v t1 c1 t2 c2 h1 h2
        rw [List.mem_cons] at h1 h2
        rcases h1 with he1 | hm1 <;> rcases h2 with he2 | hm2
        · exact congrArg (fun p : Var × Ty × Bool => p.2.1) he1 |>.trans
            (congrArg (fun p : Var × Ty × Bool => p.2.1) he2).symm
        · exfalso
          have hvx : v = x := congrArg Prod.fst he1
          obtain ⟨c₀, hmem⟩ := ctxBind_mem γ e τ v t2 c2 hm2
          have : γ.any (fun g => g.1 = x) = true :=
            List.any_eq_true.mpr ⟨(v, t2, c₀), hmem, decide_eq_true hvx⟩
          rw [this] at hgx
          exact absurd hgx (by simp)
        · exfalso
          have hvx : v = x := congrArg Prod.fst he2
          obtain ⟨c₀, hmem⟩ := ctxBind_mem γ e τ v t1 c1 hm1
          have : γ.any (fun g => g.1 = x) = true :=
            List.any_eq_true.mpr ⟨(v, t1, c₀), hmem, decide_eq_true hvx⟩
          rw [this] at hgx
          exact absurd hgx (by simp)
        · obtain ⟨c₁₀, hm1'⟩ := ctxBind_mem γ e τ v t1 c1 hm1
          obtain ⟨c₂₀, hm2'⟩ := ctxBind_mem γ e τ v t2 c2 hm2
          exact hsg v t1 c₁₀ t2 c₂₀ hm1' hm2'
      · exact absurd h (by simp)
  | assign x e =>
      intro γ γ'' h hsg
      simp only [tcheck2] at h
      cases hlk : γ.lookup x with
      | none =>
          simp only [hlk, Option.isSome_none] at h
          have hc : ¬((false && expLitOk e && expOk2 (ctxKill γ x) e) = true) := by simp
          rw [if_neg hc] at h
          exact absurd h (by simp)
      | some p =>
          obtain ⟨ty, cty⟩ := p
          simp only [hlk, Bool.true_and] at h
          split at h
          · rename_i hc1
            split at h
            · rename_i hc2
              injection h with hγ'
              rw [← hγ']
              intro v t1 c1 t2 c2 h1 h2
              rw [List.mem_cons] at h1 h2
              rcases h1 with he1 | hm1 <;> rcases h2 with he2 | hm2
              · exact congrArg (fun p : Var × Ty × Bool => p.2.1) he1 |>.trans
                  (congrArg (fun p : Var × Ty × Bool => p.2.1) he2).symm
              · exfalso
                obtain ⟨c₀, hmem⟩ :=
                  ctxBind_mem (γ.filter (fun g => g.1 ≠ x)) e ty v t2 c2 hm2
                rw [List.mem_filter] at hmem
                exact of_decide_eq_true hmem.2 (congrArg Prod.fst he1)
              · exfalso
                obtain ⟨c₀, hmem⟩ :=
                  ctxBind_mem (γ.filter (fun g => g.1 ≠ x)) e ty v t1 c1 hm1
                rw [List.mem_filter] at hmem
                exact of_decide_eq_true hmem.2 (congrArg Prod.fst he2)
              · obtain ⟨c₁₀, hm1'⟩ :=
                  ctxBind_mem (γ.filter (fun g => g.1 ≠ x)) e ty v t1 c1 hm1
                obtain ⟨c₂₀, hm2'⟩ :=
                  ctxBind_mem (γ.filter (fun g => g.1 ≠ x)) e ty v t2 c2 hm2
                rw [List.mem_filter] at hm1' hm2'
                exact hsg v t1 c₁₀ t2 c₂₀ hm1'.1 hm2'.1
            · exact absurd h (by simp)
          · exact absurd h (by simp)
  | dropS x =>
      intro γ γ'' h hsg
      simp only [tcheck2] at h
      split at h
      · injection h with hγ'
        rw [← hγ']
        exact ctxMap_sgl γ (fun g => if g.1 = x then (g.1, g.2.1, false) else g)
          (by
            intro g
            by_cases hg : g.1 = x
            · rw [if_pos hg]; exact ⟨rfl, rfl⟩
            · rw [if_neg hg]; exact ⟨rfl, rfl⟩) hsg
      · exact absurd h (by simp)
  | seq a b ih1 ih2 =>
      intro γ γ'' h hsg
      simp only [tcheck2] at h
      cases h1 : tcheck2 γ a with
      | none => rw [h1] at h; exact absurd h (by simp)
      | some γ1 =>
          rw [h1] at h
          have h2 : tcheck2 γ1 b = some γ'' := h
          exact ih2 γ1 γ'' h2 (ih1 γ γ1 h1 hsg)
  | scope b =>
      intro γ γ'' h hsg
      simp only [tcheck2] at h
      split at h
      · exact absurd h (by simp)
      · rename_i γ' _
        injection h with hγ'
        rw [← hγ']
        exact ctxMap_sgl γ
          (fun g => match γ'.lookup g.1 with
            | some (_, c') => (g.1, g.2.1, c')
            | none => g)
          (by
            intro g
            cases hl : γ'.lookup g.1 with
            | none => exact ⟨rfl, rfl⟩
            | some q => obtain ⟨_, c'⟩ := q; simp only [hl]; trivial) hsg

/-- Membership and type survive the checker: an entry of the input
context reappears in the result context with the same name and type
(flags may change). -/
theorem tcheck2_mem_type : ∀ (P : Stmt) (γ γ'' : Ctx2), tcheck2 γ P = some γ'' →
    SglEntry γ → ∀ v t c, (v, t, c) ∈ γ → ∃ c'', (v, t, c'') ∈ γ'' := by
  intro P
  induction P with
  | skip =>
      intro γ γ'' h _ v t c hmem
      simp only [tcheck2] at h
      injection h with hγ'
      rw [← hγ']
      exact ⟨c, hmem⟩
  | letE x τ e =>
      intro γ γ'' h hsg v t c hmem
      simp only [tcheck2] at h
      split at h
      · rename_i heq
        injection h with hγ'
        rw [← hγ']
        -- the guard excludes rebinding x
        have hgx : γ.any (fun g => g.1 = x) = false := by
          cases hb : γ.any (fun g => g.1 = x) with
          | true => rw [hb] at heq; simp at heq
          | false => rfl
        by_cases hvx : v = x
        · exfalso
          have : γ.any (fun g => g.1 = x) = true :=
            List.any_eq_true.mpr ⟨(v, t, c), hmem, decide_eq_true hvx⟩
          rw [this] at hgx
          exact absurd hgx (by simp)
        · rcases ctxBind_covers γ e τ v t c hmem with hcov | hcov
          · exact ⟨c, by rw [List.mem_cons]; exact Or.inr hcov⟩
          · exact ⟨false, by rw [List.mem_cons]; exact Or.inr hcov⟩
      · exact absurd h (by simp)
  | assign x e =>
      intro γ γ'' h hsg v t c hmem
      simp only [tcheck2] at h
      cases hlk : γ.lookup x with
      | none =>
          simp only [hlk, Option.isSome_none] at h
          have hc : ¬((false && expLitOk e && expOk2 (ctxKill γ x) e) = true) := by simp
          rw [if_neg hc] at h
          exact absurd h (by simp)
      | some p =>
          obtain ⟨ty, cty⟩ := p
          simp only [hlk] at h
          split at h
          · rename_i hc1
            split at h
            · rename_i hc2
              injection h with hγ'
              rw [← hγ']
              by_cases hvx : v = x
              · -- t = ty by single-entry discipline
                have hmemty : (x, ty, cty) ∈ γ := ctxLookup_mem γ x ty cty hlk
                have hmem' : (x, t, c) ∈ γ := by rw [← hvx]; exact hmem
                have hte : t = ty := hsg x t c ty cty hmem' hmemty
                refine ⟨true, ?_⟩
                rw [List.mem_cons]
                exact Or.inl (by rw [hvx, hte])
              · rcases ctxBind_covers (γ.filter (fun g => g.1 ≠ x)) e ty v t c
                  (by rw [List.mem_filter]; exact ⟨hmem, by simp [hvx]⟩) with hcov | hcov
                · exact ⟨c, by rw [List.mem_cons]; exact Or.inr hcov⟩
                · exact ⟨false, by rw [List.mem_cons]; exact Or.inr hcov⟩
            · exact absurd h (by simp)
          · exact absurd h (by simp)
  | dropS x =>
      intro γ γ'' h _ v t c hmem
      simp only [tcheck2] at h
      split at h
      · injection h with hγ'
        rw [← hγ']
        exact ctxMap_covers γ (fun g => if g.1 = x then (g.1, g.2.1, false) else g)
          (by
            intro g
            by_cases hg : g.1 = x
            · rw [if_pos hg]; exact ⟨rfl, rfl⟩
            · rw [if_neg hg]; exact ⟨rfl, rfl⟩) v t c hmem
      · exact absurd h (by simp)
  | seq a b ih1 ih2 =>
      intro γ γ'' h hsg v t c hmem
      simp only [tcheck2] at h
      cases h1 : tcheck2 γ a with
      | none => rw [h1] at h; exact absurd h (by simp)
      | some γ1 =>
          rw [h1] at h
          have h2 : tcheck2 γ1 b = some γ'' := h
          obtain ⟨c₁, hm1⟩ := ih1 γ γ1 h1 hsg v t c hmem
          exact ih2 γ1 γ'' h2 (tcheck2_sgl a γ γ1 h1 hsg) v t c₁ hm1
  | scope b ih =>
      intro γ γ'' h hsg v t c hmem
      simp only [tcheck2] at h
      split at h
      · exact absurd h (by simp)
      · rename_i γ' _
        injection h with hγ'
        rw [← hγ']
        exact ctxMap_covers γ
          (fun g => match γ'.lookup g.1 with
            | some (_, c') => (g.1, g.2.1, c')
            | none => g)
          (by
            intro g
            cases hl : γ'.lookup g.1 with
            | none => exact ⟨rfl, rfl⟩
            | some q => obtain ⟨_, c'⟩ := q; simp only [hl]; trivial) v t c hmem

/-- Filtering a binding list by name membership keeps every entry of
an in-list name (in order), so lookups of in-list names are
unchanged. -/
theorem filter_contains_lookup (l : Binds) (pre : List Var) (v : Var)
    (hv : pre.contains v = true) :
    (l.filter (fun e => pre.contains e.1)).lookup v = l.lookup v := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.filter_cons, List.lookup]
      cases he : v == hd.1 with
      | true =>
          have hkeq : hd.1 = v := (beq_iff_eq.mp he).symm
          have hcp : pre.contains hd.1 = true := by
            rw [hkeq]; exact hv
          rw [if_pos hcp]
          simp only [List.lookup, he]
      | false =>
          split
          · simp only [List.lookup, he]; exact ih
          · exact ih

/-- The sweep only rewrites ownership: every binding of the swept
state comes from the original one (same name, type, address). -/
theorem sweep_binds_names : ∀ (vs : List Var) (s s' : State),
    sweep freeReal s vs = .ok s' → ∀ b, b ∈ s'.binds →
    ∃ o, (b.1, b.2.1, b.2.2.1, o) ∈ s.binds := by
  intro vs
  induction vs with
  | nil =>
      intro s s' h b hb
      have heq : (Except.ok s : Except Viol State) = Except.ok s' := h
      injection heq with he2
      subst he2
      exact ⟨b.2.2.2, hb⟩
  | cons v rest ih =>
      intro s s' h b hb
      unfold sweep at h
      cases hl : s.binds.lookup v with
      | none =>
          simp only [hl] at h
          exact ih s s' h b hb
      | some p =>
          obtain ⟨t, a, o⟩ := p
          simp only [hl] at h
          by_cases hd : (decide (o = .owned) && t.isDrop) = true
          · rw [if_pos hd] at h
            cases hf : freeReal s.mem a with
            | error e => rw [hf] at h; exact absurd h (by simp)
            | ok m =>
                simp only [hf] at h
                obtain ⟨o', hb'⟩ := ih ({ s with mem := m } |>.setOwn v .dropped)
                  s' h b hb
                have hb'' := mem_setOwn_addr s v .dropped (b.1, b.2.1, b.2.2.1, o') hb'
                exact hb''
          · rw [if_neg hd] at h
            exact ih s s' h b hb

/-- Type stability: the checker never changes a name's type. -/
theorem tcheck2_type_stable (P : Stmt) (γ γ'' : Ctx2) (h : tcheck2 γ P = some γ'')
    (hsg : SglEntry γ) (v : Var) (t t' : Ty) (c c' : Bool)
    (h1 : (v, t, c) ∈ γ) (h2 : (v, t', c') ∈ γ'') : t = t' := by
  obtain ⟨c'', hm⟩ := tcheck2_mem_type P γ γ'' h hsg v t c h1
  exact tcheck2_sgl P γ γ'' h hsg v t c'' t' c' hm h2

/- ### Theorem 3, Batch E: unfolding lemmas and fact extractors -/

theorem execB_seq (r : Regime) (s : State) (a b : Stmt) :
    execB r s (.seq a b) = (execB r s a).bind (fun s1 => execB r s1 b) := rfl

theorem execB_letE (r : Regime) (s : State) (x : Var) (t : Ty) (e : Exp) :
    execB r s (.letE x t e) =
      (readExp s e).bind (fun a => pure (bindDeep s x t e a)) := rfl

theorem execB_dropS (r : Regime) (s : State) (x : Var) :
    execB r s (.dropS x) =
      (match s.binds.lookup x with
       | some (t, a, o) =>
           if (o == .owned && t.isDrop) = true then
             (r s.mem a).bind (fun m => pure ({ s with mem := m } |>.setOwn x .dropped))
           else pure (s.setOwn x .dropped)
       | none => pure s) := rfl

/-- `readExp` on each expression shape, with the check exposed. -/
theorem readExp_var_ok' (s : State) (v : Var) :
    readExp s (.var v) =
      if s.mem.isFreed (s.addrOf v) = true then .error (.useFreed (s.addrOf v))
      else .ok (s.addrOf v) := rfl

theorem readExp_idx_ok' (s : State) (v : Var) :
    readExp s (.idx v) =
      if s.mem.isFreed (s.addrOf v) = true then .error (.useFreed (s.addrOf v))
      else .ok (s.addrOf v) := rfl

theorem readExp_lit_ok' (s : State) (n : Addr) :
    readExp s (.lit n) =
      if s.mem.isFreed n = true then .error (.useFreed n) else .ok n := rfl

theorem readExp_alias_ok' (s : State) (v : Var) :
    readExp s (.alias v) =
      if s.mem.isFreed (s.addrOf v) = true then .error (.useFreed (s.addrOf v))
      else .ok (s.addrOf v) := rfl

/-- Clause (A) as an existential: an entry of the context gives a
live, heap, in-range binding. -/
theorem ctxInv_A (γ : Ctx2) (s : State) (hinv : CtxInv γ s) (v : Var) (t : Ty) (c : Bool)
    (hm : (v, t, c) ∈ γ) :
    ∃ a o, s.binds.lookup v = some (t, a, o) ∧ 3 ≤ a ∧ a < s.fresh ∧
      s.mem.storageOf a = .heap ∧
      (c = true → o = .owned ∧ ¬s.mem.isFreed a) ∧
      (c = false → o = .moved ∨ o = .dropped) := by
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hinv
  have hA' := hA v t c hm
  cases hl : s.binds.lookup v with
  | none =>
      simp only [hl] at hA'
  | some q =>
      obtain ⟨t', a, o⟩ := q
      simp only [hl] at hA'
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hA'
      exact ⟨a, o, by rw [e1], e2, e3, e4, e5, e6⟩

/-- `expOk2` on a variable read: the name is alive in the context. -/
theorem expOk2_var_mem (γ : Ctx2) (v : Var)
    (h : expOk2 γ (.var v) = true) : ∃ t, (v, t, true) ∈ γ := by
  simp only [expOk2, List.any_eq_true] at h
  obtain ⟨g, hg, hpg⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpg
  obtain ⟨he, ha⟩ := hpg
  exact ⟨g.2.1, by rw [← he, ← ha]; exact hg⟩

/-- `expOk2` on an aggregate read: the name is alive with list type. -/
theorem expOk2_idx_mem (γ : Ctx2) (v : Var)
    (h : expOk2 γ (.idx v) = true) : ∃ t, (v, t, true) ∈ γ ∧ t = .lst := by
  simp only [expOk2, List.any_eq_true] at h
  obtain ⟨g, hg, hpg⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpg
  have he : g.1 = v := hpg.1.1
  have ha : g.2.2 = true := hpg.1.2
  have ht : g.2.1 = .lst := hpg.2
  refine ⟨g.2.1, by rw [← he, ← ha]; exact hg, ht⟩

/-- `expOk2` on an alias read: the name is alive with drop type. -/
theorem expOk2_alias_mem (γ : Ctx2) (v : Var)
    (h : expOk2 γ (.alias v) = true) : ∃ t, (v, t, true) ∈ γ ∧ t.isDrop = true := by
  simp only [expOk2, List.any_eq_true] at h
  obtain ⟨g, hg, hpg⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpg
  have he : g.1 = v := hpg.1.1
  have ha : g.2.2 = true := hpg.1.2
  have ht : g.2.1.isDrop = true := hpg.2
  refine ⟨g.2.1, by rw [← he, ← ha]; exact hg, ht⟩

/-- The `letE` guard's freshness: x is not in γ. -/
theorem guard_fresh (γ : Ctx2) (x : Var)
    (h : decide ¬(List.any γ fun g => decide (g.1 = x)) = true) :
    ¬(∃ t c, (x, t, c) ∈ γ) := by
  rw [decide_eq_true_eq] at h
  intro he
  obtain ⟨t, c, hm⟩ := he
  exact h (List.any_eq_true.mpr ⟨(x, t, c), hm, decide_eq_true rfl⟩)

/-- Literal addresses never collide with the freed set: freed
addresses are ≥ 3 (clause (D)), literals are < 3 (`expLitOk`). -/
theorem lit_not_freed (s : State) (n : Addr) (hn : n < 3)
    (hD : ∀ a, a ∈ s.mem.freed → 3 ≤ a) : ¬s.mem.isFreed n := by
  intro hf
  have hmem : n ∈ s.mem.freed := List.mem_of_elem_eq_true hf
  have h3 := hD n hmem
  exact absurd hn (Nat.not_lt.mpr h3)

/-- Derived `BEq` on `Own` agrees with `decide` of equality. -/
theorem own_beq_dec (o : Own) : (o == .owned) = decide (o = .owned) := by
  cases o <;> rfl

/-- `ctxKill` kills every entry of the target name. -/
theorem ctxKill_dead (γ : Ctx2) (v : Var) (t : Ty) (c : Bool)
    (h : (v, t, c) ∈ ctxKill γ v) : c = false := by
  have h2 : ctxKill γ v =
      γ.map (fun g => if g.1 = v then (g.1, g.2.1, false) else g) := rfl
  rw [h2, List.mem_map] at h
  obtain ⟨g, hg, hfab⟩ := h
  by_cases hg1 : g.1 = v
  · rw [if_pos hg1] at hfab
    have := congrArg (fun p : Var × Ty × Bool => p.2.2) hfab
    exact this.symm
  · rw [if_neg hg1] at hfab
    have : g.1 = v := congrArg Prod.fst hfab
    exact absurd this hg1

/-- `ctxKill` preserves the entries of every other name verbatim. -/
theorem ctxKill_mem_ne (γ : Ctx2) (w v : Var) (t : Ty) (c : Bool)
    (h : (w, t, c) ∈ ctxKill γ v) (hw : w ≠ v) : (w, t, c) ∈ γ := by
  have h2 : ctxKill γ v =
      γ.map (fun g => if g.1 = v then (g.1, g.2.1, false) else g) := rfl
  rw [h2, List.mem_map] at h
  obtain ⟨g, hg, hfab⟩ := h
  by_cases hgne : g.1 = v
  · rw [if_pos hgne] at hfab
    have hgw : g.1 = w := congrArg Prod.fst hfab
    exact absurd (hgw.symm.trans hgne) hw
  · rw [if_neg hgne] at hfab
    rw [← hfab]
    exact hg

/-- Names other than the killed one keep their context entry. -/
theorem ctxKill_intro_ne (γ : Ctx2) (x w : Var) (t : Ty) (c : Bool)
    (h : (w, t, c) ∈ γ) (hw : w ≠ x) : (w, t, c) ∈ ctxKill γ x := by
  have h2 : ctxKill γ x =
      γ.map (fun g => if g.1 = x then (g.1, g.2.1, false) else g) := rfl
  rw [h2, List.mem_map]
  refine ⟨(w, t, c), h, ?_⟩
  rw [if_neg hw]

/-- A rejected name (checker: `¬γ.any (g.1 = x)`) has no context
entry. -/
theorem any_name_false_ne (γ : Ctx2) (x v : Var) (t : Ty) (c : Bool)
    (h : γ.any (fun g => g.1 = x) = false) (hm : (v, t, c) ∈ γ) : v ≠ x := by
  intro he
  have hany : γ.any (fun g => g.1 = x) = true := by
    rw [List.any_eq_true]
    refine ⟨(v, t, c), hm, ?_⟩
    simp only [decide_eq_true_eq]
    exact he
  rw [hany] at h
  exact absurd h (by simp)

/-- Derived `BEq` on `Ty` agrees with equality. -/
theorem ty_beq_eq : ∀ (t1 t2 : Ty), (t1 == t2) = true → t1 = t2 := by
  intro t1 t2 h
  cases t1 <;> cases t2 <;> first | rfl | exact absurd h (by decide)

/-- `tAgree` on a variable read: the newest entry's type is the bind
type. -/
theorem tAgree_var_mem (γ : Ctx2) (v : Var) (t : Ty)
    (h : tAgree γ (.var v) t = true) : ∃ c, (v, t, c) ∈ γ := by
  simp only [tAgree] at h
  cases hl : γ.lookup v with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some q =>
      obtain ⟨t', c⟩ := q
      rw [hl] at h
      simp only [Option.map_some] at h
      have h2 : (t' == t) = true := h
      have ht : t' = t := ty_beq_eq t' t h2
      exact ⟨c, ht ▸ ctxLookup_mem γ v t' c hl⟩

/-- An entry of `x` itself in `ctxKill γ x` comes from an entry of
`x` in `γ` with the same type. -/
theorem ctxKill_self_type (γ : Ctx2) (x : Var) (t : Ty) (c : Bool)
    (h : (x, t, c) ∈ ctxKill γ x) : ∃ c', (x, t, c') ∈ γ := by
  have h2 : ctxKill γ x =
      γ.map (fun g => if g.1 = x then (g.1, g.2.1, false) else g) := rfl
  rw [h2, List.mem_map] at h
  obtain ⟨g, hg, hfab⟩ := h
  by_cases hgx : g.1 = x
  · rw [if_pos hgx] at hfab
    have h1 : g.1 = x := congrArg Prod.fst hfab
    have h2' : g.2.1 = t := congrArg (fun p : Var × Ty × Bool => p.2.1) hfab
    exact ⟨g.2.2, by rw [← h1, ← h2']; exact hg⟩
  · rw [if_neg hgx] at hfab
    have h1 : g.1 = x := congrArg Prod.fst hfab
    exact absurd h1 hgx

/-- Invariant transfer for the drop of `x`: the target name's
newest entry is dropped, other names' lookups are untouched, and
the caller supplies the freed-set bookkeeping per entry. -/
theorem inv_drop_core (γ : Ctx2) (s : State) (hinv : CtxInv γ s) (x : Var) (tx : Ty)
    (hx : (x, tx, true) ∈ γ) (a₀ : Addr) (o₀ : Own)
    (hlk : s.binds.lookup x = some (tx, a₀, o₀))
    (s' : State)
    (hs' : ∀ u, u ≠ x → s'.binds.lookup u = s.binds.lookup u)
    (hlx : s'.binds.lookup x = some (tx, a₀, .dropped))
    (hfr : s'.fresh = s.fresh)
    (hst : ∀ b, s'.mem.storageOf b = s.mem.storageOf b)
    (hbin : ∀ b, b ∈ s'.binds → ∃ o', (b.1, b.2.1, b.2.2.1, o') ∈ s.binds)
    (hfd : ∀ u t c, (u, t, c) ∈ γ → u ≠ x → c = true → ¬s'.mem.isFreed (s.addrOf u))
    (hDall : ∀ a₁, a₁ ∈ s'.mem.freed → 3 ≤ a₁ ∧ a₁ < s'.fresh ∧
      s'.mem.storageOf a₁ = .heap) :
    CtxInv (ctxKill γ x) s' := by
  have hinv0 := hinv
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hinv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v t c hmem
    obtain ⟨ax, ox, hlkA, h3ax, hltax, hhpx, hlivex, hdeadx⟩ :=
      ctxInv_A γ s hinv0 x tx true hx
    have haeq : a₀ = ax := by
      have he : some (tx, a₀, o₀) = some (tx, ax, ox) := hlk.symm.trans hlkA
      injection he with htup
      exact congrArg (fun p : Ty × Addr × Own => p.2.1) htup
    by_cases hvx : v = x
    · rw [hvx] at hmem
      obtain ⟨c', hgx⟩ := ctxKill_self_type γ x t c hmem
      have hdc : c = false := ctxKill_dead γ x t c hmem
      subst hdc
      obtain ⟨atk, otk, hlkT, h3at, hltat, hhpax, _, _⟩ :=
        ctxInv_A γ s hinv0 x t c' hgx
      have het : tx = t := by
        have he2 : some (t, atk, otk) = some (tx, a₀, o₀) := hlkT.symm.trans hlk
        injection he2 with htup2
        exact (congrArg Prod.fst htup2).symm
      rw [hvx]
      simp only [hlx]
      rw [het, haeq]
      refine ⟨rfl, h3ax, ?_, ?_, by simp, fun _ => Or.inr trivial⟩
      · rw [hfr]; exact hltax
      · rw [hst ax]; exact hhpx
    · have hgu' : (v, t, c) ∈ γ := ctxKill_mem_ne γ v x t c hmem hvx
      obtain ⟨au, ou, hlu, h3u, hltu, hhpu, hliveu, hdeadu⟩ :=
        ctxInv_A γ s hinv0 v t c hgu'
      have hvau : s.addrOf v = au := addrOf_eq s v t au ou hlu
      rw [hs' v hvx, hlu]
      refine ⟨rfl, h3u, ?_, ?_, ?_, hdeadu⟩
      · rw [hfr]; exact hltu
      · rw [hst au]; exact hhpu
      · intro hc
        obtain ⟨h1, h2⟩ := hliveu hc
        have hf' := hfd v t c hgu' hvx hc
        rw [hvau] at hf'
        exact ⟨h1, hf'⟩
  · intro v1 t1 c1 v2 t2 c2 h1 h2 hne hd1 hc1 hc2
    have h1x : v1 ≠ x := by
      intro h
      rw [h] at h1
      exact absurd (ctxKill_dead γ x t1 c1 h1) (by rw [hc1]; simp)
    have h2x : v2 ≠ x := by
      intro h
      rw [h] at h2
      exact absurd (ctxKill_dead γ x t2 c2 h2) (by rw [hc2]; simp)
    have e1 : s'.addrOf v1 = s.addrOf v1 := by
      simp only [State.addrOf, lookupAddr]
      rw [hs' v1 h1x]
    have e2 : s'.addrOf v2 = s.addrOf v2 := by
      simp only [State.addrOf, lookupAddr]
      rw [hs' v2 h2x]
    rw [e1, e2]
    have g1 : (v1, t1, c1) ∈ γ := ctxKill_mem_ne γ v1 x t1 c1 h1 h1x
    have g2 : (v2, t2, c2) ∈ γ := ctxKill_mem_ne γ v2 x t2 c2 h2 h2x
    exact hB v1 t1 c1 v2 t2 c2 g1 g2 hne hd1 hc1 hc2
  · intro b hb
    obtain ⟨o₀, horig⟩ := hbin b hb
    obtain ⟨h3b, hltb, hhp2⟩ := hC _ horig
    exact ⟨h3b, by rw [hfr]; exact hltb, by rw [hst b.2.2.1]; exact hhp2⟩
  · exact hDall
  · intro b hb
    obtain ⟨o₀, horig⟩ := hbin b hb
    obtain ⟨t, c, hgb⟩ := hE _ horig
    obtain ⟨c₀, hfin⟩ :=
      ctxMap_covers γ (fun g => if g.1 = x then (g.1, g.2.1, false) else g)
      (by
        intro g
        by_cases hg : g.1 = x
        · rw [if_pos hg]; exact ⟨rfl, rfl⟩
        · rw [if_neg hg]; exact ⟨rfl, rfl⟩) b.1 t c hgb
    exact ⟨t, c₀, hfin⟩
  · rw [hfr]; exact hF

/- ### Theorem 3, Batch E: bind transfer

`bindDeep` has three shapes: a variable read at a drop type moves
the source (`setOwn v .moved`); a variable read at a base type
shares the source's address; every other read (aggregate, literal,
alias return) allocates a fresh clone. One transfer lemma per
shape. -/

/-- Type stability of the checker context: two entries of the same
name carry the same type (both read the machine's newest binding). -/
theorem inv_sgl (γ : Ctx2) (s : State) (hinv : CtxInv γ s) :
    ∀ (u : Var) (t1 : Ty) (c1 : Bool) (t2 : Ty) (c2 : Bool),
      (u, t1, c1) ∈ γ → (u, t2, c2) ∈ γ → t1 = t2 := by
  obtain ⟨hA, _, _, _, _, _⟩ := hinv
  intro u t1 c1 t2 c2 m1 m2
  have g1 := hA u t1 c1 m1
  have g2 := hA u t2 c2 m2
  cases hl : s.binds.lookup u with
  | none => simp only [hl] at g1
  | some q =>
      obtain ⟨t1', a1, o1⟩ := q
      simp only [hl] at g1 g2
      obtain ⟨e1, _, _, _, _⟩ := g1
      obtain ⟨e2, _, _, _, _⟩ := g2
      exact e1.symm.trans e2

/-- `bind` conses the new name, so every other name's address is
unchanged. -/
theorem addrOf_bind_ne (s : State) (x w : Var) (t : Ty) (a : Addr) (hw : w ≠ x) :
    (s.bind x t a).addrOf w = s.addrOf w := by
  have hxf : (x == w) = false :=
    beq_false_of_not (fun he => hw (beq_iff_eq.mp he).symm)
  simp only [State.addrOf, lookupAddr, lookup_bind, hxf]
  rfl

/-- `bind` conses the new name, so every other name's lookup is
unchanged. -/
theorem lookup_bind_other (s : State) (x w : Var) (t : Ty) (a : Addr) (hw : w ≠ x) :
    (s.bind x t a).binds.lookup w = s.binds.lookup w := by
  unfold State.bind
  have h' : (w == x) = false :=
    beq_false_of_not (fun he => hw (beq_iff_eq.mp he))
  simp only [List.lookup, h']

/-- Membership transfers along name equality (both occurrences
rewritten together). -/
theorem ctxKill_mem_of_eq (γ : Ctx2) (v u : Var) (t : Ty) (c : Bool)
    (h : (u, t, c) ∈ ctxKill γ v) (huv : u = v) : (v, t, c) ∈ ctxKill γ v := by
  subst huv
  exact h

/-- Every entry of `v` lands in `ctxKill γ v` (killed). -/
theorem ctxKill_self_intro (γ : Ctx2) (v : Var) (t : Ty) (c : Bool)
    (h : (v, t, c) ∈ γ) : (v, t, false) ∈ ctxKill γ v := by
  have h2 : ctxKill γ v =
      γ.map (fun g => if g.1 = v then (g.1, g.2.1, false) else g) := rfl
  rw [h2, List.mem_map]
  refine ⟨(v, t, c), h, ?_⟩
  rw [if_pos rfl]

/-- Transfer (share shape): a variable read at a BASE bind type.
The machine shares the source's address (`bindDeep` neither moves
nor clones); the checker keeps the source's entries alive. -/
theorem inv_letE_var_share (γ : Ctx2) (s : State) (x v : Var) (t tv : Ty)
    (hnd : t.isDrop = false)
    (htv : tv.isDrop = false)
    (hxf : ¬(∃ t' c, (x, t', c) ∈ γ))
    (hmem : (v, tv, true) ∈ γ)
    (hinv : CtxInv γ s) :
    CtxInv ((x, t, true) :: γ) (s.bind x t (s.addrOf v)) := by
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hinv
  have hinv' : CtxInv γ s := ⟨hA, hB, hC, hD, hE, hF⟩
  have hv := hA v tv true hmem
  cases hl : s.binds.lookup v with
  | none => simp only [hl] at hv
  | some q =>
      obtain ⟨t', av, o⟩ := q
      simp only [hl] at hv
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hv
      have hov : o = .owned := (e5 trivial).1
      have hfn : ¬(s.mem.isFreed av) = true := by
        cases hnf : s.mem.isFreed av with
        | true => exact absurd hnf (e5 trivial).2
        | false => simp
      have hav : s.addrOf v = av := addrOf_eq s v t' av o hl
      have hxe : (x == x) = true := beq_self_eq_true x
      rw [hav]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- (A)
        intro w tw cw hwm
        rcases List.mem_cons.mp hwm with h5 | hm'
        · rw [Prod.mk.injEq, Prod.mk.injEq] at h5
          obtain ⟨hwa, htb, hcb⟩ := h5
          rw [hwa, htb]
          simp only [lookup_bind, hxe]
          exact ⟨rfl, e2, e3, e4, fun _ => ⟨rfl, hfn⟩,
            fun h5b => absurd (hcb.symm.trans h5b) (by simp)⟩
        · have hwx : w ≠ x := by
            intro he
            have hx2 : (x, tw, cw) ∈ γ := by rw [← he]; exact hm'
            exact hxf ⟨tw, cw, hx2⟩
          rw [lookup_bind s x w t av,
            beq_false_of_not (fun hbe : (x == w) = true => hwx (beq_iff_eq.mp hbe).symm)]
          exact hA w tw cw hm'
      · -- (B)
        intro w1 t1 c1 w2 t2 c2 hm1 hm2 hne hd hc1 hc2
        rcases List.mem_cons.mp hm1 with h51 | hm1'
        · rw [Prod.mk.injEq, Prod.mk.injEq] at h51
          obtain ⟨hwa, htb, hcb⟩ := h51
          rw [hwa]
          rcases List.mem_cons.mp hm2 with h52 | hm2'
          · rw [Prod.mk.injEq, Prod.mk.injEq] at h52
            obtain ⟨hwb, htb2, hcb2⟩ := h52
            rw [hwb] at hne
            exact absurd hwa hne
          · have hwx2 : w2 ≠ x := by
              intro he
              have hx2 : (x, t2, c2) ∈ γ := by rw [← he]; exact hm2'
              exact hxf ⟨t2, c2, hx2⟩
            have hwv : w2 ≠ v := by
              intro he
              have hv2 : (v, t2, c2) ∈ γ := by rw [← he]; exact hm2'
              have hsg := inv_sgl γ s hinv' v t2 c2 tv true hv2 hmem
              have hd3 := hd
              rw [hsg, htv, htb, hnd] at hd3
              exact absurd hd3 (by simp)
            have ha1 : (s.bind x t av).addrOf x = av := by
              simp only [State.addrOf, lookupAddr, lookup_bind, hxe]
              rfl
            rw [ha1, addrOf_bind_ne s x w2 t av hwx2, ← hav]
            exact hB v tv true w2 t2 c2 hmem hm2'
              (fun hhe => hwv hhe.symm)
              (by rw [htb] at hd; rw [hnd] at hd;
                  simp only [Bool.false_or] at hd;
                  rw [htv, Bool.false_or]; exact hd) rfl hc2
        · rcases List.mem_cons.mp hm2 with h52 | hm2'
          · rw [Prod.mk.injEq, Prod.mk.injEq] at h52
            obtain ⟨hwb, htb2, hcb2⟩ := h52
            rw [hwb]
            have hwx1 : w1 ≠ x := by
              intro he
              have hx1 : (x, t1, c1) ∈ γ := by rw [← he]; exact hm1'
              exact hxf ⟨t1, c1, hx1⟩
            have hwv : w1 ≠ v := by
              intro he
              have hv1 : (v, t1, c1) ∈ γ := by rw [← he]; exact hm1'
              have hsg := inv_sgl γ s hinv' v t1 c1 tv true hv1 hmem
              have hd3 := hd
              rw [hsg, htb2, hnd, htv] at hd3
              exact absurd hd3 (by simp)
            have ha1 : (s.bind x t av).addrOf x = av := by
              simp only [State.addrOf, lookupAddr, lookup_bind, hxe]
              rfl
            rw [addrOf_bind_ne s x w1 t av hwx1, ha1, ← hav]
            have hdrop : (t1.isDrop || tv.isDrop) = true := by
              rw [htb2] at hd
              rw [hnd] at hd
              simp only [Bool.or_false] at hd
              rw [htv, Bool.or_false]
              exact hd
            exact hB w1 t1 c1 v tv true hm1' hmem hwv hdrop hc1 rfl
          · have hwx1 : w1 ≠ x := by
              intro he
              have hx1 : (x, t1, c1) ∈ γ := by rw [← he]; exact hm1'
              exact hxf ⟨t1, c1, hx1⟩
            have hwx2 : w2 ≠ x := by
              intro he
              have hx2 : (x, t2, c2) ∈ γ := by rw [← he]; exact hm2'
              exact hxf ⟨t2, c2, hx2⟩
            rw [addrOf_bind_ne s x w1 t av hwx1, addrOf_bind_ne s x w2 t av hwx2]
            exact hB w1 t1 c1 w2 t2 c2 hm1' hm2' hne hd hc1 hc2
      · -- (C)
        intro b hbm
        rcases mem_bind s x t av b hbm with hb | hm'
        · subst hb
          exact ⟨e2, e3, e4⟩
        · obtain ⟨h31, h32, h33⟩ := hC b hm'
          exact ⟨h31, h32, h33⟩
      · -- (D)
        intro a' hfa'
        exact hD a' hfa'
      · -- (E)
        intro b hbm
        rcases mem_bind s x t av b hbm with hb | hm'
        · subst hb
          refine ⟨t, true, ?_⟩
          simp
        · obtain ⟨t', c', hme⟩ := hE b hm'
          refine ⟨t', c', ?_⟩
          simp [hme]
      · -- (F)
        exact hF

/- Transfer (move shape): a variable read at a DROP bind type. The
machine moves the source (`setOwn v .moved`); the checker kills the
source's entries (`ctxKill`). -/

theorem inv_letE_var_move (γ : Ctx2) (s : State) (x v : Var) (t tv : Ty)
    (hnd : t.isDrop = true)
    (hte : t = tv)
    (hxf : ¬(∃ t' c, (x, t', c) ∈ γ))
    (hmem : (v, tv, true) ∈ γ)
    (hinv : CtxInv γ s) :
    CtxInv ((x, t, true) :: ctxKill γ v) ((s.bind x t (s.addrOf v)).setOwn v .moved) := by
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hinv
  have hinv' : CtxInv γ s := ⟨hA, hB, hC, hD, hE, hF⟩
  have hv := hA v tv true hmem
  cases hl : s.binds.lookup v with
  | none => simp only [hl] at hv
  | some q =>
      obtain ⟨t', av, o⟩ := q
      simp only [hl] at hv
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hv
      have hov : o = .owned := (e5 trivial).1
      have hfn : ¬(s.mem.isFreed av) = true := by
        cases hnf : s.mem.isFreed av with
        | true => exact absurd hnf (e5 trivial).2
        | false => simp
      have hav : s.addrOf v = av := addrOf_eq s v t' av o hl
      have hxe : (x == x) = true := beq_self_eq_true x
      have hxv : x ≠ v := by
        intro he
        exact hxf ⟨tv, true, by rw [he]; exact hmem⟩
      rw [hav]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- (A)
        intro w tw cw hwm
        rcases List.mem_cons.mp hwm with h5 | hm'
        · -- w = x: the bound entry (kept owned: x ≠ v)
          rw [Prod.mk.injEq, Prod.mk.injEq] at h5
          obtain ⟨hwa, htb, hcb⟩ := h5
          rw [hwa, htb, lookup_setOwn (s.bind x t av) v x .moved,
            if_neg hxv,
            lookup_bind s x x t av, hxe]
          exact ⟨rfl, e2, e3, e4, fun _ => ⟨rfl, hfn⟩,
            fun h5b => absurd (hcb.symm.trans h5b) (by simp)⟩
        · by_cases hwv : w = v
          · -- w = v: killed by the move
            have hm'v : (v, tw, cw) ∈ ctxKill γ v := by
              have key : ∀ (u : Var), (u, tw, cw) ∈ ctxKill γ v →
                  u = v → (v, tw, cw) ∈ ctxKill γ v := by
                intro u hu huv
                subst huv
                exact hu
              exact key w hm' hwv
            have hcd : cw = false := ctxKill_dead γ v tw cw hm'v
            obtain ⟨c2', hvg⟩ := ctxKill_self_type γ v tw cw hm'v
            have hsgtw := inv_sgl γ s hinv' v tw c2' tv true hvg hmem
            rw [hwv, lookup_setOwn (s.bind x t av) v v .moved, if_pos rfl,
              lookup_bind s x v t av,
              beq_false_of_not (fun hbe : (x == v) = true => hxv (beq_iff_eq.mp hbe)),
              hl]
            exact ⟨e1.trans hsgtw.symm, e2, e3, e4,
              fun h5b => by rw [hcd] at h5b; exact absurd h5b (by simp),
              fun _ => Or.inl rfl⟩
          · -- w ≠ v: entry survives verbatim
            have hwg : (w, tw, cw) ∈ γ := ctxKill_mem_ne γ w v tw cw hm' hwv
            have hwx : w ≠ x := by
              intro he
              have hx2 : (x, tw, cw) ∈ γ := by rw [← he]; exact hwg
              exact hxf ⟨tw, cw, hx2⟩
            rw [lookup_setOwn (s.bind x t av) v w .moved, if_neg hwv,
              lookup_bind s x w t av,
              beq_false_of_not (fun hbe : (x == w) = true => hwx (beq_iff_eq.mp hbe).symm)]
            exact hA w tw cw hwg
      · -- (B)
        intro w1 t1 c1 w2 t2 c2 hm1 hm2 hne hd hc1 hc2
        rcases List.mem_cons.mp hm1 with h51 | hm1'
        · rw [Prod.mk.injEq, Prod.mk.injEq] at h51
          obtain ⟨hwa, htb, hcb⟩ := h51
          rw [hwa]
          rcases List.mem_cons.mp hm2 with h52 | hm2'
          · rw [Prod.mk.injEq, Prod.mk.injEq] at h52
            obtain ⟨hwb, htb2, hcb2⟩ := h52
            rw [hwb] at hne
            exact absurd hwa hne
          · have hw2d : w2 ≠ v := by
              intro he
              have hcd2 : c2 = false :=
                ctxKill_dead γ v t2 c2 (ctxKill_mem_of_eq γ v w2 t2 c2 hm2' he)
              rw [hcd2] at hc2
              exact absurd hc2 (by simp)
            have hw2g : (w2, t2, c2) ∈ γ := ctxKill_mem_ne γ w2 v t2 c2 hm2' hw2d
            have hwx2 : w2 ≠ x := by
              intro he2
              have hx2 : (x, t2, c2) ∈ γ := by rw [← he2]; exact hw2g
              exact hxf ⟨t2, c2, hx2⟩
            have ha1 : ((s.bind x t av).setOwn v .moved).addrOf x = av := by
              rw [addrOf_setOwn]
              simp only [State.addrOf, lookupAddr, lookup_bind, hxe]
              rfl
            rw [ha1, addrOf_setOwn (s.bind x t av) v w2 .moved,
              addrOf_bind_ne s x w2 t av hwx2, ← hav]
            exact hB v tv true w2 t2 c2 hmem hw2g (fun hhe => hw2d hhe.symm)
              (by rw [htb, hte] at hd; exact hd) rfl hc2
        · rcases List.mem_cons.mp hm2 with h52 | hm2'
          · rw [Prod.mk.injEq, Prod.mk.injEq] at h52
            obtain ⟨hwb, htb2, hcb2⟩ := h52
            rw [hwb]
            have hw1d : w1 ≠ v := by
              intro he
              have hcd1 : c1 = false :=
                ctxKill_dead γ v t1 c1 (ctxKill_mem_of_eq γ v w1 t1 c1 hm1' he)
              rw [hcd1] at hc1
              exact absurd hc1 (by simp)
            have hw1g : (w1, t1, c1) ∈ γ := ctxKill_mem_ne γ w1 v t1 c1 hm1' hw1d
            have hwx1 : w1 ≠ x := by
              intro he1
              have hx1 : (x, t1, c1) ∈ γ := by rw [← he1]; exact hw1g
              exact hxf ⟨t1, c1, hx1⟩
            have ha1 : ((s.bind x t av).setOwn v .moved).addrOf x = av := by
              rw [addrOf_setOwn]
              simp only [State.addrOf, lookupAddr, lookup_bind, hxe]
              rfl
            rw [addrOf_setOwn (s.bind x t av) v w1 .moved,
              addrOf_bind_ne s x w1 t av hwx1, ha1, ← hav]
            exact hB w1 t1 c1 v tv true hw1g hmem hw1d
              (by rw [htb2, hte] at hd; exact hd) hc1 rfl
          · have hw1d : w1 ≠ v := by
              intro he
              have hcd1 : c1 = false :=
                ctxKill_dead γ v t1 c1 (ctxKill_mem_of_eq γ v w1 t1 c1 hm1' he)
              rw [hcd1] at hc1
              exact absurd hc1 (by simp)
            have hw1g : (w1, t1, c1) ∈ γ := ctxKill_mem_ne γ w1 v t1 c1 hm1' hw1d
            have hwx1 : w1 ≠ x := by
              intro he1
              have hx1 : (x, t1, c1) ∈ γ := by rw [← he1]; exact hw1g
              exact hxf ⟨t1, c1, hx1⟩
            have hw2d : w2 ≠ v := by
              intro he
              have hcd2 : c2 = false :=
                ctxKill_dead γ v t2 c2 (ctxKill_mem_of_eq γ v w2 t2 c2 hm2' he)
              rw [hcd2] at hc2
              exact absurd hc2 (by simp)
            have hw2g : (w2, t2, c2) ∈ γ := ctxKill_mem_ne γ w2 v t2 c2 hm2' hw2d
            have hwx2 : w2 ≠ x := by
              intro he2
              have hx2 : (x, t2, c2) ∈ γ := by rw [← he2]; exact hw2g
              exact hxf ⟨t2, c2, hx2⟩
            rw [addrOf_setOwn (s.bind x t av) v w1 .moved,
              addrOf_bind_ne s x w1 t av hwx1,
              addrOf_setOwn (s.bind x t av) v w2 .moved,
              addrOf_bind_ne s x w2 t av hwx2]
            exact hB w1 t1 c1 w2 t2 c2 hw1g hw2g hne hd hc1 hc2
      · -- (C)
        intro b hbm
        obtain ⟨o', h1⟩ := mem_setOwn_addr (s.bind x t av) v .moved b hbm
        rcases mem_bind s x t av (b.1, b.2.1, b.2.2.1, o') h1 with hb | hm'
        · rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hb
          obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
          rw [hb3]
          exact ⟨e2, e3, e4⟩
        · obtain ⟨h31, h32, h33⟩ := hC (b.1, b.2.1, b.2.2.1, o') hm'
          exact ⟨h31, h32, h33⟩
      · -- (D)
        intro a' hfa'
        exact hD a' hfa'
      · -- (E)
        intro b hbm
        obtain ⟨o', h1⟩ := mem_setOwn_addr (s.bind x t av) v .moved b hbm
        rcases mem_bind s x t av (b.1, b.2.1, b.2.2.1, o') h1 with hb | hm'
        · rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hb
          obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
          rw [hb1]
          refine ⟨t, true, ?_⟩
          simp
        · obtain ⟨t', c', hme⟩ := hE (b.1, b.2.1, b.2.2.1, o') hm'
          by_cases hbv : b.1 = v
          · refine ⟨t', false, ?_⟩
            have hm'v : (v, t', c') ∈ γ := by rw [← hbv]; exact hme
            rw [hbv, List.mem_cons]
            exact Or.inr (ctxKill_self_intro γ v t' c' hm'v)
          · refine ⟨t', c', ?_⟩
            rw [List.mem_cons]
            exact Or.inr (ctxKill_intro_ne γ v b.1 t' c' hme hbv)
      · -- (F)
        exact hF

/-- `allocHeap` never changes a name's address. -/
theorem addrOf_allocHeap (s : State) (w : Var) :
    (allocHeap s).2.addrOf w = s.addrOf w := by
  simp only [State.addrOf, lookupAddr, allocHeap_binds]

/-- Transfer (clone shape): a non-variable read (aggregate element,
literal, alias return). The machine allocates a fresh clone and
binds it; the checker's context is unchanged apart from the new
name. -/

theorem inv_letE_clone (γ : Ctx2) (s : State) (x : Var) (t : Ty)
    (hxf : ¬(∃ t' c, (x, t', c) ∈ γ))
    (hinv : CtxInv γ s) :
    CtxInv ((x, t, true) :: γ) ((allocHeap s).2.bind x t (allocHeap s).1) := by
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hinv
  have hxe : (x == x) = true := beq_self_eq_true x
  have haf : (allocHeap s).1 = s.fresh := allocHeap_addr s
  have hfr : (allocHeap s).2.fresh = s.fresh + 1 := allocHeap_fresh s
  have hfd' : (allocHeap s).2.mem.freed = s.mem.freed := allocHeap_freed s
  have hnf : ¬((allocHeap s).2.mem.isFreed s.fresh) = true := by
    show (allocHeap s).2.mem.freed.contains s.fresh = true → False
    intro hcon
    have hmem' : s.fresh ∈ (allocHeap s).2.mem.freed :=
      List.mem_of_elem_eq_true hcon
    rw [hfd'] at hmem'
    obtain ⟨h31, h32, _⟩ := hD s.fresh hmem'
    exact Nat.lt_irrefl s.fresh h32
  rw [haf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (A)
    intro w tw cw hwm
    rcases List.mem_cons.mp hwm with h5 | hm'
    · rw [Prod.mk.injEq, Prod.mk.injEq] at h5
      obtain ⟨hwa, htb, hcb⟩ := h5
      rw [hwa, htb, lookup_bind (allocHeap s).2 x x t s.fresh, hxe]
      exact ⟨rfl, hF, Nat.lt_succ_self s.fresh, allocHeap_heap s,
        fun _ => ⟨rfl, hnf⟩,
        fun h5b => absurd (hcb.symm.trans h5b) (by simp)⟩
    · have hwx : w ≠ x := by
        intro he
        have hx2 : (x, tw, cw) ∈ γ := by rw [← he]; exact hm'
        exact hxf ⟨tw, cw, hx2⟩
      have hw := hA w tw cw hm'
      cases hl2 : s.binds.lookup w with
      | none => simp only [hl2] at hw
      | some q =>
          obtain ⟨t'', aw, o⟩ := q
          simp only [hl2] at hw
          obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hw
          have haw : aw ≠ s.fresh := by
            intro hhe; subst hhe; exact Nat.lt_irrefl _ f3
          rw [lookup_bind (allocHeap s).2 x w t s.fresh, allocHeap_binds,
            beq_false_of_not (fun hbe : (x == w) = true => hwx (beq_iff_eq.mp hbe).symm),
            bind_fresh (allocHeap s).2 x t s.fresh, hfr,
            bind_mem (allocHeap s).2 x t s.fresh, hl2]
          refine ⟨f1, f2, Nat.lt_succ_of_lt f3, ?_, f5, f6⟩
          · rw [allocHeap_storageOf_ne s aw haw]
            exact f4
  · -- (B)
    intro w1 t1 c1 w2 t2 c2 hm1 hm2 hne hd hc1 hc2
    rcases List.mem_cons.mp hm1 with h51 | hm1'
    · rw [Prod.mk.injEq, Prod.mk.injEq] at h51
      obtain ⟨hwa, htb, hcb⟩ := h51
      rw [hwa]
      rcases List.mem_cons.mp hm2 with h52 | hm2'
      · rw [Prod.mk.injEq, Prod.mk.injEq] at h52
        obtain ⟨hwb, htb2, hcb2⟩ := h52
        rw [hwb] at hne
        exact absurd hwa hne
      · have hwx2 : w2 ≠ x := by
          intro he2
          have hx2 : (x, t2, c2) ∈ γ := by rw [← he2]; exact hm2'
          exact hxf ⟨t2, c2, hx2⟩
        have hw2 := hA w2 t2 c2 hm2'
        cases hl2 : s.binds.lookup w2 with
        | none => simp only [hl2] at hw2
        | some q =>
            obtain ⟨t'', aw, o⟩ := q
            simp only [hl2] at hw2
            obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hw2
            have haw : s.addrOf w2 = aw := addrOf_eq s w2 t'' aw o hl2
            have hxa : ((allocHeap s).2.bind x t s.fresh).addrOf x = s.fresh := by
              simp only [State.addrOf, lookupAddr, lookup_bind, hxe]
              rfl
            rw [hxa, addrOf_bind_ne (allocHeap s).2 x w2 t s.fresh hwx2,
              addrOf_allocHeap s w2, haw]
            exact (Nat.ne_of_lt f3).symm
    · rcases List.mem_cons.mp hm2 with h52 | hm2'
      · rw [Prod.mk.injEq, Prod.mk.injEq] at h52
        obtain ⟨hwb, htb2, hcb2⟩ := h52
        rw [hwb]
        have hwx1 : w1 ≠ x := by
          intro he1
          have hx1 : (x, t1, c1) ∈ γ := by rw [← he1]; exact hm1'
          exact hxf ⟨t1, c1, hx1⟩
        have hw1 := hA w1 t1 c1 hm1'
        cases hl2 : s.binds.lookup w1 with
        | none => simp only [hl2] at hw1
        | some q =>
            obtain ⟨t'', aw, o⟩ := q
            simp only [hl2] at hw1
            obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hw1
            have haw : s.addrOf w1 = aw := addrOf_eq s w1 t'' aw o hl2
            have hxa : ((allocHeap s).2.bind x t s.fresh).addrOf x = s.fresh := by
              simp only [State.addrOf, lookupAddr, lookup_bind, hxe]
              rfl
            rw [addrOf_bind_ne (allocHeap s).2 x w1 t s.fresh hwx1,
              addrOf_allocHeap s w1, haw, hxa]
            exact Nat.ne_of_lt f3
      · have hwx1 : w1 ≠ x := by
          intro he1
          have hx1 : (x, t1, c1) ∈ γ := by rw [← he1]; exact hm1'
          exact hxf ⟨t1, c1, hx1⟩
        have hwx2 : w2 ≠ x := by
          intro he2
          have hx2 : (x, t2, c2) ∈ γ := by rw [← he2]; exact hm2'
          exact hxf ⟨t2, c2, hx2⟩
        rw [addrOf_bind_ne (allocHeap s).2 x w1 t s.fresh hwx1,
          addrOf_allocHeap s w1,
          addrOf_bind_ne (allocHeap s).2 x w2 t s.fresh hwx2,
          addrOf_allocHeap s w2]
        exact hB w1 t1 c1 w2 t2 c2 hm1' hm2' hne hd hc1 hc2
  · -- (C)
    intro b hbm
    rcases mem_bind (allocHeap s).2 x t s.fresh b hbm with hb | hm'
    · rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hb
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
      rw [hb3]
      exact ⟨hF, Nat.lt_succ_self s.fresh, allocHeap_heap s⟩
    · obtain ⟨h31, h32, h33⟩ := hC b hm'
      have hba : b.2.2.1 ≠ s.fresh :=
        fun hhe => absurd hhe (Nat.ne_of_lt h32)
      refine ⟨h31, ?_, ?_⟩
      · rw [bind_fresh (allocHeap s).2 x t s.fresh, hfr]
        exact Nat.lt_succ_of_lt h32
      · rw [bind_mem (allocHeap s).2 x t s.fresh,
          allocHeap_storageOf_ne s b.2.2.1 hba]
        exact h33
  · -- (D)
    intro a' hfa'
    rw [bind_mem (allocHeap s).2 x t s.fresh] at hfa'
    rw [hfd'] at hfa'
    obtain ⟨h31, h32, h33⟩ := hD a' hfa'
    refine ⟨h31, ?_, ?_⟩
    · rw [bind_fresh (allocHeap s).2 x t s.fresh, hfr]
      exact Nat.lt_succ_of_lt h32
    · have haa : a' ≠ s.fresh :=
        fun hhe => absurd hhe (Nat.ne_of_lt h32)
      rw [bind_mem (allocHeap s).2 x t s.fresh,
        allocHeap_storageOf_ne s a' haa]
      exact h33
  · -- (E)
    intro b hbm
    rcases mem_bind (allocHeap s).2 x t s.fresh b hbm with hb | hm'
    · rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hb
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
      rw [hb1]
      refine ⟨t, true, ?_⟩
      simp
    · obtain ⟨t', c', hme⟩ := hE b hm'
      refine ⟨t', c', ?_⟩
      rw [List.mem_cons]
      exact Or.inr hme
  · -- (F)
    rw [bind_fresh (allocHeap s).2 x t s.fresh, hfr]
    exact Nat.le_succ_of_le hF

/- ### Theorem 3, Batch F: the `assign` transfer lemmas

The checker's assign result removes `x`'s old entries (the machine's
`bind` shadows them); each shape needs its own invariant transfer. -/

/-- Membership in the assign-filter gives membership in the context
plus the name inequality. -/
theorem filter_ne_mem (γ : Ctx2) (x w : Var) (t : Ty) (c : Bool)
    (h : (w, t, c) ∈ γ.filter (fun g => g.1 ≠ x)) :
    (w, t, c) ∈ γ ∧ w ≠ x := by
  rw [List.mem_filter] at h
  have h2 : (w, t, c).1 ≠ x := by
    have h3 : decide ((w, t, c).1 ≠ x) = true := h.2
    simp only [decide_eq_true_eq] at h3
    exact h3
  exact ⟨h.1, h2⟩

theorem mem_filter_ne (γ : Ctx2) (x w : Var) (t : Ty) (c : Bool)
    (h : (w, t, c) ∈ γ) (hw : w ≠ x) : (w, t, c) ∈ γ.filter (fun g => g.1 ≠ x) := by
  rw [List.mem_filter]
  exact ⟨h, decide_eq_true_eq.mpr hw⟩

/-- Transfer for `assign` with a variable RHS, move shape, when no
drop glue fires (the old binding was moved or dropped already). The
checker's result context removes `x`'s old entries and keeps the
source `v`'s entries killed by the move. -/
theorem inv_assign_move_nofree (γ : Ctx2) (s : State) (x v : Var) (t tv : Ty)
    (hnd : t.isDrop = true)
    (hte : t = tv)
    (hne : x ≠ v)
    (hmem : (v, tv, true) ∈ γ)
    (hinv : CtxInv γ s) :
    CtxInv ((x, t, true) :: ctxKill (γ.filter (fun g => g.1 ≠ x)) v)
      ((s.bind x t (s.addrOf v)).setOwn v .moved) := by
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hinv
  have hinv' : CtxInv γ s := ⟨hA, hB, hC, hD, hE, hF⟩
  have hv := hA v tv true hmem
  cases hl : s.binds.lookup v with
  | none => simp only [hl] at hv
  | some q =>
      obtain ⟨t', av, o⟩ := q
      simp only [hl] at hv
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hv
      have hov : o = .owned := (e5 trivial).1
      have hfn : ¬(s.mem.isFreed av) = true := by
        cases hnf : s.mem.isFreed av with
        | true => exact absurd hnf (e5 trivial).2
        | false => simp
      have hav : s.addrOf v = av := addrOf_eq s v t' av o hl
      have hxe : (x == x) = true := beq_self_eq_true x
      rw [hav]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- (A)
        intro w tw cw hwm
        rcases List.mem_cons.mp hwm with h5 | hm'
        · -- w = x: the bound entry (kept owned: x ≠ v)
          rw [Prod.mk.injEq, Prod.mk.injEq] at h5
          obtain ⟨hwa, htb, hcb⟩ := h5
          rw [hwa, htb, lookup_setOwn (s.bind x t av) v x .moved,
            if_neg hne,
            lookup_bind s x x t av, hxe]
          exact ⟨rfl, e2, e3, e4, fun _ => ⟨rfl, hfn⟩,
            fun h5b => absurd (hcb.symm.trans h5b) (by simp)⟩
        · by_cases hwv : w = v
          · -- w = v: killed by the move
            have hm'v : (v, tw, cw) ∈ ctxKill (γ.filter (fun g => g.1 ≠ x)) v := by
              have key : ∀ (u : Var), (u, tw, cw) ∈
                  ctxKill (γ.filter (fun g => g.1 ≠ x)) v →
                  u = v → (v, tw, cw) ∈ ctxKill (γ.filter (fun g => g.1 ≠ x)) v := by
                intro u hu huv
                subst huv
                exact hu
              exact key w hm' hwv
            have hcd : cw = false := ctxKill_dead (γ.filter (fun g => g.1 ≠ x)) v tw cw hm'v
            obtain ⟨c2', hvgf⟩ := ctxKill_self_type (γ.filter (fun g => g.1 ≠ x)) v tw cw hm'v
            obtain ⟨hvg, hvnx⟩ := filter_ne_mem γ x v tw c2' hvgf
            have hsgtw := inv_sgl γ s hinv' v tw c2' tv true hvg hmem
            rw [hwv, lookup_setOwn (s.bind x t av) v v .moved, if_pos rfl,
              lookup_bind s x v t av,
              beq_false_of_not (fun hbe : (x == v) = true => hne (beq_iff_eq.mp hbe)),
              hl]
            exact ⟨e1.trans hsgtw.symm, e2, e3, e4,
              fun h5b => by rw [hcd] at h5b; exact absurd h5b (by simp),
              fun _ => Or.inl rfl⟩
          · -- w ≠ v: entry survives verbatim
            have hwgf : (w, tw, cw) ∈ γ.filter (fun g => g.1 ≠ x) :=
              ctxKill_mem_ne (γ.filter (fun g => g.1 ≠ x)) w v tw cw hm' hwv
            obtain ⟨hwg, hwx⟩ := filter_ne_mem γ x w tw cw hwgf
            rw [lookup_setOwn (s.bind x t av) v w .moved, if_neg hwv,
              lookup_bind s x w t av,
              beq_false_of_not (fun hbe : (x == w) = true => hwx (beq_iff_eq.mp hbe).symm)]
            exact hA w tw cw hwg
      · -- (B)
        intro w1 t1 c1 w2 t2 c2 hm1 hm2 hne2 hd hc1 hc2
        rcases List.mem_cons.mp hm1 with h51 | hm1'
        · rw [Prod.mk.injEq, Prod.mk.injEq] at h51
          obtain ⟨hwa, htb, hcb⟩ := h51
          rw [hwa]
          rcases List.mem_cons.mp hm2 with h52 | hm2'
          · rw [Prod.mk.injEq, Prod.mk.injEq] at h52
            obtain ⟨hwb, htb2, hcb2⟩ := h52
            rw [hwb] at hne2
            exact absurd hwa hne2
          · have hw2d : w2 ≠ v := by
              intro he
              have hcd2 : c2 = false :=
                ctxKill_dead (γ.filter (fun g => g.1 ≠ x)) v t2 c2
                  (ctxKill_mem_of_eq (γ.filter (fun g => g.1 ≠ x)) v w2 t2 c2 hm2' he)
              rw [hcd2] at hc2
              exact absurd hc2 (by simp)
            have hw2gf : (w2, t2, c2) ∈ γ.filter (fun g => g.1 ≠ x) :=
              ctxKill_mem_ne (γ.filter (fun g => g.1 ≠ x)) w2 v t2 c2 hm2' hw2d
            obtain ⟨hw2g, hwx2⟩ := filter_ne_mem γ x w2 t2 c2 hw2gf
            have ha1 : ((s.bind x t av).setOwn v .moved).addrOf x = av := by
              rw [addrOf_setOwn]
              simp only [State.addrOf, lookupAddr, lookup_bind, hxe]
              rfl
            rw [ha1, addrOf_setOwn (s.bind x t av) v w2 .moved,
              addrOf_bind_ne s x w2 t av hwx2, ← hav]
            exact hB v tv true w2 t2 c2 hmem hw2g (fun hhe => hw2d hhe.symm)
              (by rw [htb, hte] at hd; exact hd) rfl hc2
        · rcases List.mem_cons.mp hm2 with h52 | hm2'
          · rw [Prod.mk.injEq, Prod.mk.injEq] at h52
            obtain ⟨hwb, htb2, hcb2⟩ := h52
            rw [hwb]
            have hw1d : w1 ≠ v := by
              intro he
              have hcd1 : c1 = false :=
                ctxKill_dead (γ.filter (fun g => g.1 ≠ x)) v t1 c1
                  (ctxKill_mem_of_eq (γ.filter (fun g => g.1 ≠ x)) v w1 t1 c1 hm1' he)
              rw [hcd1] at hc1
              exact absurd hc1 (by simp)
            have hw1gf : (w1, t1, c1) ∈ γ.filter (fun g => g.1 ≠ x) :=
              ctxKill_mem_ne (γ.filter (fun g => g.1 ≠ x)) w1 v t1 c1 hm1' hw1d
            obtain ⟨hw1g, hwx1⟩ := filter_ne_mem γ x w1 t1 c1 hw1gf
            have ha1 : ((s.bind x t av).setOwn v .moved).addrOf x = av := by
              rw [addrOf_setOwn]
              simp only [State.addrOf, lookupAddr, lookup_bind, hxe]
              rfl
            rw [addrOf_setOwn (s.bind x t av) v w1 .moved,
              addrOf_bind_ne s x w1 t av hwx1, ha1, ← hav]
            exact hB w1 t1 c1 v tv true hw1g hmem hw1d
              (by rw [htb2, hte] at hd; exact hd) hc1 rfl
          · have hw1d : w1 ≠ v := by
              intro he
              have hcd1 : c1 = false :=
                ctxKill_dead (γ.filter (fun g => g.1 ≠ x)) v t1 c1
                  (ctxKill_mem_of_eq (γ.filter (fun g => g.1 ≠ x)) v w1 t1 c1 hm1' he)
              rw [hcd1] at hc1
              exact absurd hc1 (by simp)
            have hw1gf : (w1, t1, c1) ∈ γ.filter (fun g => g.1 ≠ x) :=
              ctxKill_mem_ne (γ.filter (fun g => g.1 ≠ x)) w1 v t1 c1 hm1' hw1d
            obtain ⟨hw1g, hwx1⟩ := filter_ne_mem γ x w1 t1 c1 hw1gf
            have hw2d : w2 ≠ v := by
              intro he
              have hcd2 : c2 = false :=
                ctxKill_dead (γ.filter (fun g => g.1 ≠ x)) v t2 c2
                  (ctxKill_mem_of_eq (γ.filter (fun g => g.1 ≠ x)) v w2 t2 c2 hm2' he)
              rw [hcd2] at hc2
              exact absurd hc2 (by simp)
            have hw2gf : (w2, t2, c2) ∈ γ.filter (fun g => g.1 ≠ x) :=
              ctxKill_mem_ne (γ.filter (fun g => g.1 ≠ x)) w2 v t2 c2 hm2' hw2d
            obtain ⟨hw2g, hwx2⟩ := filter_ne_mem γ x w2 t2 c2 hw2gf
            rw [addrOf_setOwn (s.bind x t av) v w1 .moved,
              addrOf_bind_ne s x w1 t av hwx1,
              addrOf_setOwn (s.bind x t av) v w2 .moved,
              addrOf_bind_ne s x w2 t av hwx2]
            exact hB w1 t1 c1 w2 t2 c2 hw1g hw2g hne2 hd hc1 hc2
      · -- (C)
        intro b hbm
        obtain ⟨o', h1⟩ := mem_setOwn_addr (s.bind x t av) v .moved b hbm
        rcases mem_bind s x t av (b.1, b.2.1, b.2.2.1, o') h1 with hb | hm'
        · rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hb
          obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
          rw [hb3]
          exact ⟨e2, e3, e4⟩
        · obtain ⟨h31, h32, h33⟩ := hC (b.1, b.2.1, b.2.2.1, o') hm'
          exact ⟨h31, h32, h33⟩
      · -- (D)
        intro a' hfa'
        exact hD a' hfa'
      · -- (E)
        intro b hbm
        obtain ⟨o', h1⟩ := mem_setOwn_addr (s.bind x t av) v .moved b hbm
        rcases mem_bind s x t av (b.1, b.2.1, b.2.2.1, o') h1 with hb | hm'
        · rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hb
          obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
          rw [hb1]
          refine ⟨t, true, ?_⟩
          simp
        · obtain ⟨t', c', hme⟩ := hE (b.1, b.2.1, b.2.2.1, o') hm'
          by_cases hbx : b.1 = x
          · refine ⟨t, true, ?_⟩
            rw [hbx, List.mem_cons]
            exact Or.inl rfl
          · by_cases hbv : b.1 = v
            · refine ⟨t', false, ?_⟩
              have hm'v : (v, t', c') ∈ γ.filter (fun g => g.1 ≠ x) := by
                rw [← hbv]
                exact mem_filter_ne γ x b.1 t' c' hme hbx
              rw [hbv, List.mem_cons]
              exact Or.inr (ctxKill_self_intro (γ.filter (fun g => g.1 ≠ x)) v t' c' hm'v)
            · refine ⟨t', c', ?_⟩
              rw [List.mem_cons]
              exact Or.inr (ctxKill_intro_ne (γ.filter (fun g => g.1 ≠ x)) v b.1 t' c'
                (mem_filter_ne γ x b.1 t' c' hme hbx) hbv)
      · -- (F)
        exact hF

/-- Transfer for `assign` with a variable RHS, move shape, when the
drop glue fires (the old binding was owned): its address joins the
freed set, and the source's address is distinct from it. -/
theorem inv_assign_move_free (γ : Ctx2) (s : State) (x v : Var) (t tv : Ty) (a : Addr)
    (hnd : t.isDrop = true)
    (hte : t = tv)
    (hne : x ≠ v)
    (hxa : s.addrOf x = a)
    (hxmem : (x, t, true) ∈ γ)
    (hmem : (v, tv, true) ∈ γ)
    (hinv : CtxInv γ s) :
    CtxInv ((x, t, true) :: ctxKill (γ.filter (fun g => g.1 ≠ x)) v)
      ((({ s with mem := s.mem.freeMark a }).bind x t (s.addrOf v)).setOwn v .moved) := by
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hinv
  have hinv' : CtxInv γ s := ⟨hA, hB, hC, hD, hE, hF⟩
  obtain ⟨ax, ox, hlkx, h3ax, hltx, hhpx, hlivex, hdeadx⟩ :=
    ctxInv_A γ s hinv' x t true hxmem
  have hax : s.addrOf x = ax := addrOf_eq s x t ax ox hlkx
  have haxeq : ax = a := hax.symm.trans hxa
  have h3aa : 3 ≤ a := by rw [← haxeq]; exact h3ax
  have hlta : a < s.fresh := by rw [← haxeq]; exact hltx
  have hhpa : s.mem.storageOf a = .heap := by rw [← haxeq]; exact hhpx
  have hbxa : s.addrOf x ≠ s.addrOf v :=
    hB x t true v tv true hxmem hmem hne (by rw [hnd]; rfl) rfl rfl
  have hv := hA v tv true hmem
  cases hl : s.binds.lookup v with
  | none => simp only [hl] at hv
  | some q =>
      obtain ⟨t', av, o⟩ := q
      simp only [hl] at hv
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hv
      have hav : s.addrOf v = av := addrOf_eq s v t' av o hl
      have hneva : ¬((av == a) = true) := fun hb' =>
        hbxa (((hav.trans (beq_iff_eq.mp hb')).trans hxa.symm).symm)
      have hfn : ¬(s.mem.isFreed av) = true := by
        cases hnf : s.mem.isFreed av with
        | true => exact absurd hnf (e5 trivial).2
        | false => simp
      have hfn' : ¬((s.mem.freeMark a).isFreed av = true) := by
        intro hcon
        rw [Mem.isFreed, Mem.freeMark, List.contains_cons,
          Bool.or_eq_true] at hcon
        rcases hcon with hc1' | hc2'
        · exact hneva hc1'
        · exact hfn hc2'
      have hxe : (x == x) = true := beq_self_eq_true x
      rw [hav]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- (A)
        intro w tw cw hwm
        rcases List.mem_cons.mp hwm with h5 | hm'
        · -- w = x: the bound entry (kept owned: x ≠ v)
          rw [Prod.mk.injEq, Prod.mk.injEq] at h5
          obtain ⟨hwa, htb, hcb⟩ := h5
          rw [hwa, htb, lookup_setOwn _ v x .moved,
            if_neg hne,
            lookup_bind _ x x t av, hxe]
          exact ⟨rfl, e2, e3, e4, fun _ => ⟨rfl, hfn'⟩,
            fun h5b => absurd (hcb.symm.trans h5b) (by simp)⟩
        · by_cases hwv : w = v
          · -- w = v: killed by the move
            have hm'v : (v, tw, cw) ∈ ctxKill (γ.filter (fun g => g.1 ≠ x)) v := by
              have key : ∀ (u : Var), (u, tw, cw) ∈
                  ctxKill (γ.filter (fun g => g.1 ≠ x)) v →
                  u = v → (v, tw, cw) ∈ ctxKill (γ.filter (fun g => g.1 ≠ x)) v := by
                intro u hu huv
                subst huv
                exact hu
              exact key w hm' hwv
            have hcd : cw = false :=
              ctxKill_dead (γ.filter (fun g => g.1 ≠ x)) v tw cw hm'v
            obtain ⟨c2', hvgf⟩ :=
              ctxKill_self_type (γ.filter (fun g => g.1 ≠ x)) v tw cw hm'v
            obtain ⟨hvg, hvnx⟩ := filter_ne_mem γ x v tw c2' hvgf
            have hsgtw := inv_sgl γ s hinv' v tw c2' tv true hvg hmem
            rw [hwv, lookup_setOwn _ v v .moved, if_pos rfl,
              lookup_bind _ x v t av,
              beq_false_of_not (fun hbe : (x == v) = true => hne (beq_iff_eq.mp hbe)),
              hl]
            exact ⟨e1.trans hsgtw.symm, e2, e3, e4,
              fun h5b => by rw [hcd] at h5b; exact absurd h5b (by simp),
              fun _ => Or.inl rfl⟩
          · -- w ≠ v: entry survives verbatim
            obtain ⟨hwg, hwx⟩ := filter_ne_mem γ x w tw cw
              (ctxKill_mem_ne (γ.filter (fun g => g.1 ≠ x)) w v tw cw hm' hwv)
            have hwx' : (x == w) = false :=
              beq_false_of_not (fun hbe : (x == w) = true => hwx (beq_iff_eq.mp hbe).symm)
            obtain ⟨aw, ow, hlkw, h3w, hltw, hhpw, hlw, hdw⟩ :=
              ctxInv_A γ s hinv' w tw cw hwg
            have haww : s.addrOf w = aw := addrOf_eq s w tw aw ow hlkw
            rw [lookup_setOwn _ v w .moved, if_neg hwv,
              lookup_bind _ x w t av, hwx', hlkw]
            refine ⟨rfl, h3w, hltw, hhpw, ?_, hdw⟩
            intro hc
            obtain ⟨ho, hnf⟩ := hlw hc
            refine ⟨ho, ?_⟩
            intro hcon
            have hneq : ¬((aw == a) = true) := by
              intro hb'
              exact hB x t true w tw cw hxmem hwg
                (fun hhe => hwx hhe.symm) (by rw [hnd]; rfl) rfl hc
                ((haww.trans (beq_iff_eq.mp hb')).trans hxa.symm).symm
            have hmf : ((({ s with mem := s.mem.freeMark a }).bind x t av).setOwn v .moved).mem
              = s.mem.freeMark a := rfl
            rw [hmf, Mem.isFreed, Mem.freeMark, List.contains_cons,
              Bool.or_eq_true] at hcon
            rcases hcon with hc1' | hc2'
            · exact hneq hc1'
            · exact hnf hc2'
      · -- (B)
        intro w1 t1 c1 w2 t2 c2 hm1 hm2 hne2 hd hc1 hc2
        rcases List.mem_cons.mp hm1 with h51 | hm1'
        · rw [Prod.mk.injEq, Prod.mk.injEq] at h51
          obtain ⟨hwa, htb, hcb⟩ := h51
          rw [hwa]
          rcases List.mem_cons.mp hm2 with h52 | hm2'
          · rw [Prod.mk.injEq, Prod.mk.injEq] at h52
            obtain ⟨hwb, htb2, hcb2⟩ := h52
            rw [hwb] at hne2
            exact absurd hwa hne2
          · have hw2d : w2 ≠ v := by
              intro he
              have hcd2 : c2 = false :=
                ctxKill_dead (γ.filter (fun g => g.1 ≠ x)) v t2 c2
                  (ctxKill_mem_of_eq (γ.filter (fun g => g.1 ≠ x)) v w2 t2 c2 hm2' he)
              rw [hcd2] at hc2
              exact absurd hc2 (by simp)
            have hw2gf' : (w2, t2, c2) ∈ γ.filter (fun g => g.1 ≠ x) :=
              ctxKill_mem_ne (γ.filter (fun g => g.1 ≠ x)) w2 v t2 c2 hm2' hw2d
            obtain ⟨hw2g, hwx2⟩ := filter_ne_mem γ x w2 t2 c2 hw2gf'
            have ha1 : ((({ s with mem := s.mem.freeMark a }).bind x t av).setOwn v .moved).addrOf x = av := by
              rw [addrOf_setOwn]
              simp only [State.addrOf, lookupAddr, lookup_bind, hxe]
              rfl
            rw [ha1, addrOf_setOwn _ v w2 .moved,
              addrOf_bind_ne _ x w2 t av hwx2, ← hav]
            exact hB v tv true w2 t2 c2 hmem hw2g (fun hhe => hw2d hhe.symm)
              (by rw [htb, hte] at hd; exact hd) rfl hc2
        · rcases List.mem_cons.mp hm2 with h52 | hm2'
          · rw [Prod.mk.injEq, Prod.mk.injEq] at h52
            obtain ⟨hwb, htb2, hcb2⟩ := h52
            rw [hwb]
            have hw1d : w1 ≠ v := by
              intro he
              have hcd1 : c1 = false :=
                ctxKill_dead (γ.filter (fun g => g.1 ≠ x)) v t1 c1
                  (ctxKill_mem_of_eq (γ.filter (fun g => g.1 ≠ x)) v w1 t1 c1 hm1' he)
              rw [hcd1] at hc1
              exact absurd hc1 (by simp)
            have hw1gf' : (w1, t1, c1) ∈ γ.filter (fun g => g.1 ≠ x) :=
              ctxKill_mem_ne (γ.filter (fun g => g.1 ≠ x)) w1 v t1 c1 hm1' hw1d
            obtain ⟨hw1g, hwx1⟩ := filter_ne_mem γ x w1 t1 c1 hw1gf'
            have ha1 : ((({ s with mem := s.mem.freeMark a }).bind x t av).setOwn v .moved).addrOf x = av := by
              rw [addrOf_setOwn]
              simp only [State.addrOf, lookupAddr, lookup_bind, hxe]
              rfl
            rw [addrOf_setOwn _ v w1 .moved,
              addrOf_bind_ne _ x w1 t av hwx1, ha1, ← hav]
            exact hB w1 t1 c1 v tv true hw1g hmem hw1d
              (by rw [htb2, hte] at hd; exact hd) hc1 rfl
          · have hw1d : w1 ≠ v := by
              intro he
              have hcd1 : c1 = false :=
                ctxKill_dead (γ.filter (fun g => g.1 ≠ x)) v t1 c1
                  (ctxKill_mem_of_eq (γ.filter (fun g => g.1 ≠ x)) v w1 t1 c1 hm1' he)
              rw [hcd1] at hc1
              exact absurd hc1 (by simp)
            have hw1gf' : (w1, t1, c1) ∈ γ.filter (fun g => g.1 ≠ x) :=
              ctxKill_mem_ne (γ.filter (fun g => g.1 ≠ x)) w1 v t1 c1 hm1' hw1d
            obtain ⟨hw1g, hwx1⟩ := filter_ne_mem γ x w1 t1 c1 hw1gf'
            have hw2d : w2 ≠ v := by
              intro he
              have hcd2 : c2 = false :=
                ctxKill_dead (γ.filter (fun g => g.1 ≠ x)) v t2 c2
                  (ctxKill_mem_of_eq (γ.filter (fun g => g.1 ≠ x)) v w2 t2 c2 hm2' he)
              rw [hcd2] at hc2
              exact absurd hc2 (by simp)
            have hw2gf' : (w2, t2, c2) ∈ γ.filter (fun g => g.1 ≠ x) :=
              ctxKill_mem_ne (γ.filter (fun g => g.1 ≠ x)) w2 v t2 c2 hm2' hw2d
            obtain ⟨hw2g, hwx2⟩ := filter_ne_mem γ x w2 t2 c2 hw2gf'
            rw [addrOf_setOwn _ v w1 .moved,
              addrOf_bind_ne _ x w1 t av hwx1,
              addrOf_setOwn _ v w2 .moved,
              addrOf_bind_ne _ x w2 t av hwx2]
            exact hB w1 t1 c1 w2 t2 c2 hw1g hw2g hne2 hd hc1 hc2
      · -- (C)
        intro b hbm
        obtain ⟨o', h1⟩ := mem_setOwn_addr (s.bind x t av) v .moved b hbm
        rcases mem_bind s x t av (b.1, b.2.1, b.2.2.1, o') h1 with hb | hm'
        · rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hb
          obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
          rw [hb3]
          exact ⟨e2, e3, e4⟩
        · obtain ⟨h31, h32, h33⟩ := hC (b.1, b.2.1, b.2.2.1, o') hm'
          exact ⟨h31, h32, h33⟩
      · -- (D)
        intro a' hfa'
        have hfa₁' : a' ∈ a :: s.mem.freed := hfa'
        rcases List.mem_cons.mp hfa₁' with h1' | hm'
        · rw [h1']
          exact ⟨h3aa, hlta, hhpa⟩
        · obtain ⟨h31, hl₁, hh₁⟩ := hD a' hm'
          exact ⟨h31, hl₁, hh₁⟩
      · -- (E)
        intro b hbm
        obtain ⟨o', h1⟩ := mem_setOwn_addr (s.bind x t av) v .moved b hbm
        rcases mem_bind s x t av (b.1, b.2.1, b.2.2.1, o') h1 with hb | hm'
        · rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hb
          obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
          rw [hb1]
          refine ⟨t, true, ?_⟩
          simp
        · obtain ⟨t', c', hme⟩ := hE (b.1, b.2.1, b.2.2.1, o') hm'
          by_cases hbx : b.1 = x
          · refine ⟨t, true, ?_⟩
            rw [hbx, List.mem_cons]
            exact Or.inl rfl
          · by_cases hbv : b.1 = v
            · refine ⟨t', false, ?_⟩
              have hm'v : (v, t', c') ∈ γ.filter (fun g => g.1 ≠ x) := by
                rw [← hbv]
                exact mem_filter_ne γ x b.1 t' c' hme hbx
              rw [hbv, List.mem_cons]
              exact Or.inr (ctxKill_self_intro (γ.filter (fun g => g.1 ≠ x)) v t' c' hm'v)
            · refine ⟨t', c', ?_⟩
              rw [List.mem_cons]
              exact Or.inr (ctxKill_intro_ne (γ.filter (fun g => g.1 ≠ x)) v b.1 t' c'
                (mem_filter_ne γ x b.1 t' c' hme hbx) hbv)
      · -- (F)
        exact hF


/-- Transfer for `assign` with a variable RHS, share shape (the bind
type is not drop): the machine rebinds `x` to the source's address;
the checker re-adds `x` alive on top of the filtered context. -/

theorem inv_assign_var_share (γ : Ctx2) (s : State) (x v : Var) (t tv : Ty)
    (hnd : t.isDrop = false)
    (hte : t = tv)
    (hmem : (v, tv, true) ∈ γ)
    (hinv : CtxInv γ s) :
    CtxInv ((x, t, true) :: γ.filter (fun g => g.1 ≠ x)) (s.bind x t (s.addrOf v)) := by
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hinv
  have hinv' : CtxInv γ s := ⟨hA, hB, hC, hD, hE, hF⟩
  have htvf : tv.isDrop = false := by rw [← hte]; exact hnd
  have hv := hA v tv true hmem
  cases hl : s.binds.lookup v with
  | none => simp only [hl] at hv
  | some q =>
      obtain ⟨t', av, o⟩ := q
      simp only [hl] at hv
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hv
      have hov : o = .owned := (e5 trivial).1
      have hfn : ¬(s.mem.isFreed av) = true := by
        cases hnf : s.mem.isFreed av with
        | true => exact absurd hnf (e5 trivial).2
        | false => simp
      have hav : s.addrOf v = av := addrOf_eq s v t' av o hl
      have hxe : (x == x) = true := beq_self_eq_true x
      rw [hav]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- (A)
        intro w tw cw hwm
        rcases List.mem_cons.mp hwm with h5 | hm'
        · rw [Prod.mk.injEq, Prod.mk.injEq] at h5
          obtain ⟨hwa, htb, hcb⟩ := h5
          rw [hwa, htb]
          simp only [lookup_bind, hxe]
          exact ⟨rfl, e2, e3, e4, fun _ => ⟨rfl, hfn⟩,
            fun h5b => absurd (hcb.symm.trans h5b) (by simp)⟩
        · obtain ⟨hwg, hwx⟩ := filter_ne_mem γ x w tw cw hm'
          rw [lookup_bind s x w t av,
            beq_false_of_not (fun hbe : (x == w) = true => hwx (beq_iff_eq.mp hbe).symm)]
          exact hA w tw cw hwg
      · -- (B)
        intro w1 t1 c1 w2 t2 c2 hm1 hm2 hne hd hc1 hc2
        rcases List.mem_cons.mp hm1 with h51 | hm1'
        · rw [Prod.mk.injEq, Prod.mk.injEq] at h51
          obtain ⟨hwa, htb, hcb⟩ := h51
          rw [hwa]
          rcases List.mem_cons.mp hm2 with h52 | hm2'
          · rw [Prod.mk.injEq, Prod.mk.injEq] at h52
            obtain ⟨hwb, htb2, hcb2⟩ := h52
            rw [hwb] at hne
            exact absurd hwa hne
          · obtain ⟨hw2g, hwx2⟩ := filter_ne_mem γ x w2 t2 c2 hm2'
            have hwv : w2 ≠ v := by
              intro he
              have hv2 : (v, t2, c2) ∈ γ := by rw [← he]; exact hw2g
              have hsg := inv_sgl γ s hinv' v t2 c2 tv true hv2 hmem
              have hd3 := hd
              rw [hsg, htb, ← hte, hnd] at hd3
              simp at hd3
            have ha1 : (s.bind x t av).addrOf x = av := by
              simp only [State.addrOf, lookupAddr, lookup_bind, hxe]
              rfl
            rw [ha1, addrOf_bind_ne s x w2 t av hwx2, ← hav]
            exact hB v tv true w2 t2 c2 hmem hw2g
              (fun hhe => hwv hhe.symm)
              (by rw [← hte, ← htb]; exact hd) rfl hc2
        · rcases List.mem_cons.mp hm2 with h52 | hm2'
          · rw [Prod.mk.injEq, Prod.mk.injEq] at h52
            obtain ⟨hwb, htb2, hcb2⟩ := h52
            rw [hwb]
            obtain ⟨hw1g, hwx1⟩ := filter_ne_mem γ x w1 t1 c1 hm1'
            have hwv : w1 ≠ v := by
              intro he
              have hv1 : (v, t1, c1) ∈ γ := by rw [← he]; exact hw1g
              have hsg := inv_sgl γ s hinv' v t1 c1 tv true hv1 hmem
              have hd3 := hd
              rw [hsg, htb2, ← hte, hnd] at hd3
              simp at hd3
            have ha1 : (s.bind x t av).addrOf x = av := by
              simp only [State.addrOf, lookupAddr, lookup_bind, hxe]
              rfl
            rw [addrOf_bind_ne s x w1 t av hwx1, ha1, ← hav]
            exact hB w1 t1 c1 v tv true hw1g hmem hwv
              (by rw [← hte, ← htb2]; exact hd) hc1 rfl
          · obtain ⟨hw1g, hwx1⟩ := filter_ne_mem γ x w1 t1 c1 hm1'
            obtain ⟨hw2g, hwx2⟩ := filter_ne_mem γ x w2 t2 c2 hm2'
            rw [addrOf_bind_ne s x w1 t av hwx1, addrOf_bind_ne s x w2 t av hwx2]
            exact hB w1 t1 c1 w2 t2 c2 hw1g hw2g hne hd hc1 hc2
      · -- (C)
        intro b hbm
        rcases mem_bind s x t av b hbm with hb | hm'
        · subst hb
          exact ⟨e2, e3, e4⟩
        · obtain ⟨h31, h32, h33⟩ := hC b hm'
          exact ⟨h31, h32, h33⟩
      · -- (D)
        intro a' hfa'
        exact hD a' hfa'
      · -- (E)
        intro b hbm
        rcases mem_bind s x t av b hbm with hb | hm'
        · subst hb
          refine ⟨t, true, ?_⟩
          simp
        · obtain ⟨t', c', hme⟩ := hE b hm'
          by_cases hbx : b.1 = x
          · refine ⟨t, true, ?_⟩
            rw [hbx, List.mem_cons]
            exact Or.inl rfl
          · refine ⟨t', c', ?_⟩
            rw [List.mem_cons]
            exact Or.inr (mem_filter_ne γ x b.1 t' c' hme hbx)
      · -- (F)
        exact hF


/-- Generic transfer for `assign` with a non-variable RHS (idx, lit,
alias): the machine clones the read into a fresh heap cell.  The
hypotheses relate the intermediate state `s1` (which may carry the
drop glue's freed mark) back to the pre-assignment state `s`. -/

theorem inv_assign_clone (γ : Ctx2) (s s1 : State) (x : Var) (t : Ty)
    (hinv : CtxInv γ s)
    (hb : s1.binds = s.binds)
    (hfr : s1.fresh = s.fresh)
    (hmem1 : ∀ a, s1.mem.storageOf a = s.mem.storageOf a)
    (hD1 : ∀ a, a ∈ s1.mem.freed → 3 ≤ a ∧ a < s.fresh ∧ s.mem.storageOf a = .heap)
    (hA1 : ∀ (w : Var) (tw : Ty) (cw : Bool), (w, tw, cw) ∈ γ → w ≠ x →
      cw = true → ¬(s1.mem.isFreed (s.addrOf w)) = true) :
    CtxInv ((x, t, true) :: γ.filter (fun g => g.1 ≠ x))
      ((allocHeap s1).2.bind x t (allocHeap s1).1) := by
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hinv
  have hxe : (x == x) = true := beq_self_eq_true x
  have haf : (allocHeap s1).1 = s1.fresh := allocHeap_addr s1
  have haN : (allocHeap s1).1 = s.fresh := by rw [haf, hfr]
  have hfrN : (allocHeap s1).2.fresh = s.fresh + 1 := by rw [allocHeap_fresh s1, hfr]
  have hfd' : (allocHeap s1).2.mem.freed = s1.mem.freed := allocHeap_freed s1
  have hbd' : (allocHeap s1).2.binds = s.binds := by rw [allocHeap_binds, hb]
  have hAof : ∀ (u : Var), (allocHeap s1).2.addrOf u = s.addrOf u := by
    intro u
    show lookupAddr (allocHeap s1).2.binds u = lookupAddr s.binds u
    rw [hbd']
  have hnf : ¬((allocHeap s1).2.mem.isFreed s.fresh) = true := by
    show (allocHeap s1).2.mem.freed.contains s.fresh = true → False
    intro hcon
    have hmem' : s.fresh ∈ (allocHeap s1).2.mem.freed :=
      List.mem_of_elem_eq_true hcon
    rw [hfd'] at hmem'
    obtain ⟨_, h32, _⟩ := hD1 s.fresh hmem'
    exact Nat.lt_irrefl s.fresh h32
  have hhp : (allocHeap s1).2.mem.storageOf s.fresh = .heap := by
    rw [hfr.symm]
    exact allocHeap_heap s1
  rw [haN]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (A)
    intro w tw cw hwm
    rcases List.mem_cons.mp hwm with h5 | hm'
    · rw [Prod.mk.injEq, Prod.mk.injEq] at h5
      obtain ⟨hwa, htb, hcb⟩ := h5
      rw [hwa, htb, lookup_bind (allocHeap s1).2 x x t s.fresh, hxe,
        bind_fresh (allocHeap s1).2 x t s.fresh, hfrN,
        bind_mem (allocHeap s1).2 x t s.fresh]
      exact ⟨rfl, hF, Nat.lt_succ_self s.fresh, hhp,
        fun _ => ⟨rfl, hnf⟩,
        fun h5b => absurd (hcb.symm.trans h5b) (by simp)⟩
    · obtain ⟨hwg, hwx⟩ := filter_ne_mem γ x w tw cw hm'
      have hw := hA w tw cw hwg
      cases hl2 : s.binds.lookup w with
      | none => simp only [hl2] at hw
      | some q =>
          obtain ⟨t'', aw, o⟩ := q
          simp only [hl2] at hw
          obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hw
          have hawne : aw ≠ s1.fresh := by rw [hfr]; exact Nat.ne_of_lt f3
          rw [lookup_bind (allocHeap s1).2 x w t s.fresh, allocHeap_binds, hb,
            beq_false_of_not (fun hbe : (x == w) = true => hwx (beq_iff_eq.mp hbe).symm),
            bind_fresh (allocHeap s1).2 x t s.fresh, hfrN,
            bind_mem (allocHeap s1).2 x t s.fresh, hl2]
          refine ⟨f1, f2, Nat.lt_succ_of_lt f3, ?_, ?_, f6⟩
          · rw [allocHeap_storageOf_ne s1 aw hawne, hmem1 aw]
            exact f4
          · intro hcw
            have h6 := f5 hcw
            have hna := hA1 w tw cw hwg hwx hcw
            rw [addrOf_eq s w t'' aw o hl2] at hna
            exact ⟨h6.1, hna⟩
  · -- (B)
    intro w1 t1 c1 w2 t2 c2 hm1 hm2 hne hd hc1 hc2
    rcases List.mem_cons.mp hm1 with h51 | hm1'
    · rw [Prod.mk.injEq, Prod.mk.injEq] at h51
      obtain ⟨hwa, htb, hcb⟩ := h51
      rw [hwa]
      rcases List.mem_cons.mp hm2 with h52 | hm2'
      · rw [Prod.mk.injEq, Prod.mk.injEq] at h52
        obtain ⟨hwb, htb2, hcb2⟩ := h52
        rw [hwb] at hne
        exact absurd hwa hne
      · obtain ⟨hw2g, hwx2⟩ := filter_ne_mem γ x w2 t2 c2 hm2'
        have hw2 := hA w2 t2 c2 hw2g
        cases hl2 : s.binds.lookup w2 with
        | none => simp only [hl2] at hw2
        | some q =>
            obtain ⟨t'', aw, o⟩ := q
            simp only [hl2] at hw2
            obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hw2
            have haw : s.addrOf w2 = aw := addrOf_eq s w2 t'' aw o hl2
            have hxa : ((allocHeap s1).2.bind x t s.fresh).addrOf x = s.fresh := by
              simp only [State.addrOf, lookupAddr, lookup_bind, hxe]
              rfl
            rw [hxa, addrOf_bind_ne (allocHeap s1).2 x w2 t s.fresh hwx2,
              hAof w2, haw]
            exact (Nat.ne_of_lt f3).symm
    · rcases List.mem_cons.mp hm2 with h52 | hm2'
      · rw [Prod.mk.injEq, Prod.mk.injEq] at h52
        obtain ⟨hwb, htb2, hcb2⟩ := h52
        rw [hwb]
        obtain ⟨hw1g, hwx1⟩ := filter_ne_mem γ x w1 t1 c1 hm1'
        have hw1 := hA w1 t1 c1 hw1g
        cases hl2 : s.binds.lookup w1 with
        | none => simp only [hl2] at hw1
        | some q =>
            obtain ⟨t'', aw, o⟩ := q
            simp only [hl2] at hw1
            obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hw1
            have haw : s.addrOf w1 = aw := addrOf_eq s w1 t'' aw o hl2
            have hxa : ((allocHeap s1).2.bind x t s.fresh).addrOf x = s.fresh := by
              simp only [State.addrOf, lookupAddr, lookup_bind, hxe]
              rfl
            rw [addrOf_bind_ne (allocHeap s1).2 x w1 t s.fresh hwx1,
              hAof w1, haw, hxa]
            exact Nat.ne_of_lt f3
      · obtain ⟨hw1g, hwx1⟩ := filter_ne_mem γ x w1 t1 c1 hm1'
        obtain ⟨hw2g, hwx2⟩ := filter_ne_mem γ x w2 t2 c2 hm2'
        rw [addrOf_bind_ne (allocHeap s1).2 x w1 t s.fresh hwx1, hAof w1,
          addrOf_bind_ne (allocHeap s1).2 x w2 t s.fresh hwx2, hAof w2]
        exact hB w1 t1 c1 w2 t2 c2 hw1g hw2g hne hd hc1 hc2
  · -- (C)
    intro b hbm
    rcases mem_bind (allocHeap s1).2 x t s.fresh b hbm with hb' | hm'
    · rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hb'
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hb'
      rw [hb3, bind_fresh (allocHeap s1).2 x t s.fresh, hfrN,
        bind_mem (allocHeap s1).2 x t s.fresh]
      exact ⟨hF, Nat.lt_succ_self s.fresh, hhp⟩
    · rw [hbd'] at hm'
      obtain ⟨h31, h32, h33⟩ := hC b hm'
      have hba : b.2.2.1 ≠ s1.fresh := by rw [hfr]; exact Nat.ne_of_lt h32
      refine ⟨h31, ?_, ?_⟩
      · rw [bind_fresh (allocHeap s1).2 x t s.fresh, hfrN]
        exact Nat.lt_succ_of_lt h32
      · rw [bind_mem (allocHeap s1).2 x t s.fresh,
          allocHeap_storageOf_ne s1 b.2.2.1 hba, hmem1 b.2.2.1]
        exact h33
  · -- (D)
    intro a' hfa'
    rw [bind_mem (allocHeap s1).2 x t s.fresh] at hfa'
    rw [hfd'] at hfa'
    obtain ⟨h31, h32, h33⟩ := hD1 a' hfa'
    refine ⟨h31, ?_, ?_⟩
    · rw [bind_fresh (allocHeap s1).2 x t s.fresh, hfrN]
      exact Nat.lt_succ_of_lt h32
    · have haa : a' ≠ s1.fresh := by rw [hfr]; exact Nat.ne_of_lt h32
      rw [bind_mem (allocHeap s1).2 x t s.fresh,
        allocHeap_storageOf_ne s1 a' haa, hmem1 a']
      exact h33
  · -- (E)
    intro b hbm
    rcases mem_bind (allocHeap s1).2 x t s.fresh b hbm with hb' | hm'
    · rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hb'
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hb'
      rw [hb1]
      refine ⟨t, true, ?_⟩
      simp
    · rw [hbd'] at hm'
      obtain ⟨t', c', hme⟩ := hE b hm'
      by_cases hbx : b.1 = x
      · refine ⟨t, true, ?_⟩
        rw [hbx, List.mem_cons]
        exact Or.inl rfl
      · refine ⟨t', c', ?_⟩
        rw [List.mem_cons]
        exact Or.inr (mem_filter_ne γ x b.1 t' c' hme hbx)
  · -- (F)
    rw [bind_fresh (allocHeap s1).2 x t s.fresh, hfrN]
    exact Nat.le_succ_of_le hF


/- ### Theorem 3, Batch E: preservation

The invariant transfer theorem: type-checking preserves `CtxInv`
along one `execB` step. -/

theorem execB_assign (r : Regime) (s : State) (x : Var) (e : Exp) :
    execB r s (.assign x e) =
      match s.binds.lookup x with
      | some (t, a, o) =>
          if (o == Own.owned && t.isDrop) = true then
            (r s.mem a).bind (fun m => (readExp { s with mem := m } e).bind
              (fun a' => pure (bindDeep { s with mem := m } x t e a')))
          else
            (readExp s e).bind (fun a' => pure (bindDeep s x t e a'))
      | none =>
          (readExp s e).bind (fun a' => pure (bindDeep s x .i64 e a')) := rfl

/-- A live entry of `v` in `ctxKill γ x` forces `v ≠ x`: the kill
flips every entry of `x` itself to unconsumed. -/
theorem ctxKill_alive_ne (γ : Ctx2) (v x : Var) (t : Ty) (c : Bool)
    (h : (v, t, c) ∈ ctxKill γ x) (hc : c = true) : v ≠ x := by
  intro he
  rw [he] at h
  have hd := ctxKill_dead γ x t c h
  rw [hc] at hd
  exact absurd hd (by simp)

/- ### Theorem 3, Batch F: the scope case

The scope statement runs the block, sweeps the block-local names
(the A3 auto-drops), and pops them. The checker's scope rule maps
the context through `γ1`'s consumption flags: outer entries keep
their type, their consumption follows the block's verdict. The
preservation proof combines the induction hypothesis for `b` with
the sweep invariant (`sweep_inv`): the sweep only touches block-local
names, so every outer entry's invariant clause survives verbatim. -/

theorem lookup_some_of_mem (γ : Ctx2) (v : Var) (t : Ty) (c : Bool)
    (h : (v, t, c) ∈ γ) : γ.lookup v ≠ none := by
  induction γ with
  | nil => exact absurd h (by simp)
  | cons g tl ih =>
      rw [List.mem_cons] at h
      rcases h with hge | htl
      · have hg : g = (v, t, c) := hge.symm
        subst hg
        simp only [List.lookup, beq_refl_var v]
        exact fun hc => by cases hc
      · simp only [List.lookup]
        cases hbe : v == g.1 with
        | true => exact fun hc => by cases hc
        | false => exact ih htl

theorem contains_of_lookup (l : Binds) (v : Var)
    (h : l.lookup v ≠ none) : (l.map (·.1)).contains v = true := by
  induction l with
  | nil => rw [List.lookup_nil] at h; exact absurd h (by simp)
  | cons b tl ih =>
      simp only [List.map_cons, List.lookup, List.contains_cons] at h ⊢
      cases hbe : v == b.1 with
      | true => simp only [hbe, Bool.true_or]
      | false =>
          simp only [hbe, Bool.false_or] at h ⊢
          exact ih h

theorem contains_mem_of (l : Binds) (v : Var)
    (h : (l.map (·.1)).contains v = true) : ∃ b, b ∈ l ∧ b.1 = v := by
  rw [List.contains_iff_exists_mem_beq] at h
  obtain ⟨x, hx, hbe⟩ := h
  have hvx : v = x := beq_iff_eq.mp hbe
  rw [List.mem_map] at hx
  obtain ⟨b, hb, hbx⟩ := hx
  exact ⟨b, hb, hbx.trans hvx.symm⟩

theorem execB_scope_eq (r : Regime) (s : State) (b : Stmt) :
    execB r s (.scope b) =
      (execB r s b).bind (fun s1 =>
        (sweep r s1
          (List.map (fun (w : Var × Ty × Addr × Own) => w.1) (s1.binds.filter
            (fun (e : Var × Ty × Addr × Own) =>
              !((s.binds.map (fun (w : Var × Ty × Addr × Own) => w.1)).contains e.1))))).bind
        (fun s2 =>
          pure { s2 with binds :=
            s2.binds.filter (fun e => (s.binds.map (fun w => w.1)).contains e.1) })) := by
  rfl

theorem sgl_of_ctxInv (γ : Ctx2) (s : State) (hinv : CtxInv γ s) : SglEntry γ := by
  obtain ⟨hA, -, -, -, -, -⟩ := hinv
  intro v t1 c1 t2 c2 h1 h2
  have e1 := hA v t1 c1 h1
  have e2 := hA v t2 c2 h2
  cases hl : s.binds.lookup v with
  | none => simp only [hl] at e1
  | some q =>
      obtain ⟨t1', a1, o1⟩ := q
      simp only [hl] at e1 e2
      exact e1.1.symm.trans e2.1

theorem execB_preserves_scope (γ γ'' : Ctx2) (s : State) (b : Stmt)
    (h : tcheck2 γ (.scope b) = some γ'') (hinv : CtxInv γ s)
    (ih : ∀ (γ' γ2 : Ctx2) (s' : State), tcheck2 γ' b = some γ2 → CtxInv γ' s' →
      ∃ s'', execB freeReal s' b = .ok s'' ∧ CtxInv γ2 s'') :
    ∃ s', execB freeReal s (.scope b) = .ok s' ∧ CtxInv γ'' s' := by
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hinv
  have hsgγ : SglEntry γ := sgl_of_ctxInv γ s ⟨hA, hB, hC, hD, hE, hF⟩
  simp only [tcheck2] at h
  split at h
  · exact absurd h (by simp)
  · rename_i γ1 ht
    injection h with hγ''
    subst hγ''
    have hsg1 : SglEntry γ1 := tcheck2_sgl b γ γ1 ht hsgγ
    obtain ⟨s1, hr1, hinv1⟩ := ih γ γ1 s ht ⟨hA, hB, hC, hD, hE, hF⟩
    obtain ⟨hA1, hB1, hC1, hD1, hE1, hF1⟩ := hinv1
    -- the scope map preserves names and types
    have hf : ∀ g : Var × Ty × Bool,
        ((fun (g : Var × Ty × Bool) => match γ1.lookup g.1 with
            | some (_, c') => (g.1, g.2.1, c')
            | none => g) g).1 = g.1 ∧
        ((fun (g : Var × Ty × Bool) => match γ1.lookup g.1 with
            | some (_, c') => (g.1, g.2.1, c')
            | none => g) g).2.1 = g.2.1 := by
      intro g
      show ((match γ1.lookup g.1 with
          | some (_, c') => (g.1, g.2.1, c')
          | none => g) : Var × Ty × Bool).1 = g.1 ∧
        ((match γ1.lookup g.1 with
          | some (_, c') => (g.1, g.2.1, c')
          | none => g) : Var × Ty × Bool).2.1 = g.2.1
      cases hl : γ1.lookup g.1 with
      | none => exact ⟨rfl, rfl⟩
      | some q => obtain ⟨_, _⟩ := q; exact ⟨rfl, rfl⟩
    -- every γ''-entry is a γ1-entry (checker survival + flag propagation)
    have hmem1 : ∀ v t c, (v, t, c) ∈ γ.map
        (fun (g : Var × Ty × Bool) => match γ1.lookup g.1 with
          | some (_, c') => (g.1, g.2.1, c') | none => g) → (v, t, c) ∈ γ1 := by
      intro v t c hm
      obtain ⟨c₀, hγ⟩ := ctxMap_mem γ
        (fun (g : Var × Ty × Bool) => match γ1.lookup g.1 with
          | some (_, c') => (g.1, g.2.1, c') | none => g) hf v t c hm
      obtain ⟨c₁, h1⟩ := tcheck2_mem_type b γ γ1 ht hsgγ v t c₀ hγ
      have hne : γ1.lookup v ≠ none := lookup_some_of_mem γ1 v t c₁ h1
      cases hl : γ1.lookup v with
      | none => exact absurd hl hne
      | some q =>
          obtain ⟨tL, cL⟩ := q
          have hmL : (v, tL, cL) ∈ γ1 := ctxLookup_mem' γ1 v tL cL hl
          have htL : tL = t := hsg1 v tL cL t c₁ hmL h1
          rw [htL] at hl hmL
          rw [List.mem_map] at hm
          obtain ⟨g, hg, hfab⟩ := hm
          have hg1 : g.1 = v := (hf g).1.symm.trans (congrArg Prod.fst hfab)
          have hg2 : g.2.1 = t :=
            (hf g).2.symm.trans (congrArg Prod.fst (congrArg Prod.snd hfab))
          have hfg : (match γ1.lookup g.1 with
              | some (_, c') => ((g.1, g.2.1, c') : Var × Ty × Bool)
              | none => g) = (v, t, cL) := by
            rw [show g.1 = v from hg1, show g.2.1 = t from hg2, hl]
          have heq : (v, t, cL) = (v, t, c) := hfg.symm.trans hfab
          rw [heq] at hmL
          exact hmL
    -- the sweep list and the pop filter
    have hninner : ∀ v : Var,
        ((s.binds.map (fun (w : Var × Ty × Addr × Own) => w.1)).contains v) = true →
        v ∉ List.map (fun (w : Var × Ty × Addr × Own) => w.1)
            (s1.binds.filter (fun (e : Var × Ty × Addr × Own) =>
              !((s.binds.map (fun (w : Var × Ty × Addr × Own) => w.1)).contains e.1))) := by
      intro v hc hmem
      rw [List.mem_map] at hmem
      obtain ⟨e, h2, h3⟩ := hmem
      rw [List.mem_filter] at h2
      obtain ⟨-, hpf⟩ := h2
      have hev : e.1 = v := h3
      rw [hev] at hpf
      rw [hc] at hpf
      exact absurd hpf (by simp)
    have hsw0 : ∀ w : Var, w ∈ ([] : List Var) →
        match s1.binds.lookup w with
        | some (_, _, o) => o = .dropped
        | none => True := by
      intro w hw; cases hw
    obtain ⟨s2, hr2, hfresh2, hA2, hB2, hC2, hD2⟩ :=
      sweep_inv
        (List.map (fun (w : Var × Ty × Addr × Own) => w.1)
          (s1.binds.filter (fun (e : Var × Ty × Addr × Own) =>
            !((s.binds.map (fun (w : Var × Ty × Addr × Own) => w.1)).contains e.1))))
        [] γ1 s1
        (fun v t c hm _ => hA1 v t c hm) hB1 hC1 hD1 hsw0
        (fun e he => hE1 e he)
    refine ⟨{ s2 with binds := s2.binds.filter (fun e => (s.binds.map (fun w => w.1)).contains e.1) }, ?_, ?_⟩
    · rw [execB_scope_eq, hr1]
      show (sweep freeReal s1
          (List.map (fun (w : Var × Ty × Addr × Own) => w.1)
            (s1.binds.filter (fun (e : Var × Ty × Addr × Own) =>
              !((s.binds.map (fun (w : Var × Ty × Addr × Own) => w.1)).contains e.1))))).bind
        (fun s2 => pure { s2 with binds := s2.binds.filter (fun e => (s.binds.map (fun (w : Var × Ty × Addr × Own) => w.1)).contains e.1) }) =
        Except.ok { s2 with binds := s2.binds.filter (fun e => (s.binds.map (fun (w : Var × Ty × Addr × Own) => w.1)).contains e.1) }
      rw [hr2]
      rfl
    · -- the pop filter keeps every γ-tracked name
      have hkeep : ∀ v : Var, ((s.binds.map (fun (w : Var × Ty × Addr × Own) => w.1)).contains v) = true →
          ({ s2 with binds := s2.binds.filter (fun e => (s.binds.map (fun (w : Var × Ty × Addr × Own) => w.1)).contains e.1) }).binds.lookup v = s2.binds.lookup v := by
        intro v hc
        exact filter_contains_lookup s2.binds
          (s.binds.map (fun (w : Var × Ty × Addr × Own) => w.1)) v hc
      have haddr : ∀ v : Var, ((s.binds.map (fun (w : Var × Ty × Addr × Own) => w.1)).contains v) = true →
          ({ s2 with binds := s2.binds.filter (fun e => (s.binds.map (fun (w : Var × Ty × Addr × Own) => w.1)).contains e.1) }).addrOf v = s2.addrOf v := by
        intro v hc
        unfold State.addrOf lookupAddr
        rw [hkeep v hc]
      have hpre_of : ∀ v t c, (v, t, c) ∈ γ →
          (s.binds.map (fun (w : Var × Ty × Addr × Own) => w.1)).contains v = true := by
        intro v t c hm
        have hf0 := hA v t c hm
        have hne : s.binds.lookup v ≠ none := by
          cases hl : s.binds.lookup v with
          | none => rw [hl] at hf0; exact fun _ => hf0
          | some q => exact fun hc => by cases hc
        exact contains_of_lookup s.binds v hne
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- (A): per-name facts transfer from s2 through the filter
        intro v t c hm
        have hm1 := hmem1 v t c hm
        obtain ⟨c₀, hγ⟩ := ctxMap_mem γ
          (fun (g : Var × Ty × Bool) => match γ1.lookup g.1 with
            | some (_, c') => (g.1, g.2.1, c') | none => g) hf v t c hm
        have hpre := hpre_of v t c₀ hγ
        have hfacts := hA2 v t c hm1 (fun h => absurd h (by simp)) (hninner v hpre)
        rw [hkeep v hpre]
        exact hfacts
      · -- (B): distinct live names stay at distinct addresses
        intro v1 t1 c1 v2 t2 c2 hm1 hm2 hvne hdrop hc1 hc2
        have ha1 := hmem1 v1 t1 c1 hm1
        have ha2 := hmem1 v2 t2 c2 hm2
        have hne := hB2 v1 t1 c1 v2 t2 c2 ha1 ha2 hvne hdrop hc1 hc2
        obtain ⟨c₀, hγ⟩ := ctxMap_mem γ
          (fun (g : Var × Ty × Bool) => match γ1.lookup g.1 with
            | some (_, c') => (g.1, g.2.1, c') | none => g) hf v1 t1 c1 hm1
        have hp1 := hpre_of v1 t1 c₀ hγ
        obtain ⟨c₀', hγ'⟩ := ctxMap_mem γ
          (fun (g : Var × Ty × Bool) => match γ1.lookup g.1 with
            | some (_, c') => (g.1, g.2.1, c') | none => g) hf v2 t2 c2 hm2
        have hp2 := hpre_of v2 t2 c₀' hγ'
        intro hcon
        apply hne
        rw [← haddr v1 hp1, ← haddr v2 hp2]
        exact hcon
      · -- (C): bindings geometry is untouched by the filter
        intro e he
        rw [List.mem_filter] at he
        obtain ⟨he2, -⟩ := he
        exact hC2 e he2
      · -- (D): freed-set geometry is untouched by the filter
        intro a ha
        exact hD2 a ha
      · -- (E): every surviving binding has a γ''-entry
        intro e he
        rw [List.mem_filter] at he
        obtain ⟨he2, hcp⟩ := he
        have hcp' : (s.binds.map (fun w => w.1)).contains e.1 = true := hcp
        obtain ⟨w, hw, hw1⟩ := contains_mem_of s.binds e.1 hcp'
        obtain ⟨t, c, hgc⟩ := hE w hw
        rw [hw1] at hgc
        obtain ⟨c₀, hc₀⟩ := ctxMap_covers γ
          (fun (g : Var × Ty × Bool) => match γ1.lookup g.1 with
            | some (_, c') => (g.1, g.2.1, c') | none => g) hf e.1 t c hgc
        exact ⟨t, c₀, hc₀⟩
      · -- (F): the allocation supply never decreases
        show 3 ≤ s2.fresh
        rw [hfresh2]
        exact hF1

theorem execB_preserves : ∀ (P : Stmt) (γ γ'' : Ctx2) (s : State),
    tcheck2 γ P = some γ'' → CtxInv γ s →
    ∃ s', execB freeReal s P = .ok s' ∧ CtxInv γ'' s' := by
  intro P
  induction P with
  | skip =>
      intro γ γ'' s h hinv
      simp only [tcheck2] at h
      injection h with hγ'
      subst hγ'
      exact ⟨s, rfl, hinv⟩
  | seq a b ih1 ih2 =>
      intro γ γ'' s h hinv
      simp only [tcheck2] at h
      cases h1 : tcheck2 γ a with
      | none => rw [h1] at h; exact absurd h (by simp)
      | some γ1 =>
          rw [h1] at h
          have h2 : tcheck2 γ1 b = some γ'' := h
          obtain ⟨s1, hr1, hinv1⟩ := ih1 γ γ1 s h1 hinv
          obtain ⟨s2, hr2, hinv2⟩ := ih2 γ1 γ'' s1 h2 hinv1
          refine ⟨s2, ?_, hinv2⟩
          rw [execB_seq, hr1]
          have hb : ((Except.ok s1 : Except Viol State).bind
              (fun u => execB freeReal u b)) = execB freeReal s1 b := rfl
          rw [hb, hr2]
  | letE x t e =>
      intro γ γ'' s h hinv
      have hinv0 := hinv
      obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hinv
      simp only [tcheck2] at h
      split at h
      · rename_i hg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨⟨⟨heok, hlit⟩, hag⟩, hxf⟩ := hg
        injection h with hγ'
        subst hγ'
        have hxf' : ¬(∃ t' c, (x, t', c) ∈ γ) := by
          intro hbad
          obtain ⟨t', c', hme⟩ := hbad
          exact hxf (List.any_eq_true.mpr ⟨(x, t', c'), hme, decide_eq_true_eq.mpr rfl⟩)
        rw [execB_letE]
        cases e with
        | var v =>
            simp only [expOk2, List.any_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at heok
            obtain ⟨g, hgm, hgp⟩ := heok
            have hvm : (v, g.2.1, true) ∈ γ := by
              rw [← hgp.1, ← hgp.2]
              exact hgm
            obtain ⟨av, o, hlk, h3a, hlt, hhp, hlive, hdead⟩ :=
              ctxInv_A γ s hinv0 v g.2.1 true hvm
            obtain ⟨_, hnf0⟩ := hlive rfl
            have hnf : s.mem.isFreed av = false := by
              cases hf' : s.mem.isFreed av with
              | false => rfl
              | true => exact absurd hf' hnf0
            have hread : readExp s (.var v) = .ok (s.addrOf v) :=
              readExp_var_ok s v g.2.1 av o hlk hnf
            have hte : t = g.2.1 := by
              obtain ⟨c', hv'm⟩ := tAgree_var_mem γ v t hag
              exact inv_sgl γ s hinv0 v t c' g.2.1 true hv'm hvm
            cases htd : t.isDrop with
            | true =>
                refine ⟨(s.bind x t (s.addrOf v)).setOwn v .moved, ?_, ?_⟩
                · rw [hread]
                  simp only [bindDeep, htd]
                  rfl
                · simp only [ctxBind, bindDeep, htd]
                  exact inv_letE_var_move γ s x v t g.2.1 htd hte hxf' hvm hinv0
            | false =>
                refine ⟨s.bind x t (s.addrOf v), ?_, ?_⟩
                · rw [hread]
                  simp only [bindDeep, htd]
                  rfl
                · simp only [ctxBind, bindDeep, htd]
                  have htv : g.2.1.isDrop = false := by
                    rw [← hte]; exact htd
                  exact inv_letE_var_share γ s x v t g.2.1 htd htv hxf' hvm hinv0
        | idx v =>
            simp only [expOk2, List.any_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at heok
            obtain ⟨g, hgm, hgp⟩ := heok
            have hvm : (v, g.2.1, true) ∈ γ := by
              rw [← hgp.1.1, ← hgp.1.2]
              exact hgm
            obtain ⟨av, o, hlk, h3a, hlt, hhp, hlive, hdead⟩ :=
              ctxInv_A γ s hinv0 v g.2.1 true hvm
            obtain ⟨_, hnf0⟩ := hlive rfl
            have hnf : s.mem.isFreed av = false := by
              cases hf' : s.mem.isFreed av with
              | false => rfl
              | true => exact absurd hf' hnf0
            have hread : readExp s (.idx v) = .ok (s.addrOf v) :=
              readExp_idx_ok s v g.2.1 av o hlk hnf
            refine ⟨(allocHeap s).2.bind x t (allocHeap s).1, ?_, ?_⟩
            · rw [hread]
              rfl
            · simp only [ctxBind]
              exact inv_letE_clone γ s x t hxf' hinv0
        | lit n =>
            have hlt3 : n < 3 := by
              simp only [expLitOk, decide_eq_true_eq] at hlit
              exact hlit
            have hread : readExp s (.lit n) = .ok n :=
              readExp_lit_ok s n hlt3 (fun a' ha' => (hD a' ha').1)
            refine ⟨(allocHeap s).2.bind x t (allocHeap s).1, ?_, ?_⟩
            · rw [hread]
              rfl
            · simp only [ctxBind]
              exact inv_letE_clone γ s x t hxf' hinv0
        | alias v =>
            simp only [expOk2, List.any_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at heok
            obtain ⟨g, hgm, hgp⟩ := heok
            have hvm : (v, g.2.1, true) ∈ γ := by
              rw [← hgp.1.1, ← hgp.1.2]
              exact hgm
            obtain ⟨av, o, hlk, h3a, hlt, hhp, hlive, hdead⟩ :=
              ctxInv_A γ s hinv0 v g.2.1 true hvm
            obtain ⟨_, hnf0⟩ := hlive rfl
            have hnf : s.mem.isFreed av = false := by
              cases hf' : s.mem.isFreed av with
              | false => rfl
              | true => exact absurd hf' hnf0
            have hread : readExp s (.alias v) = .ok (s.addrOf v) :=
              readExp_alias_ok s v g.2.1 av o hlk hnf
            refine ⟨(allocHeap s).2.bind x t (allocHeap s).1, ?_, ?_⟩
            · rw [hread]
              rfl
            · simp only [ctxBind]
              exact inv_letE_clone γ s x t hxf' hinv0
      · exact absurd h (by simp)
  | assign x e =>
      intro γ γ'' s h hinv
      have hinv0 := hinv
      obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hinv
      simp only [tcheck2] at h
      split at h
      · rename_i hg1
        match hlγ : γ.lookup x with
        | none => rw [hlγ] at hg1; simp at hg1
        | some p =>
          obtain ⟨tx, ctr⟩ := p
          obtain ⟨h1, heok⟩ := Eq.mp (Bool.and_eq_true _ _) hg1
          obtain ⟨hls, hlit⟩ := Eq.mp (Bool.and_eq_true _ _) h1
          have hp : γ.lookup x = some (tx, ctr) := hlγ
          rw [hp] at h
          have h2 := h
          dsimp only at h2
          by_cases hg2 : tAgree (ctxKill γ x) e tx = true
          · rw [if_pos hg2] at h2
            injection h2 with hγ'
            subst hγ'
            have hxmem : (x, tx, ctr) ∈ γ := ctxLookup_mem' γ x tx ctr hp
            obtain ⟨a, o, hlkx, h3ax, hltx, hhpx, hlivex, hdeadx⟩ :=
              ctxInv_A γ s hinv0 x tx ctr hxmem
            have hax : s.addrOf x = a := addrOf_eq s x tx a o hlkx
            rw [execB_assign]
            simp only [hlkx]
            by_cases hd' : ((o == .owned) && tx.isDrop) = true
            · -- free fires
              have hcond : (decide (o = .owned) && tx.isDrop) = true := by
                rw [← own_beq_dec]; exact hd'
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              obtain ⟨hoxd, htd⟩ := hcond
              have hctrt : ctr = true := by
                cases ctr with
                | true => rfl
                | false =>
                    rcases hdeadx rfl with h1 | h1
                    · exact absurd hoxd (by rw [h1]; simp)
                    · exact absurd hoxd (by rw [h1]; simp)
              have hxmem_t : (x, tx, true) ∈ γ := by
                rw [← hctrt]; exact hxmem
              obtain ⟨hox2, hnf0⟩ := hlivex hctrt
              have hnf : s.mem.isFreed a = false := by
                cases hf' : s.mem.isFreed a with
                | false => rfl
                | true => exact absurd hf' hnf0
              obtain ⟨hm, hfd2⟩ := freeReal_ok s.mem a hhpx hnf
              rw [if_pos hd', hm]
              have hb : ((Except.ok (s.mem.freeMark a) : Except Viol Mem).bind
                  (fun m => (readExp { s with mem := m } e).bind
                    (fun a' => pure (bindDeep { s with mem := m } x tx e a')))) =
                (readExp { s with mem := s.mem.freeMark a } e).bind
                  (fun a' => pure (bindDeep { s with mem := s.mem.freeMark a } x tx e a')) := rfl
              rw [hb]
              have hD1f : ∀ a₁, a₁ ∈ ({ s with mem := s.mem.freeMark a }).mem.freed →
                  3 ≤ a₁ ∧ a₁ < s.fresh ∧ s.mem.storageOf a₁ = .heap := by
                intro a₁ ha₁
                have hfd' : ({ s with mem := s.mem.freeMark a }).mem.freed
                  = a :: s.mem.freed := rfl
                rw [hfd', List.mem_cons] at ha₁
                rcases ha₁ with h1 | hm'
                · rw [h1]; exact ⟨h3ax, hltx, hhpx⟩
                · exact hD a₁ hm'
              have hA1f : ∀ (w : Var) (tw : Ty) (cw : Bool), (w, tw, cw) ∈ γ →
                  w ≠ x → cw = true →
                  ¬(({ s with mem := s.mem.freeMark a }).mem.isFreed (s.addrOf w)) = true := by
                intro w tw cw hw hwne hc
                obtain ⟨aw, ow, hlkw, h3w, hltw, hhw, hlivw, hdeadw⟩ :=
                  ctxInv_A γ s hinv0 w tw cw hw
                have hnfw0 : ¬(s.mem.isFreed (s.addrOf w)) = true := by
                  rw [← addrOf_eq s w tw aw ow hlkw] at hlivw
                  exact (hlivw hc).2
                have hneaw : a ≠ s.addrOf w := by
                  rw [← hax]
                  exact hB x tx true w tw cw hxmem_t hw
                    (fun hh => hwne hh.symm) (by rw [htd]; rfl) rfl hc
                intro hcon
                have hmf2 : ({ s with mem := s.mem.freeMark a }).mem
                  = s.mem.freeMark a := rfl
                rw [hmf2, Mem.isFreed, hfd2, List.contains_cons, Bool.or_eq_true] at hcon
                rcases hcon with hc1' | hc2'
                · exact hneaw (beq_iff_eq.mp hc1').symm
                · exact hnfw0 hc2'
              have hA1s : ∀ (w : Var) (tw : Ty) (cw : Bool), (w, tw, cw) ∈ γ →
                  w ≠ x → cw = true → ¬(s.mem.isFreed (s.addrOf w)) = true := by
                intro w tw cw hw _ hc
                obtain ⟨aw, ow, hlkw, h3w, hltw, hhw, hlivw, hdeadw⟩ :=
                  ctxInv_A γ s hinv0 w tw cw hw
                rw [← addrOf_eq s w tw aw ow hlkw] at hlivw
                exact (hlivw hc).2
              cases e with
              | var v =>
                  simp only [expOk2, List.any_eq_true, Bool.and_eq_true,
                    decide_eq_true_eq] at heok
                  obtain ⟨g, hgm, hgp⟩ := heok
                  have hvm' : (v, g.2.1, true) ∈ ctxKill γ x := by
                    rw [← hgp.1, ← hgp.2]; exact hgm
                  have hvx : v ≠ x := ctxKill_alive_ne γ v x g.2.1 true hvm' rfl
                  have hvm : (v, g.2.1, true) ∈ γ :=
                    ctxKill_mem_ne γ v x g.2.1 true hvm' hvx
                  obtain ⟨cv, hcv⟩ := tAgree_var_mem (ctxKill γ x) v tx hg2
                  have hvm2 : (v, tx, cv) ∈ γ := ctxKill_mem_ne γ v x tx cv hcv hvx
                  have htv : tx = g.2.1 :=
                    by
                      have h9 := inv_sgl γ s hinv0 v tx cv g.2.1 true hvm2 hvm
                      exact h9
                  have hmem_v : (v, g.2.1, true) ∈ γ := hvm
                  obtain ⟨av, ov, hlkv, h3v, hltv, hhv, hlivev, hdeadv⟩ :=
                    ctxInv_A γ s hinv0 v g.2.1 true hmem_v
                  have hnfvc : ¬(s.mem.isFreed (s.addrOf v)) = true := by
                    rw [← addrOf_eq s v g.2.1 av ov hlkv] at hlivev
                    exact (hlivev rfl).2
                  have hneva' : a ≠ s.addrOf v := by
                    rw [← hax]
                    exact hB x tx true v g.2.1 true hxmem_t hmem_v
                      (fun hh => hvx hh.symm) (by rw [htd]; rfl) rfl rfl
                  have hnfv : ({ s with mem := s.mem.freeMark a }).mem.isFreed
                      av = false := by
                    rw [← addrOf_eq s v g.2.1 av ov hlkv]
                    have hmf2 : ({ s with mem := s.mem.freeMark a }).mem
                      = s.mem.freeMark a := rfl
                    rw [hmf2, Mem.isFreed, hfd2, List.contains_cons]
                    have hbeqf : (s.addrOf v == a) = false := by
                      cases hcmp : (s.addrOf v == a) with
                      | false => rfl
                      | true => exact absurd (beq_iff_eq.mp hcmp).symm hneva'
                    rw [hbeqf, Bool.false_or]
                    cases hb2 : s.mem.freed.contains (s.addrOf v) with
                    | false => rfl
                    | true => exact absurd hb2 hnfvc
                  refine ⟨(({ s with mem := s.mem.freeMark a }).bind x tx
                    (s.addrOf v)).setOwn v .moved, ?_, ?_⟩
                  · rw [readExp_var_ok ({ s with mem := s.mem.freeMark a }) v g.2.1
                      av ov hlkv hnfv]
                    simp only [bindDeep, htd]
                    rfl
                  · simp only [ctxBind, htd]
                    exact inv_assign_move_free γ s x v tx g.2.1 a htd htv
                      (Ne.symm hvx) hax hxmem_t hmem_v hinv0
              | idx v =>
                  simp only [expOk2, List.any_eq_true, Bool.and_eq_true,
                    decide_eq_true_eq] at heok
                  obtain ⟨g, hgm, hgp⟩ := heok
                  have hvm' : (v, g.2.1, true) ∈ ctxKill γ x := by
                    rw [← hgp.1.1, ← hgp.1.2]; exact hgm
                  have hvx : v ≠ x := ctxKill_alive_ne γ v x g.2.1 true hvm' rfl
                  have hmem_v : (v, g.2.1, true) ∈ γ :=
                    ctxKill_mem_ne γ v x g.2.1 true hvm' hvx
                  obtain ⟨av, ov, hlkv, h3v, hltv, hhv, hlivev, hdeadv⟩ :=
                    ctxInv_A γ s hinv0 v g.2.1 true hmem_v
                  have hnfvc : ¬(s.mem.isFreed (s.addrOf v)) = true := by
                    rw [← addrOf_eq s v g.2.1 av ov hlkv] at hlivev
                    exact (hlivev rfl).2
                  have hneva' : a ≠ s.addrOf v := by
                    rw [← hax]
                    exact hB x tx true v g.2.1 true hxmem_t hmem_v
                      (fun hh => hvx hh.symm) (by rw [htd]; rfl) rfl rfl
                  have hnfv : ({ s with mem := s.mem.freeMark a }).mem.isFreed
                      av = false := by
                    rw [← addrOf_eq s v g.2.1 av ov hlkv]
                    have hmf2 : ({ s with mem := s.mem.freeMark a }).mem
                      = s.mem.freeMark a := rfl
                    rw [hmf2, Mem.isFreed, hfd2, List.contains_cons]
                    have hbeqf : (s.addrOf v == a) = false := by
                      cases hcmp : (s.addrOf v == a) with
                      | false => rfl
                      | true => exact absurd (beq_iff_eq.mp hcmp).symm hneva'
                    rw [hbeqf, Bool.false_or]
                    cases hb2 : s.mem.freed.contains (s.addrOf v) with
                    | false => rfl
                    | true => exact absurd hb2 hnfvc
                  refine ⟨(allocHeap { s with mem := s.mem.freeMark a }).2.bind x tx
                    (allocHeap { s with mem := s.mem.freeMark a }).1, ?_, ?_⟩
                  · rw [readExp_idx_ok ({ s with mem := s.mem.freeMark a }) v g.2.1
                      av ov hlkv hnfv]
                    rfl
                  · simp only [ctxBind]
                    exact inv_assign_clone γ s ({ s with mem := s.mem.freeMark a })
                      x tx hinv0 rfl rfl (fun a' => rfl) hD1f hA1f
              | lit n =>
                  simp only [expLitOk, decide_eq_true_eq] at hlit
                  have hD' : ∀ x₁, x₁ ∈ ({ s with mem := s.mem.freeMark a }).mem.freed →
                    3 ≤ x₁ := by
                    intro x₁ hx₁
                    have hfd' : ({ s with mem := s.mem.freeMark a }).mem.freed
                      = a :: s.mem.freed := rfl
                    rw [hfd', List.mem_cons] at hx₁
                    rcases hx₁ with h1 | hm'
                    · rw [h1]; exact h3ax
                    · exact (hD x₁ hm').1
                  refine ⟨(allocHeap { s with mem := s.mem.freeMark a }).2.bind x tx
                    (allocHeap { s with mem := s.mem.freeMark a }).1, ?_, ?_⟩
                  · rw [readExp_lit_ok ({ s with mem := s.mem.freeMark a }) n hlit hD']
                    rfl
                  · simp only [ctxBind]
                    exact inv_assign_clone γ s ({ s with mem := s.mem.freeMark a })
                      x tx hinv0 rfl rfl (fun a' => rfl) hD1f hA1f
              | alias v =>
                  simp only [expOk2, List.any_eq_true, Bool.and_eq_true,
                    decide_eq_true_eq] at heok
                  obtain ⟨g, hgm, hgp⟩ := heok
                  have hvm' : (v, g.2.1, true) ∈ ctxKill γ x := by
                    rw [← hgp.1.1, ← hgp.1.2]; exact hgm
                  have hvx : v ≠ x := ctxKill_alive_ne γ v x g.2.1 true hvm' rfl
                  have hmem_v : (v, g.2.1, true) ∈ γ :=
                    ctxKill_mem_ne γ v x g.2.1 true hvm' hvx
                  obtain ⟨av, ov, hlkv, h3v, hltv, hhv, hlivev, hdeadv⟩ :=
                    ctxInv_A γ s hinv0 v g.2.1 true hmem_v
                  have hnfvc : ¬(s.mem.isFreed (s.addrOf v)) = true := by
                    rw [← addrOf_eq s v g.2.1 av ov hlkv] at hlivev
                    exact (hlivev rfl).2
                  have hneva' : a ≠ s.addrOf v := by
                    rw [← hax]
                    exact hB x tx true v g.2.1 true hxmem_t hmem_v
                      (fun hh => hvx hh.symm) (by rw [htd]; rfl) rfl rfl
                  have hnfv : ({ s with mem := s.mem.freeMark a }).mem.isFreed
                      av = false := by
                    rw [← addrOf_eq s v g.2.1 av ov hlkv]
                    have hmf2 : ({ s with mem := s.mem.freeMark a }).mem
                      = s.mem.freeMark a := rfl
                    rw [hmf2, Mem.isFreed, hfd2, List.contains_cons]
                    have hbeqf : (s.addrOf v == a) = false := by
                      cases hcmp : (s.addrOf v == a) with
                      | false => rfl
                      | true => exact absurd (beq_iff_eq.mp hcmp).symm hneva'
                    rw [hbeqf, Bool.false_or]
                    cases hb2 : s.mem.freed.contains (s.addrOf v) with
                    | false => rfl
                    | true => exact absurd hb2 hnfvc
                  refine ⟨(allocHeap { s with mem := s.mem.freeMark a }).2.bind x tx
                    (allocHeap { s with mem := s.mem.freeMark a }).1, ?_, ?_⟩
                  · rw [readExp_alias_ok ({ s with mem := s.mem.freeMark a }) v g.2.1
                      av ov hlkv hnfv]
                    rfl
                  · simp only [ctxBind]
                    exact inv_assign_clone γ s ({ s with mem := s.mem.freeMark a })
                      x tx hinv0 rfl rfl (fun a' => rfl) hD1f hA1f
            · -- no free fires
              rw [if_neg hd']
              have hA1s : ∀ (w : Var) (tw : Ty) (cw : Bool), (w, tw, cw) ∈ γ →
                  w ≠ x → cw = true → ¬(s.mem.isFreed (s.addrOf w)) = true := by
                intro w tw cw hw _ hc
                obtain ⟨aw, ow, hlkw, h3w, hltw, hhw, hlivw, hdeadw⟩ :=
                  ctxInv_A γ s hinv0 w tw cw hw
                rw [← addrOf_eq s w tw aw ow hlkw] at hlivw
                exact (hlivw hc).2
              cases e with
              | var v =>
                  simp only [expOk2, List.any_eq_true, Bool.and_eq_true,
                    decide_eq_true_eq] at heok
                  obtain ⟨g, hgm, hgp⟩ := heok
                  have hvm' : (v, g.2.1, true) ∈ ctxKill γ x := by
                    rw [← hgp.1, ← hgp.2]; exact hgm
                  have hvx : v ≠ x := ctxKill_alive_ne γ v x g.2.1 true hvm' rfl
                  have hvm : (v, g.2.1, true) ∈ γ :=
                    ctxKill_mem_ne γ v x g.2.1 true hvm' hvx
                  obtain ⟨cv, hcv⟩ := tAgree_var_mem (ctxKill γ x) v tx hg2
                  have hvm2 : (v, tx, cv) ∈ γ := ctxKill_mem_ne γ v x tx cv hcv hvx
                  have htv : tx = g.2.1 :=
                    by
                      have h9 := inv_sgl γ s hinv0 v tx cv g.2.1 true hvm2 hvm
                      exact h9
                  have hmem_v : (v, g.2.1, true) ∈ γ := hvm
                  obtain ⟨av, ov, hlkv, h3v, hltv, hhv, hlivev, hdeadv⟩ :=
                    ctxInv_A γ s hinv0 v g.2.1 true hmem_v
                  have hnfvc : ¬(s.mem.isFreed (s.addrOf v)) = true := by
                    rw [← addrOf_eq s v g.2.1 av ov hlkv] at hlivev
                    exact (hlivev rfl).2
                  have hnfva : s.mem.isFreed av = false := by
                    rw [← addrOf_eq s v g.2.1 av ov hlkv]
                    cases hf2 : s.mem.isFreed (s.addrOf v) with
                    | false => rfl
                    | true => exact absurd hf2 hnfvc
                  by_cases hnd : tx.isDrop = true
                  · -- move without free (source already consumed)
                    refine ⟨(s.bind x tx (s.addrOf v)).setOwn v .moved, ?_, ?_⟩
                    · rw [readExp_var_ok s v g.2.1 av ov hlkv hnfva]
                      simp only [bindDeep, hnd]
                      rfl
                    · simp only [ctxBind, hnd]
                      exact inv_assign_move_nofree γ s x v tx g.2.1 hnd htv
                        (Ne.symm hvx) hmem_v hinv0
                  · -- share
                    have hndf : tx.isDrop = false := by
                      cases hb : tx.isDrop with
                      | false => rfl
                      | true => exact absurd hb hnd
                    refine ⟨s.bind x tx (s.addrOf v), ?_, ?_⟩
                    · rw [readExp_var_ok s v g.2.1 av ov hlkv hnfva]
                      simp only [bindDeep, hndf]
                      rfl
                    · simp only [ctxBind, hndf]
                      exact inv_assign_var_share γ s x v tx g.2.1 hndf htv hmem_v hinv0
              | idx v =>
                  simp only [expOk2, List.any_eq_true, Bool.and_eq_true,
                    decide_eq_true_eq] at heok
                  obtain ⟨g, hgm, hgp⟩ := heok
                  have hvm' : (v, g.2.1, true) ∈ ctxKill γ x := by
                    rw [← hgp.1.1, ← hgp.1.2]; exact hgm
                  have hvx : v ≠ x := ctxKill_alive_ne γ v x g.2.1 true hvm' rfl
                  have hmem_v : (v, g.2.1, true) ∈ γ :=
                    ctxKill_mem_ne γ v x g.2.1 true hvm' hvx
                  obtain ⟨av, ov, hlkv, h3v, hltv, hhv, hlivev, hdeadv⟩ :=
                    ctxInv_A γ s hinv0 v g.2.1 true hmem_v
                  have hnfvc : ¬(s.mem.isFreed (s.addrOf v)) = true := by
                    rw [← addrOf_eq s v g.2.1 av ov hlkv] at hlivev
                    exact (hlivev rfl).2
                  have hnfva : s.mem.isFreed av = false := by
                    rw [← addrOf_eq s v g.2.1 av ov hlkv]
                    cases hf2 : s.mem.isFreed (s.addrOf v) with
                    | false => rfl
                    | true => exact absurd hf2 hnfvc
                  refine ⟨(allocHeap s).2.bind x tx (allocHeap s).1, ?_, ?_⟩
                  · rw [readExp_idx_ok s v g.2.1 av ov hlkv hnfva]
                    rfl
                  · simp only [ctxBind]
                    exact inv_assign_clone γ s s x tx hinv0 rfl rfl
                      (fun a' => rfl) hD hA1s
              | lit n =>
                  simp only [expLitOk, decide_eq_true_eq] at hlit
                  refine ⟨(allocHeap s).2.bind x tx (allocHeap s).1, ?_, ?_⟩
                  · rw [readExp_lit_ok s n hlit (fun a₁ ha₁ => (hD a₁ ha₁).1)]
                    rfl
                  · simp only [ctxBind]
                    exact inv_assign_clone γ s s x tx hinv0 rfl rfl
                      (fun a' => rfl) hD hA1s
              | alias v =>
                  simp only [expOk2, List.any_eq_true, Bool.and_eq_true,
                    decide_eq_true_eq] at heok
                  obtain ⟨g, hgm, hgp⟩ := heok
                  have hvm' : (v, g.2.1, true) ∈ ctxKill γ x := by
                    rw [← hgp.1.1, ← hgp.1.2]; exact hgm
                  have hvx : v ≠ x := ctxKill_alive_ne γ v x g.2.1 true hvm' rfl
                  have hmem_v : (v, g.2.1, true) ∈ γ :=
                    ctxKill_mem_ne γ v x g.2.1 true hvm' hvx
                  obtain ⟨av, ov, hlkv, h3v, hltv, hhv, hlivev, hdeadv⟩ :=
                    ctxInv_A γ s hinv0 v g.2.1 true hmem_v
                  have hnfvc : ¬(s.mem.isFreed (s.addrOf v)) = true := by
                    rw [← addrOf_eq s v g.2.1 av ov hlkv] at hlivev
                    exact (hlivev rfl).2
                  have hnfva : s.mem.isFreed av = false := by
                    rw [← addrOf_eq s v g.2.1 av ov hlkv]
                    cases hf2 : s.mem.isFreed (s.addrOf v) with
                    | false => rfl
                    | true => exact absurd hf2 hnfvc
                  refine ⟨(allocHeap s).2.bind x tx (allocHeap s).1, ?_, ?_⟩
                  · rw [readExp_alias_ok s v g.2.1 av ov hlkv hnfva]
                    rfl
                  · simp only [ctxBind]
                    exact inv_assign_clone γ s s x tx hinv0 rfl rfl
                      (fun a' => rfl) hD hA1s
          · rw [if_neg hg2] at h2
            exact absurd h2 (by simp)
      · exact absurd h (by simp)
  | dropS x =>
      intro γ γ'' s h hinv
      have hinv0 := hinv
      obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hinv
      simp only [tcheck2] at h
      split at h
      · rename_i hg
        injection h with hγ'
        subst hγ'
        obtain ⟨tx, hxm⟩ : ∃ t, (x, t, true) ∈ γ := by
          simp only [List.any_eq_true] at hg
          obtain ⟨g, hgm, hgp⟩ := hg
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hgp
          have he : g.1 = x := hgp.1
          have ha : g.2.2 = true := hgp.2
          exact ⟨g.2.1, by rw [← he, ← ha]; exact hgm⟩
        obtain ⟨a, o, hlk, h3a, hlt, hhp, hlive, hdead⟩ :=
          ctxInv_A γ s hinv0 x tx true hxm
        obtain ⟨hox, hnf0⟩ := hlive rfl
        have hnf : s.mem.isFreed a = false := by
          cases hf' : s.mem.isFreed a with
          | false => rfl
          | true => exact absurd hf' hnf0
        have hax : s.addrOf x = a := addrOf_eq s x tx a o hlk
        by_cases hd : ((o == .owned) && tx.isDrop) = true
        · -- free fires
          have hdec : (decide (o = .owned) && tx.isDrop) = true := by
            rw [← own_beq_dec]; exact hd
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec
          obtain ⟨hoxd, htd⟩ := hdec
          obtain ⟨hm, hfd2⟩ := freeReal_ok s.mem a hhp hnf
          refine ⟨{ s with mem := s.mem.freeMark a } |>.setOwn x Own.dropped, ?_, ?_⟩
          · simp only [execB_dropS, hlk, hd, hm]
            rfl
          · refine inv_drop_core γ s hinv0 x tx hxm a o hlk
              ({ s with mem := s.mem.freeMark a } |>.setOwn x Own.dropped) ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · -- hs'
              intro u hu
              rw [lookup_setOwn_ne ({ s with mem := s.mem.freeMark a }) u x .dropped
                (fun hh => hu hh.symm)]
            · -- hlx
              have hbd : ({ s with mem := s.mem.freeMark a }).binds = s.binds := rfl
              rw [lookup_setOwn ({ s with mem := s.mem.freeMark a }) x x .dropped]
              trace_state
              rw [if_pos rfl]
              trace_state
              rw [hbd]
              trace_state
              simp only [hlk]
            · -- hfr
              rfl
            · -- hst
              intro b
              rfl
            · -- hbin
              intro b hbm
              obtain ⟨o', h1⟩ :=
                mem_setOwn_addr ({ s with mem := s.mem.freeMark a }) x .dropped b hbm
              exact ⟨o', h1⟩
            · -- hfd
              intro u t c hγ hu hc
              have hlu := hA u t c hγ
              cases hlu' : s.binds.lookup u with
              | none => simp only [hlu'] at hlu
              | some q =>
                  obtain ⟨t2, au, ou⟩ := q
                  simp only [hlu'] at hlu
                  obtain ⟨_, _, _, _, h5, _⟩ := hlu
                  obtain ⟨_, hnfu⟩ := h5 hc
                  have hau : s.addrOf u = au := addrOf_eq s u t2 au ou hlu'
                  have hneua : a ≠ s.addrOf u := by
                    rw [← hax]
                    exact hB x tx true u t c hxm hγ (fun hh => hu hh.symm)
                      (by rw [htd]; rfl) rfl hc
                  intro hcon
                  have hmf : (({ s with mem := s.mem.freeMark a } |>.setOwn x
                    Own.dropped)).mem = s.mem.freeMark a := rfl
                  rw [hmf, Mem.isFreed] at hcon
                  rw [hfd2, List.contains_cons, Bool.or_eq_true] at hcon
                  rcases hcon with hc1' | hc2'
                  · exact hneua (beq_iff_eq.mp hc1').symm
                  · rw [← hau] at hnfu
                    exact hnfu hc2'
            · -- hDall
              intro a₁ ha₁
              have hfd' : (({ s with mem := s.mem.freeMark a } |>.setOwn x
                Own.dropped)).mem.freed = a :: s.mem.freed := rfl
              rw [hfd', List.mem_cons] at ha₁
              rcases ha₁ with h1 | hm'
              · rw [h1]
                exact ⟨h3a, hlt, hhp⟩
              · obtain ⟨h31, h32, h33⟩ := hD a₁ hm'
                refine ⟨h31, ?_, ?_⟩
                · have hfr' : (({ s with mem := s.mem.freeMark a } |>.setOwn x
                    Own.dropped)).fresh = s.fresh := rfl
                  rw [hfr']
                  exact h32
                · exact h33
        · -- no free fires
          refine ⟨s.setOwn x .dropped, ?_, ?_⟩
          · simp only [execB_dropS, hlk]
            rw [if_neg hd]
            rfl
          · refine inv_drop_core γ s hinv0 x tx hxm a o hlk (s.setOwn x .dropped)
              ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro u hu
              rw [lookup_setOwn_ne s u x .dropped (fun hh => hu hh.symm)]
            · rw [lookup_setOwn s x x .dropped, if_pos rfl]
              simp only [hlk]
            · rfl
            · intro b
              rfl
            · intro b hbm
              obtain ⟨o', h1⟩ := mem_setOwn_addr s x .dropped b hbm
              exact ⟨o', h1⟩
            · intro u t c hγ hu hc
              have hlu := hA u t c hγ
              cases hlu' : s.binds.lookup u with
              | none => simp only [hlu'] at hlu
              | some q =>
                  obtain ⟨t2, au, ou⟩ := q
                  simp only [hlu'] at hlu
                  obtain ⟨_, _, _, _, h5, _⟩ := hlu
                  obtain ⟨_, hnfu⟩ := h5 hc
                  have hau : s.addrOf u = au := addrOf_eq s u t2 au ou hlu'
                  rw [← hau] at hnfu
                  intro hcon
                  have hmf : (s.setOwn x .dropped).mem = s.mem := rfl
                  rw [hmf] at hcon
                  exact hnfu hcon
            · intro a₁ ha₁
              obtain ⟨h31, h32, h33⟩ := hD a₁ ha₁
              exact ⟨h31, h32, h33⟩
      · -- checker contradiction: dropS of a name absent from γ cannot type-check
        exact absurd h (by simp)
  | scope b ih =>
      intro γ γ'' s h hinv
      exact execB_preserves_scope γ γ'' s b h hinv ih

end AutoDrop
