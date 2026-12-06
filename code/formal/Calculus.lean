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
    if b.1 == v then (b.1, b.2.1, b.2.2.1, o) else b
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
  | .var v => (s.bind x t a).setOwn v .moved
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
      if o == .owned && t.isDrop then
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
      let m ← r s.mem (s.addrOf x)
      pure ({ s with mem := m } |>.setOwn x .dropped)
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
  | .var v => γ.any (fun g => g.1 == v)
  | .idx v => γ.any (fun g => g.1 == v && g.2 == .lst)
  | .alias v => γ.any (fun g => g.1 == v && g.2.isDrop)
  | .lit _ => true

/-- Type checking: thread the context, accept aggregate reads.
Shadowing does not occur in this fragment. -/
def tcheck (γ : List (Var × Ty)) : Stmt → Option (List (Var × Ty))
  | .skip => some γ
  | .letE x t e => if expOk γ e then some ((x, t) :: γ) else none
  | .assign x e => if expOk γ e && γ.any (fun g => g.1 == x) then some γ else none
  | .dropS x => if γ.any (fun g => g.1 == x) then some γ else none
  | .seq a b => do let γ1 ← tcheck γ a; tcheck γ1 b
  | .scope b => tcheck γ b   -- block-local names: the checker keeps
                             -- them (they cannot escape; harmless)

def wellTyped (P : Stmt) : Bool := (tcheck [] P).isSome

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
  cases e <;> rfl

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
      refine ⟨State.setOwn s x .dropped, ?_, setOwn_mem s x .dropped⟩
      simp only [exec, freeLeak_ok, bind_ok]
      rfl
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
      let m ← r s.mem (s.addrOf x)
      pure ({ s with mem := m } |>.setOwn x .dropped)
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
      let m ← r s.mem (s.addrOf x)
      pure ({ s with mem := m } |>.setOwn x .dropped)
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
  | .var v => (s.bind x t a).setOwn v .moved  -- move: no copy
  | _ => (allocHeap s).2.bind x t (allocHeap s).1  -- construct: clone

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
      let m ← r s.mem (s.addrOf x)
      pure ({ s with mem := m } |>.setOwn x .dropped)
  | .scope b => do
      let pre := (s.binds.map (·.1))
      let s1 ← execB r s b
      let inner := (s1.binds.filter (fun e => !(pre.contains e.1))).map (·.1)
      sweep r s1 inner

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

def bindRC (s : State) (x : Var) (t : Ty) (e : Exp) (a : Addr) : State :=
  match e with
  | .var v => (s.bind x t a).setOwn v .moved  -- move: transfer, no count
  | _ => (s.bind x t a).incRC a               -- construct: new owner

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
          let m ← r s.mem a
          let a' ← readExp { s with mem := m } e
          pure (bindRC { s with mem := m } x t e a')
        else
          let a' ← readExp s e
          pure (bindRC s x t e a')
      | none =>
          let a' ← readExp s e
          pure (bindRC s x .i64 e a')
  | .dropS x => do
      let m ← r s.mem (s.addrOf x)
      pure ({ s with mem := m } |>.setOwn x .dropped)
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

end AutoDrop
