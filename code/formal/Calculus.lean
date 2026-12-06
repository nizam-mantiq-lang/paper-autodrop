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
element read `l[i]` (A2 territory — the family's origin), and a
literal (fresh storage; the only genuinely owned origin). -/
inductive Exp where
  | var : Var → Exp
  | idx : Var → Exp
  | lit : Addr → Exp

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

/-- Ownership state of a binding. -/
inductive Own where
  | owned : Own
  | moved : Own
  | dropped : Own
  deriving BEq, Repr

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
deriving instance DecidableEq for Ty, Storage, Own, Mem, State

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
      else sweep r s rest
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

def state0 : State := { binds := [], mem := mem0 }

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

/-- Theorem 1c (A1 control): the same program shape over HEAP
storage through a variable move is memory-safe. A1 and A3 are
innocent; the hole is A2 (shallow reads) plus the missing static
ownership class. The witness is PC's actual final machine state:
`b` dropped (buffer 1 freed once), `a` moved (its drop suppressed),
freed set exactly [1] — no violation raised. -/
theorem thm1c : exec freeReal state0 PC =
    .ok { binds := [("b", .str, 1, .dropped), ("a", .str, 1, .moved)],
          mem := { storage := [(1, .heap)], freed := [1] } } := by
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

end AutoDrop
