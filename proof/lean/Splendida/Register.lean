import Splendida.Fold

/-! EF01 body typing. This is a model of the three byte lanes. The full
    upper-register argument and the machine envelope are separate questions.
    A dead lane may initially contain any byte. It cannot influence an event
    or successor in an accepted program. -/
namespace Splendida.Register

inductive Reg where | input | state | temp
  deriving DecidableEq, Repr
inductive Ty where | dead | byte | bit
  deriving DecidableEq, Repr
inductive Operator where | conj | disj | xor
  deriving DecidableEq, Repr
inductive Condition where | below | ge | eq | ne | le | above
  deriving DecidableEq, Repr
inductive Arg where | reg (s : Reg) | lit (k : UInt8)
  deriving DecidableEq, Repr
inductive Expr where
  | copy (s : Reg)
  | neg (s : Reg)
  | logic (op : Operator) (s : Reg) (y : Arg)
  | test (op : Condition) (s : Reg) (y : Arg)
  deriving DecidableEq, Repr
inductive Instruction where
  | put (d : Reg) (e : Expr)
  | emit (s : Reg)
  deriving DecidableEq, Repr

abbrev File (α : Type) := Reg → α
def write {α} (f : File α) (d : Reg) (x : α) : File α :=
  fun r => if r = d then x else f r

structure Typing where
  lanes : File Ty
  spent : Bool

structure Run where
  lanes : File UInt8
  count : Nat
  adds : Nat

def start : Typing := ⟨fun r => if r = .temp then .dead else .byte, false⟩
def enter (s x scratch : UInt8) : Run :=
  ⟨fun | .input => x | .state => s | .temp => scratch, 0, 0⟩

def live (t : File Ty) (r : Reg) : Bool := decide (t r ≠ .dead)
def small (p : Bool) := if p then Ty.bit else Ty.byte

def Arg.ty (t : File Ty) : Arg → Ty
  | .reg r => t r
  | .lit k => small (decide (k.toNat < 2))

def Arg.ready (t : File Ty) : Arg → Bool
  | .reg r => live t r
  | .lit _ => true

def Arg.val (v : File UInt8) : Arg → UInt8
  | .reg r => v r
  | .lit k => k

def Expr.ready (t : File Ty) (d : Reg) : Expr → Bool
  | .copy s => live t s
  | .neg s => live t d && live t s
  | .logic _ s y | .test _ s y => live t d && live t s && y.ready t

def Expr.ty (t : File Ty) : Expr → Ty
  | .copy s => t s
  | .neg _ => .byte
  | .test .. => .bit
  | .logic op s y =>
    let l := decide (t s = .bit)
    let r := decide (y.ty t = .bit)
    small (match op with
      | .conj => l || r
      | .disj => l && r
      | .xor => (l && r) || decide (y = .reg s))

def Condition.holds (op : Condition) (x y : UInt8) : Bool :=
  match op with
  | .below => decide (x < y)
  | .ge => decide (x ≥ y)
  | .eq => x == y
  | .ne => x != y
  | .le => decide (x ≤ y)
  | .above => decide (x > y)

def Expr.val (v : File UInt8) : Expr → UInt8
  | .copy s => v s
  | .neg s => -v s
  | .test op s y => if op.holds (v s) (y.val v) then 1 else 0
  | .logic op s y => match op with
      | .conj => v s &&& y.val v
      | .disj => v s ||| y.val v
      | .xor => v s ^^^ y.val v

def inferOne (t : Typing) : Instruction → Option Typing
  | .put d e => if e.ready t.lanes d then
      some ⟨write t.lanes d (e.ty t.lanes), t.spent⟩ else none
  | .emit s => if !t.spent && decide (t.lanes s = .bit) then
      some ⟨t.lanes, true⟩ else none

def infer (t : Typing) : List Instruction → Option Typing
  | [] => some t
  | i :: p => (inferOne t i).bind fun t' => infer t' p

def typed (p : List Instruction) : Bool :=
  match infer start p with
  | some t => t.spent
  | none => false

def runOne (v : Run) : Instruction → Run
  | .put d e => {v with lanes := write v.lanes d (e.val v.lanes)}
  | .emit s => {v with count := v.count + (v.lanes s).toNat, adds := v.adds+1}

def eval (v : Run) : List Instruction → Run
  | [] => v
  | i :: p => eval (runOne v i) p

/-- Two concrete runs whose initial scratch values may differ. -/
structure Related (t : Typing) (v w : Run) : Prop where
  bounds : ∀ r, t.lanes r = .bit → (v.lanes r).toNat < 2
  reads : ∀ r, t.lanes r ≠ .dead → v.lanes r = w.lanes r
  carry : v.count = w.count
  smallCount : v.count ≤ v.adds
  once : v.adds = Fold.weight t.spent
  state : t.lanes .state ≠ .dead

variable {t : Typing} {v w : Run}

theorem small_iff (p : Bool) : small p = .bit ↔ p = true := by
  cases p <;> simp [small]

theorem arg_bound (rel : Related t v w) (y : Arg) (h : y.ty t.lanes = .bit) :
    (y.val v.lanes).toNat < 2 := by
  cases y with
  | reg r => exact rel.bounds r h
  | lit k => simpa [Arg.ty, small_iff] using h

theorem arg_read (rel : Related t v w) (y : Arg) (h : y.ready t.lanes = true) :
    y.val v.lanes = y.val w.lanes := by
  cases y with
  | lit => rfl
  | reg r => exact rel.reads r (of_decide_eq_true h)

theorem expr_bound (rel : Related t v w) (e : Expr) (h : e.ty t.lanes = .bit) :
    (e.val v.lanes).toNat < 2 := by
  cases e with
  | copy s => exact rel.bounds s h
  | neg => contradiction
  | test op s y => simp only [Expr.val]; split <;> decide
  | logic op s y =>
    cases op <;> simp only [Expr.ty, small_iff, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, Expr.val, UInt8.toNat_and, UInt8.toNat_or, UInt8.toNat_xor] at h ⊢
    · rcases h with a|b
      · exact Nat.lt_of_le_of_lt Nat.and_le_left (rel.bounds s a)
      · exact Nat.lt_of_le_of_lt Nat.and_le_right (arg_bound rel y b)
    · exact Nat.or_lt_two_pow (n:=1) (rel.bounds s h.1) (arg_bound rel y h.2)
    · rcases h with a|rfl
      · exact Nat.xor_lt_two_pow (n:=1) (rel.bounds s a.1) (arg_bound rel y a.2)
      · simp [Arg.val]

theorem expr_read (rel : Related t v w) (d : Reg) (e : Expr)
    (h : e.ready t.lanes d = true) : e.val v.lanes = e.val w.lanes := by
  cases e with
  | copy s => exact rel.reads s (of_decide_eq_true h)
  | neg s =>
    simp only [Expr.ready, Bool.and_eq_true, live, decide_eq_true_eq] at h
    simp [Expr.val,rel.reads s h.2]
  | logic op s y | test op s y =>
    simp only [Expr.ready, Bool.and_eq_true, live, decide_eq_true_eq] at h
    simp only [Expr.val, rel.reads s h.1.2, arg_read rel y h.2]

theorem expr_live (a : File Ty) (e : Expr) (d : Reg)
    (h : e.ready a d = true) : e.ty a ≠ .dead := by
  cases e with
  | copy => exact of_decide_eq_true h
  | neg | test => simp [Expr.ty]
  | logic op _ _ => cases op <;> simp only [Expr.ty,small] <;> split <;> simp

theorem preserve (h : Related t v w) (i : Instruction) (t' : Typing)
    (ok : inferOne t i = some t') :
    Related t' (runOne v i) (runOne w i) := by
  cases i with
  | put d e =>
    simp only [inferOne] at ok
    split at ok
    next valid =>
      cases ok
      refine ⟨?_, ?_, h.carry, h.smallCount, h.once, ?_⟩
      · intro r
        by_cases eq : r = d
        · subst r
          simpa [runOne, write] using expr_bound h e
        · simpa [runOne, write, eq] using h.bounds r
      · intro r
        by_cases eq : r = d
        · subst r
          simp [runOne, write, expr_read h d e valid]
        · simpa [runOne, write, eq] using h.reads r
      · by_cases eq : Reg.state = d
        · simpa [write, eq] using expr_live t.lanes e d valid
        · simpa [write, eq] using h.state
    next => contradiction
  | emit r =>
    simp only [inferOne] at ok
    split at ok
    next valid =>
      cases ok
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at valid
      have rc := h.reads r (by simp [valid.2])
      have b := h.bounds r valid.2
      have c : v.adds = 0 := by rw [h.once, valid.1]; rfl
      refine ⟨h.bounds, h.reads, ?_, ?_, ?_, h.state⟩
      · simp [runOne, rc, h.carry]
      · have n := h.smallCount
        simp only [runOne]
        omega
      · simp [runOne, c, Fold.weight]
    next => contradiction

theorem progress (h : Related t v w) (p : List Instruction) (t' : Typing)
    (ok : infer t p = some t') :
    Related t' (eval v p) (eval w p) := by
  induction p generalizing t v w with
  | nil =>
    cases ok
    exact h
  | cons i p ih =>
    simp only [infer] at ok
    cases ho : inferOne t i with
    | none => simp [ho] at ok
    | some u =>
      rw [ho] at ok
      exact ih (preserve h i u ho) ok

theorem enter_related (s x j k : UInt8) :
    Related start (enter s x j) (enter s x k) := by
  constructor
  · intro r; cases r <;> simp [start]
  · intro r; cases r <;> simp [start, enter]
  · rfl
  · exact Nat.le_refl _
  · rfl
  · simp [start]

/-- One add of exactly 0 or 1. Neither that result nor the next state
    depends on any initial value of the scratch byte. -/
theorem sound {p : List Instruction} (ok : typed p = true) (s x j k : UInt8) :
    let a := eval (enter s x j) p
    let b := eval (enter s x k) p
    a.adds = 1 ∧ a.count ≤ 1 ∧ a.count = b.count ∧ a.lanes .state = b.lanes .state := by
  cases hi : infer start p with
  | none => simp [typed, hi] at ok
  | some t =>
    simp only [typed, hi] at ok
    have h := progress (enter_related s x j k) p t hi
    have one : (eval (enter s x j) p).adds = 1 := by rw [h.once, ok]; rfl
    exact ⟨one,Nat.le_trans h.smallCount (Nat.le_of_eq one),h.carry,h.reads .state h.state⟩

def step (p : List Instruction) : Fold.Step UInt8 :=
  fun s x =>
    let result := eval (enter s x 0) p
    (result.lanes .state, decide (result.count = 1))

theorem exact_event {p : List Instruction} (ok : typed p = true) (s x j : UInt8) :
    let a := eval (enter s x j) p
    (a.lanes .state, a.count) = ((step p s x).1, Fold.weight (step p s x).2) := by
  obtain ⟨_, b, c, d⟩ := sound ok s x j 0
  simp only [step, d, c]
  congr 1
  by_cases evt : (eval (enter s x 0) p).count = 1
  · simp [evt, Fold.weight]
  · have z : (eval (enter s x 0) p).count = 0 := by omega
    simp [z, Fold.weight]

#print axioms sound
#print axioms exact_event

end Splendida.Register
