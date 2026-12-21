import Splendida.Register

/-! Preserve the ordinary byte rules by adding only closed, total operations
    on the two live bytes. The additional register and flags are local to an
    individual operation. The parser chooses the operations, never the proof. -/
namespace Splendida.RegisterRule
open Register

/-- The output sort determines the possible new values. A Bool cannot
    covertly produce an arbitrary increment. -/
inductive Extra where
  | byte (dest : Reg) (f : UInt8 → UInt8 → UInt8)
  | bit  (dest : Reg) (f : UInt8 → UInt8 → Bool)

def Extra.dst : Extra → Reg
  | .byte d _ | .bit d _ => d

def Extra.ty : Extra → Ty
  | .byte _ _ => .byte
  | .bit _ _ => .bit

def Extra.out (x y : UInt8) : Extra → UInt8
  | .byte _ f => f x y
  | .bit _ f => if f x y then 1 else 0

def Extra.put (e : Extra) (v : Run) : Run :=
  {v with lanes := write v.lanes e.dst (e.out (v.lanes .input) (v.lanes .state))}

theorem narrow (e : Extra) (x s : UInt8) (h : e.ty = .bit) :
    (e.out x s).toNat < 2 := by
  cases e with
  | byte => contradiction
  | bit => simp only [Extra.out]; split <;> decide

inductive Rule where
  | base (i : Instruction)
  | extra (e : Extra)

def apply (v : Run) : Rule → Run
  | .base i => runOne v i
  | .extra e => e.put v

def advance (t : Typing) : Rule → Option Typing
  | .base i => inferOne t i
  | .extra e =>
    if live t.lanes .input then some {t with lanes := write t.lanes e.dst e.ty}
    else none

variable {t : Typing} {v w : Run}

theorem preserve (h : Related t v w) (r : Rule) (u : Typing)
    (ok : advance t r = some u) : Related u (apply v r) (apply w r) := by
  cases r with
  | base i => exact Register.preserve h i u ok
  | extra e =>
    simp only [advance] at ok
    split at ok
    next hx =>
      cases ok
      have xv := h.reads .input (of_decide_eq_true hx)
      have sv := h.reads .state h.state
      refine ⟨?_,?_,h.carry,h.smallCount,h.once,?_⟩
      · intro j bit
        by_cases eq : j = e.dst
        · simp only [write, if_pos eq] at bit
          simpa only [apply, Extra.put, write, if_pos eq] using
            narrow e (v.lanes .input) (v.lanes .state) bit
        · simpa only [apply, Extra.put, write, if_neg eq] using
            h.bounds j (by simpa only [write, if_neg eq] using bit)
      · intro j read
        by_cases eq : j = e.dst
        · simp only [apply, Extra.put, write, if_pos eq, xv, sv]
        · simpa only [apply, Extra.put, write, if_neg eq] using
            h.reads j (by simpa only [write, if_neg eq] using read)
      · by_cases eq : Reg.state = e.dst
        · simp only [write, if_pos eq]
          cases e <;> simp [Extra.ty]
        · simpa only [write, if_neg eq] using h.state
    next => contradiction

def typeOf (t : Typing) : List Rule → Option Typing
  | [] => some t
  | i :: p => (advance t i).bind fun u => typeOf u p

def typed (p : List Rule) : Bool :=
  match typeOf start p with
  | some t => t.spent
  | none => false

def run (v : Run) : List Rule → Run
  | [] => v
  | i :: p => run (apply v i) p

theorem progress (h : Related t v w) (p : List Rule) (u : Typing)
    (ok : typeOf t p = some u) : Related u (run v p) (run w p) := by
  induction p generalizing t v w with
  | nil => cases ok; exact h
  | cons i p ih =>
    simp only [typeOf] at ok
    cases hi : advance t i with
    | none => simp [hi] at ok
    | some t' =>
      rw [hi] at ok
      exact ih (preserve h i t' hi) ok

def step (p : List Rule) : Fold.Step UInt8 :=
  fun s x =>
    let v := run (enter s x 0) p
    (v.lanes .state, decide (v.count = 1))

theorem sound {p : List Rule} (ok : typed p = true) (s x j : UInt8) :
    let a := run (enter s x j) p
    a.adds = 1 ∧ a.count ≤ 1 ∧
    (a.lanes .state, a.count) = ((step p s x).1, Fold.weight (step p s x).2) := by
  cases hi : typeOf start p with
  | none => simp [typed, hi] at ok
  | some u =>
    simp only [typed, hi] at ok
    have h := progress (enter_related s x j 0) p u hi
    have one : (run (enter s x j) p).adds = 1 := by rw [h.once, ok]; rfl
    have small := Nat.le_trans h.smallCount (Nat.le_of_eq one)
    refine ⟨one, small, ?_⟩
    simp only [step, h.reads .state h.state, h.carry]
    congr 1
    by_cases evt : (run (enter s x 0) p).count = 1
    · simp [evt, Fold.weight]
    · have c := h.carry
      have z : (run (enter s x 0) p).count = 0 := by omega
      simp [z, Fold.weight]

#print axioms sound
end Splendida.RegisterRule
