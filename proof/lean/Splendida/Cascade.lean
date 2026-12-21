import Splendida.Representation

/-! A synchronous cascade. Each byte reaches both machines exactly once.
    The left machine's event selects the right rule on the SAME byte.
    The quotient forgets some pairs. No inverse is assumed. -/
namespace Splendida.Cascade
open Traverse Representation

structure Circuit where
  left : Spec
  clear : Spec
  raised : Fold.Step (State clear)

abbrev Pair (c : Circuit) := State c.left × State c.clear

def readInputs (a b d : Bytes) : Option Circuit := do
  let l ← readTable a
  let r ← readTable b
  let ⟨h,op⟩ ← readTable d
  guard ((l.last.toNat+1)*(r.last.toNat+1) ≤ 256)
  if same : h = r.last then
    let high : Fold.Step (Fin (r.last.toNat + 1)) := same ▸ op
    return ⟨l,r,high⟩
  else none

def step (c : Circuit) : Fold.Step (Pair c) := fun s x =>
  let a := c.left.rule s.1 x
  let b := (if a.2 then c.raised else c.clear.rule) s.2 x
  ((a.1,b.1),b.2)

def line (k : Nat) : (n : Nat) → Bytes → Option ((Fin n → Fin k) × Bytes)
  | 0, xs => some (fun i => Fin.elim0 i, xs)
  | n+1, x::xs => do
    if h : x.toNat < k then
      let (tail,rest) ← line k n xs
      return ((fun i => Fin.cases (motive := fun _ => Fin k) ⟨x.toNat,h⟩ tail i),rest)
    else none
  | _, _ => none

def matrix (k n : Nat) :
    (m : Nat) → Bytes → Option ((Fin m → Fin n → Fin k) × Bytes)
  | 0, xs => some (fun i => Fin.elim0 i, xs)
  | m+1, xs => do
    let (r,tail) ← line k n xs
    let (rs,rest) ← matrix k n m tail
    return ((fun i => Fin.cases (motive := fun _ => Fin n → Fin k) r rs i),rest)

def readMap (c : Circuit) (t : Spec) : Bytes → Option (Pair c → State t)
  | 0x46::0x43::0x30::0x31::m::n::k::data => do
    guard (m = c.left.last ∧ n = c.clear.last ∧ k = t.last)
    let (p,rest) ← matrix (t.last.toNat+1) (c.clear.last.toNat+1)
      (c.left.last.toNat+1) data
    guard rest.isEmpty
    return fun s => p s.1 s.2
  | _ => none

def anyIndex : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n+1, p => p 0 || anyIndex n (fun i => p i.succ)

theorem any_iff (n : Nat) (p : Fin n → Bool) :
    anyIndex n p = true ↔ ∃ i, p i = true := by
  induction n with
  | zero => simp [anyIndex]; exact fun i => Fin.elim0 i
  | succ n ih => simp only [anyIndex, Bool.or_eq_true, ih, Fin.exists_fin_succ]

def valid (c : Circuit) (t : Spec) (f : Pair c → State t) : Bool :=
  (f (0,0) == 0) &&
  every _ (fun k => anyIndex _ fun i => anyIndex _ fun j => f (i,j) == k) &&
  every _ (fun i => every _ fun j => allBytes fun x =>
    decide (t.rule (f (i,j)) x = (f (step c (i,j) x).1,(step c (i,j) x).2)))

theorem valid_iff (c : Circuit) (t : Spec) (f : Pair c → State t) :
    valid c t f = true ↔ f (0,0) = 0 ∧ (∀ k, ∃ p, f p = k) ∧
      Fold.Agrees (step c) t.rule f := by
  simp only [valid, Bool.and_eq_true, every_iff, bytes_iff, any_iff,
    beq_iff_eq, decide_eq_true_eq, Fold.Agrees, Prod.forall, Prod.exists, and_assoc]

def check (a b d target cert : Bytes) : Bool :=
  match readInputs a b d, readTable target with
  | some c, some t =>
    match readMap c t cert with
    | some e => valid c t e
    | none => false
  | _, _ => false

def Claim (a b d target cert : Bytes) : Prop :=
  ∃ (c : Circuit) (t : Spec) (f : Pair c → State t),
    readInputs a b d = some c ∧ readTable target = some t ∧
    readMap c t cert = some f ∧ f (0,0) = 0 ∧ (∀ k, ∃ p, f p = k) ∧
    Fold.Agrees (step c) t.rule f ∧
    ∀ s xs, Fold.run t.rule (f s) xs =
      (f (Fold.run (step c) s xs).1,(Fold.run (step c) s xs).2)

theorem sound (a b d target cert : Bytes)
    (ok : check a b d target cert = true) : Claim a b d target cert := by
  unfold check at ok
  split at ok
  next c t ha hb =>
    split at ok
    next f he =>
      obtain ⟨z,cover,link⟩ := (valid_iff c t f).mp ok
      exact ⟨c,t,f,ha,hb,he,z,cover,link,Fold.run_encode _ _ _ link⟩
    next => contradiction
  next => contradiction

#print axioms valid_iff
#print axioms sound
end Splendida.Cascade
