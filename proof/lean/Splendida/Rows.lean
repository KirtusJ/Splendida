import Splendida.CascadeBridge

/-! Bounded kernel reductions with a single fixed predicate for every row.
    Use a checked prefix theorem as the next step's premise. The driver can
    propose a row count, but an exact agreement with decoded dimensions is
    another checked premise. No decision by native evaluation is trusted. -/
namespace Splendida.Rows
open Traverse Representation Cascade

def Prefix (test : Nat → Bool) (n : Nat) : Prop :=
  ∀ i, i < n → test i = true

theorem empty (test : Nat → Bool) : Prefix test 0 :=
  fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem grow (test : Nat → Bool) (n : Nat)
    (old : Prefix test n) (last : test n = true) : Prefix test (n+1) := by
  intro i h
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi | hi
  · exact old i hi
  · exact hi.symm ▸ last

def registerHeader (abi : Abi) (image table cert : Bytes) (n : Nat) : Bool :=
  match readTable table with
  | some t =>
    match mapFor abi t.last cert, RegisterImage.decode abi image with
    | some e, some _ => (e 0 == 0) && decide (t.last.toNat+1 = n)
    | _, _ => false
  | none => false

def registerRow (abi : Abi) (image table cert : Bytes) (i : Nat) : Bool :=
  match readTable table with
  | some t =>
    match mapFor abi t.last cert, RegisterImage.decode abi image with
    | some e, some p =>
      if h : i < t.last.toNat+1 then
        let s : State t := ⟨i,h⟩
        every _ (fun z => decide (e s = e z → s = z)) &&
        allBytes fun b =>
          decide (RegisterRule.step p (e s) b = (e (t.rule s b).1,(t.rule s b).2))
      else false
    | _, _ => false
  | none => false

theorem registerDone (abi : Abi) (image table cert : Bytes) (n : Nat)
    (size : registerHeader abi image table cert n = true)
    (doneRows : Prefix (registerRow abi image table cert) n) :
    RegisterProof.Claim abi image table cert := by
  apply RegisterProof.sound
  unfold registerHeader at size
  split at size
  next t h₁ =>
    split at size
    next e p h₂ h₃ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at size
      rcases size with ⟨reset,rfl⟩
      unfold RegisterProof.check
      rw [h₃,h₁]
      simp only [h₂]
      unfold conforms
      apply Bool.and_eq_true_iff.mpr
      refine ⟨reset,(every_iff _ _).mpr ?_⟩
      intro s
      have one := doneRows s.val s.isLt
      unfold registerRow at one
      simp only [h₁,h₂,h₃,dif_pos s.isLt,Fin.eta] at one
      exact one
    next => contradiction
  next => contradiction

def cascadeHeader (a b d t cert : Bytes) (n : Nat) : Bool :=
  match readInputs a b d, readTable t with
  | some c, some q =>
    match readMap c q cert with
    | some f => decide ((c.left.last.toNat+1)*(c.clear.last.toNat+1) = n) &&
      (f (0,0) == 0) &&
      every _ (fun k => anyIndex _ fun i => anyIndex _ fun j => f (i,j) == k)
    | none => false
  | _, _ => false

def cascadeRow (a b d t cert : Bytes) (index : Nat) : Bool :=
  match readInputs a b d, readTable t with
  | some c, some q =>
    match readMap c q cert with
    | some f =>
      let w := c.clear.last.toNat+1
      if h : index / w < c.left.last.toNat+1 then
        let s : Pair c :=
          (⟨index / w,h⟩, ⟨index % w,Nat.mod_lt _ (Nat.succ_pos _)⟩)
        allBytes fun x => decide (q.rule (f s) x = (f (step c s x).1,(step c s x).2))
      else false
    | none => false
  | _, _ => false

private theorem fits {h w : Nat} (i : Fin h) (j : Fin w) :
    w*i.val + j.val < h*w := by
  calc
    _ < w*i.val + w := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*w := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm w]
    _ ≤ _ := Nat.mul_le_mul_right w i.isLt

theorem cascadeDone (a b d t cert : Bytes) (n : Nat)
    (size : cascadeHeader a b d t cert n = true)
    (doneRows : Prefix (cascadeRow a b d t cert) n) :
    Cascade.Claim a b d t cert := by
  apply Cascade.sound
  unfold cascadeHeader at size
  split at size
  next c q h₁ h₂ =>
    split at size
    next f h₃ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at size
      rcases size with ⟨⟨rfl,reset⟩,cover⟩
      simp only [Cascade.check,h₁,h₂,h₃,valid,Bool.and_eq_true]
      refine ⟨⟨reset,cover⟩,?_⟩
      simp only [every_iff]
      intro i j
      have one := doneRows _ (fits i j)
      simpa only [cascadeRow,h₁,h₂,h₃,Nat.mul_add_div (Nat.succ_pos _),
        Nat.div_eq_of_lt j.isLt,Nat.add_zero, dif_pos i.isLt,
        Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,Fin.eta] using one
    next => contradiction
  next => contradiction

#print axioms grow
#print axioms registerDone
#print axioms cascadeDone
end Splendida.Rows
