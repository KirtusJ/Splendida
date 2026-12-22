import Splendida.Representation
import RackPair
namespace Ordinary
open RackPair Splendida.Representation

set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

def bytes3 : List UInt8 := [
  70, 84, 48, 49, 7, 159, 7, 0, 160, 2, 0, 161, 1, 0, 162, 3,
  0, 163, 2, 0, 164, 1, 0, 165, 3, 0, 166, 2, 0, 167, 1, 0,
  168, 3, 0, 169, 2, 0, 170, 0, 1, 255, 7, 0, 47, 7, 0, 51,
  0, 1, 95, 7, 0, 102, 0, 1, 143, 7, 0, 153, 0, 1, 255, 7,
  0, 15, 7, 0, 17, 0, 1, 63, 7, 0, 68, 0, 1, 111, 7, 0,
  119, 0, 1, 159, 7, 0, 170, 0, 1, 255, 7, 0, 31, 7, 0, 34,
  0, 1, 79, 7, 0, 85, 0, 1, 127, 7, 0, 136, 0, 1, 255, 7,
  0, 255, 7, 0, 255, 7, 0, 255, 7, 0, 255, 7, 0]
def parsed3 : Spec := (readTable bytes3).get (by decide +kernel)
theorem binds3 : readTable bytes3 = some parsed3 := (Option.some_get _).symm
def m3 : Step := parsed3.rule

def bytes4 : List UInt8 := [
  70, 84, 48, 49, 7, 159, 7, 0, 160, 3, 0, 161, 2, 0, 162, 1,
  0, 163, 4, 0, 164, 3, 0, 165, 2, 0, 166, 1, 0, 167, 4, 0,
  168, 3, 0, 169, 2, 0, 170, 0, 1, 255, 7, 0, 63, 7, 0, 68,
  0, 1, 127, 7, 0, 136, 0, 1, 255, 7, 0, 15, 7, 0, 17, 0,
  1, 79, 7, 0, 85, 0, 1, 143, 7, 0, 153, 0, 1, 255, 7, 0,
  31, 7, 0, 34, 0, 1, 95, 7, 0, 102, 0, 1, 159, 7, 0, 170,
  0, 1, 255, 7, 0, 47, 7, 0, 51, 0, 1, 111, 7, 0, 119, 0,
  1, 255, 7, 0, 255, 7, 0, 255, 7, 0, 255, 7, 0]
def parsed4 : Spec := (readTable bytes4).get (by decide +kernel)
theorem binds4 : readTable bytes4 = some parsed4 := (Option.some_get _).symm
def m4 : Step := parsed4.rule

abbrev Phase := Fin 11
def next (s : Phase) (b : UInt8) : Option (Phase × Bool) :=
  let rack := b.toNat / 16
  let fall := b.toNat % 16
  if rack ≠ (if s.val = 0 then 10 else s.val) ∨ fall > rack then none
  else if s.val = 0 ∧ fall < 10 then some (⟨10 - fall, by omega⟩, false)
  else some (0,true)

def a (s : Phase) : State := if s.val = 0 then 0 else ⟨1 + s.val % 3, by omega⟩
def b (s : Phase) : State := if s.val = 0 then 0 else ⟨1 + s.val % 4, by omega⟩

def condition (s : Phase) (x : UInt8) : Bool :=
  let l := m3 (a s) x
  let r := m4 (b s) x
  match next s x with
  | none => decide (l = (7,false) ∨ r = (7,false))
  | some (t,e) => decide (l = (a t,e) ∧ r = (b t,e))

theorem finite (s : Phase) (x : UInt8) : condition s x = true := by
  have check : every 11 (fun i => allBytes (condition i)) = true := by decide +kernel
  exact (bytes_iff _).mp ((every_iff _ _).mp check s) x

def agreement : Contract Phase where
  next := next
  left := m3
  right := m4
  badL := 7
  badR := 7
  Live s l r := l = a s ∧ r = b s
  healthy := by
    rintro s _ _ ⟨rfl,rfl⟩
    exact (by decide +kernel : ∀ t, a t ≠ 7 ∧ b t ≠ 7) s
  quietL := by
    intro x
    have h : allBytes (fun u => decide (m3 7 u = (7,false))) = true := by decide +kernel
    exact of_decide_eq_true ((bytes_iff _).mp h x)
  quietR := by
    intro x
    have h : allBytes (fun u => decide (m4 7 u = (7,false))) = true := by decide +kernel
    exact of_decide_eq_true ((bytes_iff _).mp h x)
  good := by
    rintro s _ _ x q flag ⟨rfl,rfl⟩ h
    have k := finite s x
    simp only [condition,h,decide_eq_true_eq] at k
    rw [k.1,k.2]
    exact ⟨rfl,rfl,rfl,rfl⟩
  fail := by
    rintro s _ _ x ⟨rfl,rfl⟩ h
    have k := finite s x
    simpa only [condition,h,decide_eq_true_eq] using k

theorem same (t : Step) (s : State) (xs : List UInt8) :
    Splendida.Fold.run t s xs = run t s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [Splendida.Fold.run, run, ih]
    cases (t s x).2 <;> rfl

theorem totals (xs : List UInt8) :
    min (Splendida.Fold.run m3 0 xs).2 (Splendida.Fold.run m4 0 xs).2 = (scan next 0 xs).2 := by
  rw [same,same]
  exact minimum agreement (p:=0) (a:=0) (b:=0) ⟨rfl,rfl⟩ xs

theorem complete (xs : List UInt8) :
    ((Splendida.Fold.run m3 0 xs).1 = 0 ∧ (Splendida.Fold.run m4 0 xs).1 = 0)
    ↔ (scan next 0 xs).1 = some 0 := by
  rw [same,same]
  have matchCond : ∀ {s l r}, agreement.Live s l r → ((l = 0 ∧ r = 0) ↔ s = 0) := by
    rintro s _ _ ⟨rfl,rfl⟩
    exact (by decide +kernel : ∀ t, (a t = 0 ∧ b t = 0) ↔ t = 0) s
  have h := whole agreement (fun s => s = 0) (fun l r => l = 0 ∧ r = 0)
    matchCond (p:=0) (a:=0) (b:=0) ⟨rfl,rfl⟩ xs
  dsimp only [agreement] at h
  have both (i j : State) : (i = 0 ∧ j = 0) ↔
      (i ≠ 7 ∧ j ≠ 7 ∧ i = 0 ∧ j = 0) := by
    constructor
    · rintro ⟨rfl,rfl⟩
      decide
    · exact fun h' => h'.2.2
  refine (both _ _).trans (h.trans ?_)
  cases (scan next 0 xs).1 <;> simp

#print axioms totals
#print axioms complete
end Ordinary
