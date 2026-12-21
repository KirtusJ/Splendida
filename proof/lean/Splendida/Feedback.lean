import Splendida.ControlBound

/-! Exact control cost with free read access to the current length and
    exact count. The construction uses choice and is not an implementation. -/
namespace Splendida.Feedback
open ControlBound Traverse

abbrev Count := Bytes → Nat

def future (f : Count) (u : Bytes) : Count := fun z => f (u++z)

/-- Independently name the different residual functions at each cut.
    Absolute future totals and future increments are equivalent on a cut.
    Equality of the starting report is kept explicit in the hypothesis. -/
def Names (f : Count) (Q : Type) : Prop :=
  ∃ label : Bytes → Q, ∀ u v : Bytes, u.length = v.length → f u = f v →
    (label u = label v ↔ future f u = future f v)

def Implements (f : Count) (Q : Type) : Prop :=
  ∃ (T : Type) (d : Device Q T), ∀ w, d.report w = f w

/-- A representative is selected by length and entire future alone. -/
noncomputable def representative (f : Count) (i : Nat) (g : Count) : Bytes := by
  classical
  exact if h : ∃ w : Bytes, w.length = i ∧ future f w = g
    then Classical.choose h else []

theorem repr_spec (f : Count) (u : Bytes) :
    let v := representative f u.length (future f u)
    v.length = u.length ∧ future f v = future f u := by
  have h : ∃ w : Bytes, w.length = u.length ∧ future f w = future f u :=
    ⟨u,rfl,rfl⟩
  simp only [representative, dif_pos h]
  exact Classical.choose_spec h

theorem base_eq {f : Count} {u v : Bytes} (eq : future f u = future f v) :
    f u = f v := by
  simpa only [future, List.append_nil] using congrFun eq []

theorem necessary {f : Count} {Q : Type} (real : Implements f Q) : Names f Q := by
  obtain ⟨T,d,ok⟩ := real
  let r := fun w : Bytes => representative f w.length (future f w)
  refine ⟨fun w => (d.after (r w)).1, ?_⟩
  intro u v len eq
  constructor
  · intro same
    have hu : (r u).length = u.length ∧ future f (r u) = future f u := repr_spec f u
    have hv : (r v).length = v.length ∧ future f (r v) = future f v := repr_spec f v
    have rep : d.report (r u) = d.report (r v) := by
      rw [ok,ok,base_eq hu.2,base_eq hv.2,eq]
    rw [← hu.2, ← hv.2]
    funext z
    have movement := d.continue_eq (r u) (r v) (hu.1.trans (len.trans hv.1.symm)) rep same z
    rw [ok,ok] at movement
    exact movement
  · intro ag
    have e : r u = r v := by dsimp only [r]; rw [len,ag]
    exact congrArg (fun w => (d.after w).1) e

variable {Q : Type}

noncomputable def realize (f : Count) (label : Bytes → Q) : Device Q Nat := by
  classical
  exact {
    initial := (label [], f [])
    output := fun _ _ total => total
    unique := fun _ _ _ _ h => h
    step := fun n p b =>
      if h : ∃ w : Bytes, w.length = n ∧ label w = p.1 ∧ f w = p.2 then
        let next := (Classical.choose h) ++ [b]
        (label next, f next)
      else p
  }

theorem sufficient {f : Count} (names : Names f Q) : Implements f Q := by
  classical
  obtain ⟨label,coherent⟩ := names
  let d := realize f label
  have unit (u : Bytes) (b : UInt8) :
      d.step u.length (label u,f u) b = (label (u++[b]),f (u++[b])) := by
    have h : ∃ w : Bytes, w.length = u.length ∧ label w = label u ∧ f w = f u :=
      ⟨u,rfl,rfl,rfl⟩
    let w := Classical.choose h
    have hw : w.length = u.length ∧ label w = label u ∧ f w = f u :=
      Classical.choose_spec h
    have fr := (coherent w u hw.1 hw.2.2).mp hw.2.1
    have next : future f (w++[b]) = future f (u++[b]) := by
      funext z
      simp only [future, List.append_assoc]
      exact congrFun fr ([b]++z)
    have alen : (w++[b]).length = (u++[b]).length := by simp only [List.length_append,hw.1]
    have same := (coherent _ _ alen (base_eq next)).mpr next
    simp only [d, realize, dif_pos h]
    exact Prod.ext same (base_eq next)
  have final (u : Bytes) : d.after u = (label u,f u) := by
    suffices gen : ∀ v : Bytes, d.after v.reverse = (label v.reverse, f v.reverse) by
      simpa only [List.reverse_reverse] using gen u.reverse
    intro v
    induction v with
    | nil => rfl
    | cons b v ih =>
      simp only [List.reverse_cons, Device.after] at ih ⊢
      rw [Device.append, ih, Nat.zero_add]
      exact unit v.reverse b
  refine ⟨Nat,d,?_⟩
  intro w
  unfold Device.report
  rw [final]
  rfl

theorem exact_cost (f : Count) (Q : Type) : Implements f Q ↔ Names f Q :=
  ⟨necessary,sufficient⟩

#print axioms exact_cost
end Splendida.Feedback
