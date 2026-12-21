import Splendida.Cascade

/-! Exact transfer between two quotients of the same synchronous cascade.
    The receiving state is unique only when it is fixed for every allowed
    original pair. While waiting, all candidates agree on every event. -/
namespace Splendida.Handoff
open Fold

variable {C S T : Type}
variable (source : C → S) (dest : C → T) (s : S)

/-- Initial information is exactly the source class. -/
def fiber (y : T) : Prop := ∃ p, source p = s ∧ dest p = y

/-- Move a set of possible states forward, forgetting duplicate images. -/
def afterBytes (t : Step T) (p : T → Prop) (xs : List UInt8) (y : T) : Prop :=
  ∃ z, p z ∧ (run t z xs).1 = y

def Only (p : T → Prop) (y : T) := p y ∧ ∀ z, p z → z = y

theorem after_nil (t : Step T) (p : T → Prop) (y : T) :
    afterBytes t p [] y ↔ p y := by
  simp [afterBytes, run]

theorem append (t : Step T) (p : T → Prop) (xs ys : List UInt8) (y : T) :
    afterBytes t p (xs ++ ys) y ↔ afterBytes t (afterBytes t p xs) ys y := by
  constructor
  · rintro ⟨u,hu,r⟩
    rw [run_append] at r
    exact ⟨(run t u xs).1, ⟨u,hu,rfl⟩, r⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,r⟩
    exact ⟨u,hu,by rw [run_append]; exact r⟩

theorem one_step (t : Step T) (p : T → Prop) (xs : List UInt8) (x : UInt8) (y : T) :
    afterBytes t p (xs ++ [x]) y ↔ ∃ u, afterBytes t p xs u ∧ (t u x).1 = y := by
  rw [append]
  simp only [afterBytes, run]

theorem stable (t : Step T) (p : T → Prop) (xs ys : List UInt8) (y : T)
    (h : Only (afterBytes t p xs) y) :
    Only (afterBytes t p (xs ++ ys)) (run t y ys).1 := by
  constructor
  · exact (append t p xs ys _).2 ⟨y,h.1,rfl⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := (append t p xs ys z).1 hz
    rw [h.2 u hu]

variable (c : Step C) (a : Step S) (b : Step T)

theorem possible (ag : Agrees c b dest) (xs : List UInt8) (y : T) :
    afterBytes b (fiber source dest s) xs y ↔
    ∃ p, source p = s ∧ dest (run c p xs).1 = y := by
  constructor
  · rintro ⟨_,⟨p,h,rfl⟩,r⟩
    rw [run_encode c b dest ag] at r
    exact ⟨p,h,r⟩
  · rintro ⟨p,h,rfl⟩
    exact ⟨dest p,⟨p,h,rfl⟩,by rw [run_encode c b dest ag]⟩

theorem exact_iff (ag : Agrees c b dest) (valid : ∃ p, source p = s)
    (xs : List UInt8) (y : T) :
    Only (afterBytes b (fiber source dest s) xs) y ↔
    ∀ p, source p = s → dest (run c p xs).1 = y := by
  constructor
  · intro h p hp
    exact h.2 _ ((possible source dest s c b ag xs _).2 ⟨p,hp,rfl⟩)
  · intro h
    obtain ⟨p,hp⟩ := valid
    refine ⟨(possible source dest s c b ag xs y).2 ⟨p,hp,h p hp⟩, ?_⟩
    intro z hz
    obtain ⟨q,hq,rfl⟩ := (possible source dest s c b ag xs z).1 hz
    exact h q hq

theorem shared_event (first : Agrees c a source) (second : Agrees c b dest)
    (xs : List UInt8) (y : T) (x : UInt8)
    (h : afterBytes b (fiber source dest s) xs y) :
    (b y x).2 = (a (run a s xs).1 x).2 := by
  obtain ⟨p,rfl,rfl⟩ := (possible source dest s c b second xs y).1 h
  rw [run_encode c a source first]
  change (b _ x).2 = (a (source _) x).2
  rw [second, first]

theorem resume (first : Agrees c a source) (second : Agrees c b dest)
    (xs ys : List UInt8) (y : T)
    (h : Only (afterBytes b (fiber source dest s) xs) y)
    (p : C) (hp : source p = s) :
    let total := run c p (xs ++ ys)
    (run b y ys).1 = dest total.1 ∧
    (run a s xs).2 + (run b y ys).2 = total.2 := by
  have selected := (exact_iff source dest s c b second ⟨p,hp⟩ xs y).1 h p hp
  dsimp only
  rw [← hp, ← selected, run_encode c a source first, run_encode c b dest second, run_append]
  exact ⟨rfl,rfl⟩

/- Two independently checked certificates have the same latent machine
    because their three literal source tables are identical. -/
open Traverse Representation Cascade in
theorem shared_circuit (l low high a f b g : Bytes)
    (one : Cascade.Claim l low high a f)
    (two : Cascade.Claim l low high b g) :
    ∃ (k : Circuit) (u v : Spec) (r : Pair k → State u) (t : Pair k → State v),
    readInputs l low high = some k ∧ readTable a = some u ∧ readTable b = some v ∧
    readMap k u f = some r ∧ readMap k v g = some t ∧
    (∀ x, ∃ z, r z = x) ∧
    Agrees (step k) u.rule r ∧ Agrees (step k) v.rule t := by
  obtain ⟨k,u,r,src,ta,rf,_,all,ra,_⟩ := one
  obtain ⟨q,v,t,other,tb,tg,_,_,tb',_⟩ := two
  have same := Option.some.inj (src.symm.trans other)
  subst q
  exact ⟨k,u,v,r,t,src,ta,tb,rf,tg,all,ra,tb'⟩

#print axioms shared_circuit
#print axioms exact_iff
#print axioms shared_event
#print axioms resume
end Splendida.Handoff
