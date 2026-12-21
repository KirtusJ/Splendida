import Splendida.Fold

namespace Splendida.Fold

/-- A relation preserved by byte steps with matching event bits
    is preserved by runs, with equal exact event counts. -/
theorem run_of_closed
    {L R : Type}
    (left : Step L) (right : Step R)
    (rel : L → R → Prop)
    (closed : ∀ l r, rel l r → ∀ b : UInt8,
      (left l b).2 = (right r b).2 ∧
      rel (left l b).1 (right r b).1)
    (l : L) (r : R) (h : rel l r)
    (xs : List UInt8) :
    (run left l xs).2 = (run right r xs).2 ∧
    rel (run left l xs).1 (run right r xs).1 := by
  induction xs generalizing l r with
  | nil =>
      exact ⟨rfl, h⟩
  | cons b xs ih =>
      obtain ⟨he, hs⟩ := closed l r h b
      obtain ⟨hc, ht⟩ := ih (left l b).1 (right r b).1 hs
      constructor
      · simp only [run, he, hc]
      · exact ht

/-- Soundness of a shared-color certificate restricted to live states. -/
theorem run_of_live_color
    {L R C : Type}
    (left : Step L) (right : Step R)
    (liveL : L → Bool) (liveR : R → Bool)
    (colorL : L → C) (colorR : R → C)
    (closed : ∀ l r,
      liveL l = true →
      liveR r = true →
      colorL l = colorR r →
      ∀ b : UInt8,
        (left l b).2 = (right r b).2 ∧
        liveL (left l b).1 = true ∧
        liveR (right r b).1 = true ∧
        colorL (left l b).1 = colorR (right r b).1)
    (l₀ : L) (r₀ : R)
    (hl : liveL l₀ = true)
    (hr : liveR r₀ = true)
    (hc : colorL l₀ = colorR r₀)
    (xs : List UInt8) :
    (run left l₀ xs).2 = (run right r₀ xs).2 ∧
    liveL (run left l₀ xs).1 = true ∧
    liveR (run right r₀ xs).1 = true ∧
    colorL (run left l₀ xs).1 = colorR (run right r₀ xs).1 := by
  exact run_of_closed left right
    (fun l r =>
      liveL l = true ∧ liveR r = true ∧ colorL l = colorR r)
    (fun l r h b => closed l r h.1 h.2.1 h.2.2 b)
    l₀ r₀ ⟨hl, hr, hc⟩ xs


/-- The initial rows can agree on all bytes while their successors differ. -/
theorem one_row_is_insufficient :
    let left : Step Unit := fun _ _ => ((), false)
    let right : Step Bool := fun s _ => (true, s)
    (∀ b, (left () b).2 = (right false b).2) ∧
      (run left () [0, 0]).2 = 0 ∧ (run right false [0, 0]).2 = 1 := by
  exact ⟨fun _ => rfl, rfl, rfl⟩

#print axioms run_of_live_color
end Splendida.Fold
