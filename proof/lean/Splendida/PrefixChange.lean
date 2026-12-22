import Splendida.Fold

/-! A change of receiver policy after a known prefix. Only the distinct
    state/byte pairs actually traversed constrain the new policy. -/
namespace Splendida.PrefixChange
open Fold

variable {A B C : Type}

abbrev Edges (S : Type) := List (S × UInt8)

/-- Record the source state before consuming the byte. A second visit
    to the same pair leaves the list alone. -/
def track [DecidableEq A] (f : Step A) (s : A) (seen : Edges A) : List UInt8 → Edges A
  | [] => seen
  | x :: xs => track f (f s x).1 (seen.insert (s,x)) xs

def observed [DecidableEq A] (f : Step A) (s : A) (xs : List UInt8) : Edges A :=
  track f s [] xs

/-- Keep every output bit, including the false ones. -/
def trace (f : Step A) (s : A) : List UInt8 → List Bool
  | [] => []
  | x :: xs => (f s x).2 :: trace f (f s x).1 xs

theorem trace_length (f : Step A) (s : A) (xs : List UInt8) :
    (trace f s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [trace, ih]

theorem trace_append (f : Step A) (s : A) (xs ys : List UInt8) :
    trace f s (xs ++ ys) = trace f s xs ++ trace f (run f s xs).1 ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [trace, run, ih]

theorem track_append [DecidableEq A] (f : Step A) (s : A) (seen : Edges A)
    (xs ys : List UInt8) :
    track f s seen (xs ++ ys) = track f (run f s xs).1 (track f s seen xs) ys := by
  induction xs generalizing s seen with
  | nil => rfl
  | cons x xs ih => exact ih _ _

theorem track_nodup [DecidableEq A] (f : Step A) (s : A) (seen : Edges A)
    (xs : List UInt8) (unique : seen.Nodup) : (track f s seen xs).Nodup := by
  induction xs generalizing s seen with
  | nil => exact unique
  | cons x xs ih =>
    apply ih
    by_cases h : (s,x) ∈ seen
    · rwa [List.insert_of_mem h]
    · rw [List.insert_of_not_mem h]
      exact List.nodup_cons.mpr ⟨h,unique⟩

/-- Every retained edge was either already present or actually taken
    immediately after some initial segment of the new input. -/
theorem mem_track [DecidableEq A] (f : Step A) (s : A) (seen : Edges A)
    (xs : List UInt8) (a : A) (b : UInt8) :
    (a,b) ∈ track f s seen xs ↔ (a,b) ∈ seen ∨
      ∃ u v, xs = u ++ b :: v ∧ (run f s u).1 = a := by
  induction xs generalizing s seen with
  | nil => simp [track]
  | cons x xs ih =>
    rw [track, ih, List.mem_insert_iff]
    constructor
    · rintro ((eq | earlier) | ⟨u,v,eq,state⟩)
      · cases eq
        exact .inr ⟨[],xs,rfl,rfl⟩
      · exact .inl earlier
      · exact .inr ⟨x::u,v,congrArg (List.cons x) eq,state⟩
    · rintro (earlier | ⟨u,v,eq,state⟩)
      · exact .inl (.inr earlier)
      · cases u with
        | nil => exact .inl (.inl (Prod.ext state.symm (List.cons.inj eq).1.symm))
        | cons y u =>
          obtain ⟨rfl,tail⟩ := List.cons.inj eq
          exact .inr ⟨u,v,tail,state⟩

/-- Project the recorded set into the new policy. Distinct old states
    may coalesce. Admission below rules out missing source mappings. -/
def project [DecidableEq B] (m : A → Option B) : Edges A → Edges B
  | [] => []
  | (a,x) :: es =>
    match m a with
    | none => project m es
    | some b => (project m es).insert (b,x)

theorem mem_project [DecidableEq B] (m : A → Option B) (es : Edges A)
    (b : B) (x : UInt8) :
    (b,x) ∈ project m es ↔ ∃ a, (a,x) ∈ es ∧ m a = some b := by
  induction es with
  | nil => simp [project]
  | cons e es ih =>
    obtain ⟨s,y⟩ := e
    cases h : m s <;>
      simp [project, h, ih, or_and_right, exists_or, and_assoc, eq_comm (a := b)]
    rw [and_comm (b := x = y)]

private theorem project_insert [DecidableEq A] [DecidableEq B]
    (m : A → Option B) (es : Edges A) (a : A) (b : B) (x : UInt8) (h : m a = some b) :
    project m (es.insert (a,x)) = (project m es).insert (b,x) := by
  by_cases mem : (a,x) ∈ es
  · rw [List.insert_of_mem mem, List.insert_of_mem ((mem_project m es b x).mpr ⟨a,mem,h⟩)]
  · rw [List.insert_of_not_mem mem]
    simp [project, h]

def edgeOK [DecidableEq B] (f : Step A) (g : Step B) (m : A → Option B)
    (e : A × UInt8) : Bool :=
  match m e.1 with
  | none => false
  | some b => decide (m (f e.1 e.2).1 = some (g b e.2).1 ∧ (g b e.2).2 = (f e.1 e.2).2)

/-- Only reset and the sources and destinations of recorded transitions
    need mappings. A map is a function, with no injectivity requirement. -/
def check [DecidableEq B] (f : Step A) (g : Step B) (m : A → Option B)
    (s : A) (t : B) (es : Edges A) : Bool :=
  decide (m s = some t) && es.all (edgeOK f g m)

theorem check_iff [DecidableEq B] (f : Step A) (g : Step B) (m : A → Option B)
    (s : A) (t : B) (es : Edges A) :
    check f g m s t es = true ↔ m s = some t ∧
      ∀ a x, (a,x) ∈ es → ∃ b, m a = some b ∧
        m (f a x).1 = some (g b x).1 ∧ (g b x).2 = (f a x).2 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]
  refine and_congr_right fun _ => ?_
  apply forall_congr'
  intro a
  cases h : m a <;> simp [edgeOK, h]

/-- A second check can consume the projected set directly, without reading
    the old input. The composed partial map passes the original check. -/
theorem compose [DecidableEq B] [DecidableEq C] (f : Step A) (g : Step B) (h : Step C)
    (m : A → Option B) (n : B → Option C) (s : A) (t : B) (u : C) (es : Edges A)
    (first : check f g m s t es = true)
    (second : check g h n t u (project m es) = true) :
    check f h (fun a => (m a).bind n) s u es = true := by
  obtain ⟨r₁,one⟩ := (check_iff ..).mp first
  obtain ⟨r₂,two⟩ := (check_iff ..).mp second
  refine (check_iff ..).mpr ⟨by simp [r₁, r₂], ?_⟩
  intro a x used
  obtain ⟨b,atA,nextA,evA⟩ := one a x used
  obtain ⟨c,atB,nextB,evB⟩ := two b x ((mem_project ..).mpr ⟨a,used,atA⟩)
  exact ⟨c, by simp [atA,atB], by simp [nextA,nextB], evB.trans evA⟩

variable [DecidableEq A] [DecidableEq B]

private theorem walk (f : Step A) (g : Step B) (m : A → Option B)
    (s : A) (t : B) (seen : Edges A) (xs : List UInt8)
    (ok : check f g m s t (track f s seen xs) = true) :
    trace g t xs = trace f s xs ∧
    m (run f s xs).1 = some (run g t xs).1 ∧
    (run g t xs).2 = (run f s xs).2 ∧
    track g t (project m seen) xs = project m (track f s seen xs) := by
  induction xs generalizing s t seen with
  | nil => exact ⟨rfl,of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨reset,all⟩ := Bool.and_eq_true_iff.mp ok
    have atStart : m s = some t := of_decide_eq_true reset
    have used : (s,x) ∈ track f s seen (x::xs) :=
      (mem_track ..).mpr (.inr ⟨[],xs,rfl,rfl⟩)
    have edge := List.all_eq_true.mp all _ used
    simp only [edgeOK, atStart, decide_eq_true_eq] at edge
    have next := ih (f s x).1 (g t x).1 (seen.insert (s,x))
      (Bool.and_eq_true_iff.mpr ⟨decide_eq_true edge.1,all⟩)
    obtain ⟨events,state,count,edges⟩ := next
    rw [project_insert m seen s t x atStart] at edges
    exact ⟨by simp [trace, edge.2, events], state, by simp [run, edge.2, count], edges⟩

/-- A check on distinct edges establishes equality at every event position.
    The projected list is exactly what a fresh replay would have recorded. -/
theorem transfer (f : Step A) (g : Step B) (m : A → Option B)
    (s : A) (t : B) (xs : List UInt8)
    (ok : check f g m s t (observed f s xs) = true) :
    trace g t xs = trace f s xs ∧
    m (run f s xs).1 = some (run g t xs).1 ∧
    (run g t xs).2 = (run f s xs).2 ∧
    observed g t xs = project m (observed f s xs) :=
  walk f g m s t [] xs ok

/-- The handoff takes the old state, count and edge list. It never takes
    the original word. A missing endpoint or failed check returns none. -/
def migrate (f : Step A) (g : Step B) (m : A → Option B)
    (s : A) (t : B) (seen : Edges A) (old : A × Nat) : Option ((B × Nat) × Edges B) :=
  if check f g m s t seen then
    (m old.1).map fun b => ((b, old.2), project m seen)
  else none

/-- When the saved data come from one real prefix, successful migration
    reproduces the complete new checkpoint, including its exact count. -/
theorem migrate_spec (f : Step A) (g : Step B) (m : A → Option B)
    (s : A) (t : B) (xs : List UInt8) :
    migrate f g m s t (observed f s xs) (run f s xs) =
      if check f g m s t (observed f s xs) then some (run g t xs, observed g t xs)
      else none := by
  unfold migrate
  split
  next ok =>
    obtain ⟨_,state,count,edges⟩ := transfer f g m s t xs ok
    simp [state, ← count, edges]
  · rfl

/-- Exact scope of this certificate for a fixed map. Matching events alone
    is insufficient if the new machine must distinguish two visits to the
    same old state. Cuts include the empty prefix and the final state. -/
theorem all_cuts (f : Step A) (g : Step B) (m : A → Option B)
    (s : A) (t : B) (xs : List UInt8) :
    check f g m s t (observed f s xs) = true ↔
      trace g t xs = trace f s xs ∧
      ∀ u v, xs = u ++ v → m (run f s u).1 = some (run g t u).1 := by
  constructor
  · intro ok
    refine ⟨(transfer f g m s t xs ok).1, ?_⟩
    rintro u v rfl
    obtain ⟨reset,edges⟩ := (check_iff ..).mp ok
    unfold observed at edges
    rw [track_append] at edges
    refine (transfer f g m s t u ((check_iff ..).mpr ⟨reset, ?_⟩)).2.1
    exact fun a x used => edges a x ((mem_track ..).mpr (.inl used))
  · rintro ⟨events,cuts⟩
    refine (check_iff ..).mpr ⟨cuts [] xs rfl, ?_⟩
    intro a x used
    rcases (mem_track f s [] xs a x).mp used with empty | ⟨u,v,rfl,rfl⟩
    · contradiction
    refine ⟨(run g t u).1, cuts u (x::v) rfl, ?_, ?_⟩
    · have next := cuts (u ++ [x]) v (by simp)
      simp only [run_append, run] at next
      exact next
    · rw [trace_append, trace_append] at events
      have eq := List.append_inj_right events (by simp [trace_length])
      exact (List.cons.inj eq).1

/-- Keep the old prefix's outputs and continue at its mapped endpoint.
    The suffix is unrestricted and runs solely under the new policy. -/
theorem resume (f : Step A) (g : Step B) (m : A → Option B)
    (s : A) (t next : B) (xs ys : List UInt8)
    (ok : check f g m s t (observed f s xs) = true)
    (handoff : m (run f s xs).1 = some next) :
    trace g t (xs ++ ys) = trace f s xs ++ trace g next ys ∧
    run g t (xs ++ ys) = ((run g next ys).1, (run f s xs).2 + (run g next ys).2) ∧
    observed g t (xs ++ ys) = track g next (project m (observed f s xs)) ys := by
  obtain ⟨events,state,count,edges⟩ := transfer f g m s t xs ok
  have atCut := Option.some.inj (state.symm.trans handoff)
  unfold observed at edges ⊢
  rw [trace_append, track_append, run_append, events, atCut, count, edges]
  exact ⟨rfl,rfl,rfl⟩

#print axioms track_nodup
#print axioms mem_track
#print axioms mem_project
#print axioms check_iff
#print axioms compose
#print axioms transfer
#print axioms migrate_spec
#print axioms all_cuts
#print axioms resume
end Splendida.PrefixChange
