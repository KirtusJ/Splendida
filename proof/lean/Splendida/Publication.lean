import Splendida.RegisterSwitch

/-! One stream's projection of a shared slot. Publications and snapshots
    are atomic. Only one call may hold this stream at a time. Other streams
    may run concurrently and do not write this stream's state. -/
namespace Splendida.Publication
open Representation Traverse Cursor

/-- The program, map and agreement travel together. Only their semantic
    content is needed here. Every version has the same receiver policy. -/
structure Body (t : Spec) where
  op : Fold.Step UInt8
  encode : State t → UInt8
  ready : conforms t encode op = true

variable {t : Spec}

def ofEF (p : Switch.Piece t) : Body t :=
  ⟨Register.step p.program, p.encode, p.ready⟩

def ofER (p : RegisterSwitch.Piece t) : Body t :=
  ⟨RegisterRule.step p.program, p.encode, p.ready⟩

abbrev Generation := Fin W64

structure Slot (t : Spec) where
  gen : Generation
  body : Body t

structure Update (t : Spec) where
  expected : Generation
  candidate : Option (Body t)

/-- One transition under the publication lock. A failed preparation
    supplies none. The comparison uses the generation *at publication*. -/
def publish (live : Slot t) (u : Update t) : Slot t :=
  match u.candidate with
  | none => live
  | some b =>
    if h : u.expected = live.gen ∧ live.gen.val + 1 < W64 then
      ⟨⟨live.gen.val + 1, h.2⟩, b⟩
    else live

theorem refused (live : Slot t) (g : Generation) :
    publish live ⟨g, none⟩ = live := rfl

theorem stale (live : Slot t) (u : Update t) (h : u.expected ≠ live.gen) :
    publish live u = live := by
  unfold publish
  split <;> simp [h]

theorem exhausted (live : Slot t) (u : Update t) (h : live.gen.val + 1 = W64) :
    publish live u = live := by
  unfold publish
  split <;> simp [h]

theorem install (live : Slot t) (b : Body t) (h : live.gen.val + 1 < W64) :
    publish live ⟨live.gen, some b⟩ = ⟨⟨live.gen.val + 1, h⟩, b⟩ := by
  simp [publish, h]

/-- Even reinstalling an earlier image cannot reuse an earlier generation. -/
theorem no_aba (live : Slot t) (us : List (Update t)) :
    us.foldl publish live = live ∨ live.gen.val < (us.foldl publish live).gen.val := by
  induction us generalizing live with
  | nil => exact .inl rfl
  | cons u us ih =>
    have step : publish live u = live ∨ live.gen.val < (publish live u).gen.val := by
      unfold publish
      split
      · exact .inl rfl
      · split
        · exact .inr (Nat.lt_succ_self _)
        · exact .inl rfl
    rw [List.foldl_cons]
    rcases step with eq | lt
    · rw [eq]
      exact ih live
    · right
      rcases ih (publish live u) with eq | lt'
      · rw [eq]
        exact lt
      · exact Nat.lt_trans lt lt'

/-- Two writers prepared against the same version. After the first wins,
    the second loses even if arbitrary further updates intervene. -/
theorem late_writer (live : Slot t) (first second : Body t) (us : List (Update t))
    (room : live.gen.val + 1 < W64) :
    let now := us.foldl publish (publish live ⟨live.gen, some first⟩)
    publish now ⟨live.gen, some second⟩ = now := by
  rw [install live first room]
  apply stale
  let winner : Slot t := ⟨⟨live.gen.val + 1, room⟩, first⟩
  have lt : live.gen.val < (us.foldl publish winner).gen.val := by
    rcases no_aba winner us with eq | h
    · rw [eq]
      exact Nat.lt_succ_self _
    · exact Nat.lt_trans (Nat.lt_succ_self _) h
  exact fun eq => Nat.ne_of_lt lt (congrArg Fin.val eq)

structure Stream (t : Spec) where
  state : State t
  offset : Nat
  total : Nat

/-- One uninterrupted receiver run, including an arbitrary prior count. -/
def advance (s : Stream t) (xs : Bytes) : Stream t :=
  let out := Fold.run t.rule s.state xs
  ⟨out.1, s.offset + xs.length, s.total + out.2⟩

theorem advance_append (s : Stream t) (xs ys : Bytes) :
    advance s (xs ++ ys) = advance (advance s xs) ys := by
  simp [advance, Fold.run_append, Nat.add_assoc]

/-- The pinned map is used in *both* directions, including after a swap.
    The slice and checked counters must fit before committing any field. -/
def finish (s : Stream t) (held : Slot t) (xs : Bytes) : Option (Stream t) := do
  let b := held.body
  let out := Fold.run b.op (b.encode s.state) xs
  let next ← Switch.recover b.encode out.1
  if xs.length < W32 ∧ s.offset + xs.length < W64 ∧ s.total + out.2 < W64 then
    return ⟨next, s.offset + xs.length, s.total + out.2⟩
  else none

theorem finish_eq (s : Stream t) (held : Slot t) (xs : Bytes) :
    finish s held xs =
      if xs.length < W32 ∧ (advance s xs).offset < W64 ∧ (advance s xs).total < W64
      then some (advance s xs) else none := by
  obtain ⟨_, inj, agree⟩ := agreement t held.body.encode held.body.op held.body.ready
  simp [finish, Fold.run_encode _ _ _ agree, Switch.recover_encode _ inj, advance]

structure Session (t : Spec) where
  active : Slot t
  pending : Option (Slot t × Bytes)
  stream : Stream t

inductive Event (t : Spec) where
  | update (u : Update t)
  | pin (xs : Bytes)
  | abort
  | commit

/-- Ghost observations record only successful commits, including empty
    chunks. A busy stream cannot take a second snapshot. -/
abbrev Log := List (Generation × Bytes)

def tick (m : Session t) : Event t → Session t × Log
  | .update u => ({m with active := publish m.active u}, [])
  | .pin xs =>
    match m.pending with
    | none => ({m with pending := some (m.active, xs)}, [])
    | some _ => (m, [])
  | .abort => ({m with pending := none}, [])
  | .commit =>
    match m.pending with
    | none => (m, [])
    | some (held, xs) =>
      match finish m.stream held xs with
      | none => ({m with pending := none}, [])
      | some s => (⟨m.active, none, s⟩, [(held.gen, xs)])

def play (m : Session t) : List (Event t) → Session t × Log
  | [] => (m, [])
  | e :: es =>
    let head := tick m e
    let tail := play head.1 es
    (tail.1, head.2 ++ tail.2)

def update? : Event t → Option (Update t)
  | .update u => some u
  | _ => none

/-- Snapshot and stream events never write back an earlier version. -/
theorem active_after (m : Session t) (es : List (Event t)) :
    (play m es).1.active = (es.filterMap update?).foldl publish m.active := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [play, ih, update?, tick]
    · split <;> rfl
    · split
      · rfl
      · split <;> rfl

/-- Updates can move the slot, never the in-flight snapshot or stream. -/
theorem during (m : Session t) (us : List (Update t)) (es : List (Event t)) :
    play m (us.map Event.update ++ es) =
      play {m with active := us.foldl publish m.active} es := by
  induction us generalizing m with
  | nil => rfl
  | cons u us ih => simp [play, tick, ih]

theorem commit_after (live : Slot t) (s : Stream t) (xs : Bytes) (us : List (Update t))
    (ordered : s.total ≤ s.offset) (chunk : xs.length < W32)
    (room : s.offset + xs.length < W64) :
    play ⟨live, none, s⟩ (.pin xs :: (us.map Event.update ++ [.commit])) =
      (⟨us.foldl publish live, none, advance s xs⟩, [(live.gen, xs)]) := by
  have cap : (advance s xs).total < W64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add ordered (Fold.count_le_length t.rule s.state xs)) room
  have fit : (advance s xs).offset < W64 := room
  simp [play, tick, during, finish_eq, chunk, cap, fit]

def Bounded (s : Stream t) : Prop := s.total ≤ s.offset ∧ s.offset < W64

private theorem tick_correct (m : Session t) (e : Event t) (ok : Bounded m.stream) :
    (tick m e).1.stream = advance m.stream ((tick m e).2.flatMap Prod.snd) ∧
    Bounded (tick m e).1.stream := by
  have empty : advance m.stream [] = m.stream := by simp [advance, Fold.run]
  cases e with
  | update | abort => exact ⟨empty.symm, ok⟩
  | pin xs => simp only [tick]; split <;> exact ⟨empty.symm, ok⟩
  | commit =>
    simp only [tick]
    split
    · exact ⟨empty.symm, ok⟩
    next held xs _ =>
      rw [finish_eq]
      by_cases h : xs.length < W32 ∧ (advance m.stream xs).offset < W64 ∧
          (advance m.stream xs).total < W64
      · rw [if_pos h]
        refine ⟨by simp, ?_, h.2.1⟩
        exact Nat.add_le_add ok.1 (Fold.count_le_length t.rule m.stream.state xs)
      · rw [if_neg h]
        exact ⟨empty.symm, ok⟩

/-- Every finite prefix, even one ending mid-call, agrees with one pass on
    just the committed bytes. The total and offset still fit in 64 bits. -/
theorem same_run (m : Session t) (es : List (Event t)) (ok : Bounded m.stream) :
    (play m es).1.stream = advance m.stream ((play m es).2.flatMap Prod.snd) ∧
    Bounded (play m es).1.stream := by
  induction es generalizing m with
  | nil => exact ⟨by simp [play, advance, Fold.run], ok⟩
  | cons e es ih =>
    obtain ⟨one, valid⟩ := tick_correct m e ok
    obtain ⟨more, valid'⟩ := ih (tick m e).1 valid
    refine ⟨?_, valid'⟩
    simp only [play, List.flatMap_append, advance_append, more, one]

/-- Forget the identities of the live and held versions, keeping the
    canonical stream state and the input, if any, awaiting completion. -/
def visible (m : Session t) : Stream t × Option Bytes :=
  (m.stream, m.pending.map Prod.snd)

private theorem tick_agrees (m n : Session t) (e : Event t) (h : visible m = visible n) :
    visible (tick m e).1 = visible (tick n e).1 ∧
    (tick m e).2.map Prod.snd = (tick n e).2.map Prod.snd := by
  rcases m with ⟨a, _ | ⟨p,xs⟩, s⟩ <;>
    rcases n with ⟨b, _ | ⟨q,ys⟩, r⟩ <;> simp [visible] at h
  · subst r
    cases e <;> simp [visible, tick]
  · rcases h with ⟨rfl, rfl⟩
    cases e <;> simp [visible, tick, finish_eq]
    split <;> simp

/-- Deleting every publication preserves the list of committed chunks
    (including empty ones), pending input, state, offset and count. This
    rules out a swap silently dropping a chunk from the observed history. -/
theorem erase_updates (m n : Session t) (es : List (Event t)) (h : visible m = visible n) :
    let clean := es.filter fun e => (update? e).isNone
    visible (play m es).1 = visible (play n clean).1 ∧
    (play m es).2.map Prod.snd = (play n clean).2.map Prod.snd := by
  induction es generalizing m n with
  | nil => exact ⟨h, rfl⟩
  | cons e es ih =>
    by_cases keep : (update? e).isNone = true
    · obtain ⟨next, head⟩ := tick_agrees m n e h
      obtain ⟨last, tail⟩ := ih (tick m e).1 (tick n e).1 next
      simp [List.filter_cons, keep, play, last, head, tail]
    · cases e <;> simp [update?] at keep
      next u =>
        simp only [List.filter_cons, update?, Option.isNone_some, Bool.false_eq_true, if_false,
          play, tick, List.nil_append]
        exact ih {m with active := publish m.active u} n h

#print axioms no_aba
#print axioms late_writer
#print axioms finish_eq
#print axioms active_after
#print axioms during
#print axioms commit_after
#print axioms same_run
#print axioms erase_updates
end Splendida.Publication
