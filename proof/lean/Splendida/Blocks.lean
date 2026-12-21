import Splendida.CheckedRun

/-! A completed span consumes four units of delimiter progress. State 0
    denotes outside, 1 a pending slash, 2 inside and 3 a pending star. -/

namespace Splendida.BlockComment
open Fold Traverse Representation

private def transition (s : Fin 4) (slash star : Bool) :
    Fin 4 × Bool :=
  match s.val with
  | 0 =>
      if slash then (1, false) else (0, false)
  | 1 =>
      if star then (2, false)
      else if slash then (1, false)
      else (0, false)
  | 2 =>
      if star then (3, false) else (2, false)
  | _ =>
      if slash then (0, true)
      else if star then (3, false)
      else (2, false)

def step : Step (Fin 4) :=
  fun s b => transition s (b == 0x2F) (b == 0x2A)

private theorem transition_bound :
    ∀ (s : Fin 4) (slash star : Bool),
      4 * weight (transition s slash star).2 +
        (transition s slash star).1.val ≤ s.val + 1 := by
  decide

private theorem step_bound (s : Fin 4) (b : UInt8) :
    4 * weight (step s b).2 + (step s b).1.val ≤
      s.val + 1 :=
  transition_bound s (b == 0x2F) (b == 0x2A)

theorem run_progress (s : Fin 4) (xs : List UInt8) :
    4 * (run step s xs).2 + (run step s xs).1.val ≤
      xs.length + s.val := by
  induction xs generalizing s with
  | nil =>
      simp [run]
  | cons b xs ih =>
      have h₁ := step_bound s b
      have h₂ := ih (step s b).1
      simp only [run, List.length_cons]
      omega

theorem run_density (s : Fin 4) (xs : List UInt8) :
    (run step s xs).2 ≤ (xs.length + s.val) / 4 := by
  have h := run_progress s xs
  omega

set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

def policy : Bytes := [
  0x46,0x54,0x30,0x31,0x03,
  0x2e,0x00,0x00,0x2f,0x01,0x00,0xff,0x00,0x00,
  0x29,0x00,0x00,0x2a,0x02,0x00,0x2e,0x00,0x00,0x2f,0x01,0x00,0xff,0x00,0x00,
  0x29,0x02,0x00,0x2a,0x03,0x00,0xff,0x02,0x00,
  0x29,0x02,0x00,0x2a,0x03,0x00,0x2e,0x02,0x00,0x2f,0x00,0x01,0xff,0x02,0x00]
def receiver := (readTable policy).get (by decide +kernel)

theorem parsed : readTable policy = some receiver :=
  (Option.some_get _).symm

def phase (s : Fin 4) : State receiver := s

theorem meaning : Agrees step receiver.rule phase := by
  have h : ∀ s : Fin 4, allBytes (fun x =>
      decide (receiver.rule (phase s) x =
        (phase (step s x).1, (step s x).2))) = true := by
    decide +kernel
  exact fun s b => of_decide_eq_true ((bytes_iff _).mp (h s) b)

/-- Every accepted representation of this table carries pending delimiters
    across chunks and satisfies the bound, for each of the four seeds. -/
theorem checked {a : Abi} {image cert : Bytes}
    (ok : check a image policy cert = true)
    (mem : Nat → UInt8) (base len : Nat)
    (fit : base + len % Cursor.W32 ≤ Cursor.W64) :
    ∃ (p : List Register.Instruction) (e : State receiver → UInt8), decode a image = some p ∧
      mapFor a receiver.last cert = some e ∧ ∀ s : Fin 4,
        let xs := Cursor.slice mem base 0 (len % Cursor.W32)
        let out := run step s xs
        ∃ d, Cursor.run (Register.step p) mem base len (e (phase s)) = some d ∧
          d.count = out.2 ∧ d.st = e (phase out.1) ∧
          4 * d.count + out.1.val ≤ xs.length + s.val := by
  obtain ⟨p,t,e,im,r,em,_,_,_,_,go⟩ := CheckedRun.sound a image policy cert ok
  rw [parsed] at r
  cases r
  refine ⟨p,e,im,em,?_⟩
  intro s xs out
  obtain ⟨d,ran,_,_,_,st,cnt,_⟩ := go mem base len (phase s) fit
  rw [run_encode _ _ _ meaning] at st cnt
  refine ⟨d,ran,cnt,st,?_⟩
  rw [cnt]
  exact run_progress s xs

#print axioms checked
end Splendida.BlockComment
