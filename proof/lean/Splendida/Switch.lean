import Splendida.Representation

/-! An arbitrary number of EF01 pieces may have different ABIs, programs
    and representations. All preserve the same decoded receiver policy.
    Counts here are natural numbers, one event bit at most per byte. -/
namespace Splendida.Switch
open Representation Traverse

def recover {t : Spec} (e : State t → UInt8) (raw : UInt8) : Option (State t) :=
  (List.ofFn (fun s : State t => s)).find? (fun s => e s == raw)

theorem recover_encode {t : Spec} (e : State t → UInt8)
    (inj : ∀ a b, e a = e b → a = b) (s : State t) :
    recover e (e s) = some s := by
  unfold recover
  cases h : (List.ofFn (fun a : State t => a)).find? (fun a => e a == e s) with
  | none =>
    have no := List.find?_eq_none.mp h s (List.mem_ofFn.mpr ⟨s,rfl⟩)
    simp at no
  | some a =>
    have hb := List.find?_some h
    have eq : e a = e s := beq_iff_eq.mp hb
    rw [inj a s eq]

structure Piece (t : Spec) where
  abi : Abi
  image : Bytes
  cert : Bytes
  input : Bytes
  program : List Register.Instruction
  encode : State t → UInt8
  parsed : decode abi image = some program
  bound : mapFor abi t.last cert = some encode
  ready : conforms t encode (Register.step program) = true

/-- The common table selects the same dependent state type for every piece.
    No search through possible state bijections is trusted. -/
def readPiece (t : Spec) (a : Abi) (image cert input : Bytes) : Option (Piece t) :=
  match hp : decode a image with
  | none => none
  | some program =>
    match he : mapFor a t.last cert with
    | none => none
    | some e =>
      if h : conforms t e (Register.step program) = true then
        some ⟨a, image, cert, input, program, e, hp, he, h⟩
      else none

theorem accepts (t : Spec) (a : Abi) (image table cert input : Bytes)
    (same : readTable table = some t) :
    (readPiece t a image cert input).isSome = check a image table cert := by
  unfold check
  rw [same]
  unfold readPiece
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

/-- Model the request, the returned concrete state, its inverse lookup and
    the following request. The raw state is never forwarded to a new image. -/
def collect {t : Spec} : List (Piece t) → State t → Option (State t × Nat)
  | [], s => some (s, 0)
  | p :: ps, s => do
    let result := Fold.run (Register.step p.program) (p.encode s) p.input
    let abstractState ← recover p.encode result.1
    let after ← collect ps abstractState
    return (after.1, result.2 + after.2)

theorem same_run (t : Spec) (ps : List (Piece t)) (s : State t) :
    collect ps s = some (Fold.run t.rule s (ps.flatMap Piece.input)) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨_,inj,ag⟩ := agreement t p.encode (Register.step p.program) p.ready
    simp [collect, Fold.run_encode t.rule (Register.step p.program) p.encode ag,
      recover_encode p.encode inj, ih, Fold.run_append]

theorem count_bound (t : Spec) (ps : List (Piece t)) (s endState : State t)
    (n : Nat) (ran : collect ps s = some (endState, n)) :
    n ≤ (ps.flatMap Piece.input).length := by
  rw [same_run] at ran
  have eq := congrArg Prod.snd (Option.some.inj ran)
  exact (show n = _ from eq.symm) ▸ Fold.count_le_length t.rule s (ps.flatMap Piece.input)

#print axioms accepts
#print axioms same_run
#print axioms count_bound
end Splendida.Switch
