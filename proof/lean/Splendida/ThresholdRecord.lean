import Splendida.ThresholdStep

/- A local replay fixture. It describes a receiver judgment, including
   refusals. It is not a program header or a grant of authority. -/
namespace Splendida.Threshold

structure Request where
  port : Port
  limit : Word
  code : Bytes
  answer : Result

private def portOf : UInt8 → Option Port
  | 0 => some .sysv
  | 1 => some .win
  | _ => none

private def bitOf : UInt8 → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

private def answerOf : Bytes → Option Result
  | [0,0,0,0,0,0,0] => some .outside
  | [1,a,0,0,0,0,0] => return .wrongPort (← portOf a)
  | [2,0,0,0,0,0,0] => some .accepts
  | [3,a,b,c,d,v,w] => return .mismatch (little a b c d) (← bitOf v) (← bitOf w)
  | _ => none

def request : Bytes → Option Request
  | r :: a :: b :: c :: d :: t :: e :: f :: g :: h :: i :: j :: src => do
    guard (src.length ≤ 32)
    return ⟨← portOf r, little a b c d, src, ← answerOf [t,e,f,g,h,i,j]⟩
  | _ => none

/-- A positive receipt for an outside decision proves only a syntax
    exclusion. A supported mismatch establishes behavior at and below x. -/
def States (q : Request) : Prop :=
  match q.answer with
  | .outside => ¬∃ a p, q.code = encode a p
  | .wrongPort f => f ≠ q.port ∧ ∃ p, q.code = encode f p
  | .accepts =>
    (∃ p, q.code = encode q.port p ∧
      ∀ s : CPU, (execute 4 q.code s).map Prod.fst =
        some ((locations p).map (s.pc + ·))) ∧ Correct q.port q.limit q.code
  | .mismatch x a b =>
    a ≠ b ∧ b = decide (x.toNat ≤ q.limit.toNat) ∧
    (∀ s : CPU, argument q.port s = x →
      evaluate q.code s = some (returned s (if a then 1 else 0))) ∧
    ∀ s : CPU, (argument q.port s).toNat < x.toNat →
      evaluate q.code s = some (post s q.port q.limit)

def valid (raw : Bytes) : Bool :=
  match request raw with
  | none => false
  | some q => decide (assess q.port q.limit q.code = q.answer)

def Claim (raw : Bytes) : Prop :=
  ∃ q, request raw = some q ∧ assess q.port q.limit q.code = q.answer ∧ States q

theorem checked (raw : Bytes) (h : valid raw = true) : Claim raw := by
  unfold valid at h
  split at h
  · contradiction
  · rename_i q parsed
    have correct := of_decide_eq_true h
    refine ⟨q, parsed, correct, ?_⟩
    rcases q with ⟨r,k,src,ans⟩
    change assess r k src = ans at correct
    cases ans with
    | outside => exact (unsupported_iff r k src).mp correct
    | wrongPort f => exact (port_iff r f k src).mp correct
    | accepts =>
      rcases (accepts_iff r k src).mp correct with ⟨⟨p,rfl⟩,body⟩
      exact ⟨⟨p,rfl,schedule r p⟩,body⟩
    | mismatch x a b => exact least r k src x a b correct

end Splendida.Threshold
