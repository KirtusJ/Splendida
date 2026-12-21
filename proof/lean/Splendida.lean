import Splendida.Machine

namespace Splendida

/-- A source has the requested meaning under the version's closed grammar.
    Unknown code has no interpretation here. -/
def Claim (limit : Word) (code : Bytes) : Prop :=
  ∃ p : Program, code = p.bytes ∧ Returns p limit

def PacketClaim (raw : Bytes) : Prop :=
  ∃ a b c d code, raw = packet a b c d code ∧ Claim (little a b c d) code

inductive Decision where
  | accept
  | mismatch (x : Word) (actual expected : Bool)
  | outside
  deriving DecidableEq, Repr

def assess (limit : Word) (code : Bytes) : Decision :=
  match decode code with
  | none => .outside
  | some p =>
    if cutoff p = limit.toNat + 1 then .accept
    else
      let x := witness p limit
      .mismatch x (decide (x.toNat < cutoff p)) (decide (x.toNat ≤ limit.toNat))

def review (raw : Bytes) : Decision :=
  match unpack raw with
  | none => .outside
  | some (limit, code) => assess limit code

theorem assessIff (limit : Word) (code : Bytes) :
    assess limit code = .accept ↔ Claim limit code := by
  constructor
  · intro h
    unfold assess at h
    split at h
    · contradiction
    · rename_i p parsed
      exact ⟨p, (exactBytes code p).mp parsed, (returnsIff p limit).mpr (by
        split at h <;> first | assumption | contradiction)⟩
  · rintro ⟨p, rfl, good⟩
    simp [assess, (exactBytes p.bytes p).mpr rfl, (returnsIff p limit).mp good]

theorem acceptedIff (raw : Bytes) : review raw = .accept ↔ PacketClaim raw := by
  constructor
  · intro h
    unfold review unpack at h
    split at h
    · contradiction
    · rename_i limit code parsed
      split at parsed
      · rename_i a b c d rest
        cases parsed
        exact ⟨a,b,c,d,code,rfl,(assessIff _ _).mp h⟩
      · contradiction
  · rintro ⟨a,b,c,d,code,rfl,good⟩
    simp [review, unpackPacket, assessIff, good]

/-- Apply this lemma to a literal limit and exact source. The last argument
    must be discharged, even if a different tool says the program is good. -/
theorem certify (limit : Word) (code : Bytes)
    (h : assess limit code = .accept) : Claim limit code :=
  (assessIff limit code).mp h

theorem explains (limit : Word) (code : Bytes) (x : Word) (actual expected : Bool)
    (h : assess limit code = .mismatch x actual expected) :
    ∃ p : Program, code = p.bytes ∧
    actual ≠ expected ∧ expected = decide (x.toNat ≤ limit.toNat) ∧
    ∀ t : Work, body p x t = (if actual then 1 else 0) ∧
      ∀ y : Word, y.toNat < x.toNat →
        body p y t = (if y.toNat ≤ limit.toNat then 1 else 0) := by
  unfold assess at h
  split at h
  · contradiction
  · rename_i p parsed
    split at h
    · contradiction
    · rename_i different
      cases h
      refine ⟨p, (exactBytes code p).mp parsed, ?_, rfl, ?_⟩
      · have fail := (firstDifference p limit different ⟨0,false,false⟩).1
        rw [fullResult] at fail
        intro same
        apply fail
        simpa only [decide_eq_true_eq] using
          congrArg (fun b : Bool => if b then (1 : Wide) else 0) same
      · intro t
        exact ⟨by simp [fullResult], (firstDifference p limit different t).2⟩

theorem unsupported (limit : Word) (code : Bytes) :
    assess limit code = .outside ↔ ¬ ∃ p : Program, code = p.bytes := by
  simp only [← exactBytes, assess]
  split <;> simp_all
  split <;> simp

end Splendida
