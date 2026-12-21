import Splendida.Bytes

/- A projection of one normal, uninterrupted 64-bit execution.
   Code fetch, exceptions, permissions and all firmware are outside this model. -/
namespace Splendida

/-- The other GPRs are represented by an arbitrary preserved bank.
    read64 a is the eight-byte little-endian read at address a. -/
structure State where
  rax : Wide
  rdi : Wide
  rsp : Wide
  rip : Wide
  bank : Fin 13 → Wide
  read64 : Wide → Wide

-- Only CF and ZF may be read before being overwritten. The ABI permits
-- clobbering both. Arithmetic flags are absent from the final observation.
structure Work where
  rax : Wide
  cf : Bool
  zf : Bool

def low (r : Wide) : Word := r.truncate 32

def clear (_ : Work) : Work := ⟨0, false, true⟩

def cmp (t : Work) (x k : Word) : Work :=
  { t with cf := decide (x.toNat < k.toNat), zf := decide (x = k) }

def setAL (t : Work) (yes : Bool) : Wide :=
  (t.rax &&& 0xffffffffffffff00) ||| (if yes then 1 else 0)

def sbbSelf (t : Work) : Word :=
  low t.rax - low t.rax - (if t.cf then 1 else 0)

def body (p : Program) (x : Word) (t : Work) : Wide :=
  match p with
  | .below c =>
    let u := cmp (clear t) x c.constant
    setAL u u.cf
  | .inclusive c =>
    let u := cmp (clear t) x c.constant
    setAL u (u.cf || u.zf)
  | .borrowNegate c =>
    let u := cmp t x c.constant
    (-sbbSelf u).zeroExtend 64

def run (p : Program) (s : State) (cf zf : Bool) : State :=
  let value := body p (low s.rdi) ⟨s.rax, cf, zf⟩
  { s with rax := value, rsp := s.rsp + 8, rip := s.read64 s.rsp }

def Returns (p : Program) (k : Word) : Prop :=
  ∀ (s : State) (cf zf : Bool),
    let out := run p s cf zf
    out.rax = (if (low s.rdi).toNat ≤ k.toNat then 1 else 0) ∧
    out.rdi = s.rdi ∧ out.bank = s.bank ∧ out.read64 = s.read64 ∧
    out.rsp = s.rsp + 8 ∧ out.rip = s.read64 s.rsp

def cutoff : Program → Nat
  | .below c | .borrowNegate c => c.constant.toNat
  | .inclusive c => c.constant.toNat + 1

theorem cutoffBound (p : Program) : cutoff p ≤ 2^32 := by
  cases p with
  | below c | inclusive c | borrowNegate c =>
    have h := c.constant.isLt
    simp only [cutoff]
    omega

theorem fullResult (p : Program) (x : Word) (t : Work) :
    body p x t = if x.toNat < cutoff p then 1 else 0 := by
  cases p with
  | below c =>
    simp [body, cmp, clear, setAL, cutoff]
  | inclusive c =>
    have e : x = c.constant ↔ x.toNat = c.constant.toNat :=
      ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
    have h : (x.toNat < c.constant.toNat ∨ x.toNat = c.constant.toNat) ↔
             x.toNat < c.constant.toNat + 1 := by omega
    simp [body, cmp, clear, setAL, cutoff, e, h]
  | borrowNegate c =>
    simp only [body, cmp, cutoff, sbbSelf, BitVec.sub_self, BitVec.zero_sub,
               BitVec.neg_neg, decide_eq_true_eq]
    split <;> rfl

theorem returnsOfCutoff (p : Program) (k : Word) (h : cutoff p = k.toNat + 1) :
    Returns p k := by
  intro s cf zf
  simp [run, fullResult, h, Nat.lt_succ_iff]

/-- The first differing unsigned input exists even when one cutoff is 2^32. -/
def witness (p : Program) (k : Word) : Word :=
  BitVec.ofNat 32 (min (cutoff p) (k.toNat + 1))

theorem firstDifference (p : Program) (k : Word) (h : cutoff p ≠ k.toNat + 1) :
    ∀ t : Work,
      (body p (witness p k) t ≠ if (witness p k).toNat ≤ k.toNat then 1 else 0) ∧
      ∀ x : Word, x.toNat < (witness p k).toNat →
        body p x t = (if x.toNat ≤ k.toNat then 1 else 0) := by
  intro t
  have hp := cutoffBound p
  have hk := k.isLt
  have lt : min (cutoff p) (k.toNat + 1) < 2^32 := by omega
  have val : (witness p k).toNat = min (cutoff p) (k.toNat + 1) :=
    Nat.mod_eq_of_lt lt
  constructor
  · rw [fullResult]
    split <;> split <;> first | omega | decide
  · intro x hx
    rw [fullResult, if_pos (by omega), if_pos (by omega)]

theorem returnsIff (p : Program) (k : Word) : Returns p k ↔ cutoff p = k.toNat + 1 := by
  refine ⟨?_, returnsOfCutoff p k⟩
  intro good
  by_cases h : cutoff p = k.toNat + 1
  · exact h
  · let x := witness p k
    let s : State := ⟨0, x.zeroExtend 64, 0, 0, fun _ => 0, fun _ => 0⟩
    have fail := (firstDifference p k h ⟨0, false, false⟩).1
    have result := (good s false false).1
    have trunc : low (x.zeroExtend 64) = x := by simp [low]
    simp only [run, s, trunc] at result
    exact (fail result).elim

end Splendida
