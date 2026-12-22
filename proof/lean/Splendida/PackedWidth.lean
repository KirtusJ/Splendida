import Splendida.GroupedProof
import Splendida.RegisterWidth

/-! Register arithmetic of the packed and grouped loops. Upper fields may
    survive a shift. Only the effective count, carry and masked successor
    must agree with the abstract transition, even between grouped loads. -/
namespace Splendida.PackedWidth
open Packed Representation Cursor
open RegisterWidth (Lane DWord put32 dword byte movzx)

inductive Kernel where
  | scalar (layout : Layout)
  | grouped

def Kernel.layout : Kernel → Layout
  | .scalar l => l
  | .grouped => .p64

def scale : Layout → Nat | .p32 => 2 | .p64 => 3

def address (l : Layout) (p : Lane) (x : UInt8) :=
  p + (movzx x.toBitVec <<< scale l)

theorem address_eq (l : Layout) (p : Lane) (x : UInt8) :
    (address l p x).toNat = addr l p.toNat x := by
  have hx := UInt8.toNat_lt x
  rw [address, RegisterWidth.movzx_byte, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    RegisterWidth.nat_extend, Nat.shiftLeft_eq]
  cases l <;> simp only [addr, offset, width, scale, W64] <;> omega

theorem address_fit (l : Layout) (p : Lane) (fit : p.toNat + bytes l ≤ W64) (x : UInt8) :
    (address l p x).toNat = p.toNat + offset l x ∧
    p.toNat ≤ (address l p x).toNat ∧
    (address l p x).toNat + width l ≤ p.toNat + bytes l := by
  rw [address_eq]
  exact footprint l p.toNat fit x

/-- GB01's signed disp8 operand is nonnegative throughout the block. -/
theorem displacement (p : Lane) {k j : Nat} (hk : k ≤ 8) (hj : j < k) :
    (p + (UInt8.ofNat j).toBitVec.signExtend 64).toNat = (p.toNat + j) % W64 := by
  have h : ∀ i : Fin 8, ((UInt8.ofNat i.val).toBitVec.signExtend 64).toNat = i.val := by
    decide
  rw [BitVec.toNat_add, h ⟨j, by omega⟩]
  rfl

structure CPU where
  rcx : Lane
  r8 : Lane
  rax : Lane
  deriving DecidableEq, Repr

/-- GB01 keeps the shifted qword in RCX. Its abstract second component
    duplicates ECX. The physical R8 still holds the input. -/
def view (k : Kernel) (c : CPU) : Reg :=
  let r := match k with | .scalar _ => c.r8 | .grouped => c.rcx
  ⟨(dword c.rcx).toNat, (dword r).toNat⟩

def count : Kernel → Lane → Nat
  | .scalar .p32, rcx => (byte rcx).toNat % 32
  | .scalar .p64, rcx => (byte rcx).toNat % 64
  | .grouped, rcx => rcx.toNat % 64

theorem count_eq (k : Kernel) (c : CPU) :
    count k c.rcx = key k.layout (view k c) := by
  cases k with
  | scalar l =>
    cases l <;> simp only [count, key, Kernel.layout, view, width, byte, dword,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] <;> omega
  | grouped =>
    simp only [count, key, Kernel.layout, view, width, dword,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    omega

private theorem load_fit (bs : Traverse.Bytes) : load bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb := UInt8.toNat_lt b
    rw [List.length_cons, Nat.pow_succ, load]
    omega

def shifted (l : Layout) (n w : Nat) : Lane :=
  match l with
  | .p32 => put32 (BitVec.ofNat 32 w >>> n)
  | .p64 => BitVec.ofNat 64 w >>> n

private theorem shifted_eq (l : Layout) (n : Nat) (m : Nat → UInt8) (p : Nat) (x : UInt8) :
    (shifted l n (read l m p x)).toNat = read l m p x / 2^n := by
  have h : read l m p x < 256 ^ width l := by
    have h := load_fit (slice m (addr l p x) 0 (width l))
    rwa [slice_length] at h
  cases l with
  | p32 =>
    have fit (v : DWord) : v.toNat < 2^64 := by have := v.isLt; omega
    rw [shifted, put32, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (fit _), BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show read .p32 m p x < 2^32 from h), Nat.shiftRight_eq_div_pow]
  | p64 =>
    rw [shifted, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show read .p64 m p x < 2^64 from h), Nat.shiftRight_eq_div_pow]

/-- BT followed by ADC EAX,0. The scalar forms test R8D and the grouped
    form tests ECX, each holding the low dword of the shifted value. -/
def commit (k : Kernel) (x : UInt8) (rax z : Lane) : CPU :=
  let lo := dword z
  let bit := match k.layout with | .p32 => 3 | .p64 => 6
  let cf := lo.toNat.testBit bit
  let total := put32 (dword rax + BitVec.ofNat 32 (Fold.weight cf))
  match k with
  | .scalar .p32 => ⟨put32 (lo <<< 2), z, total⟩
  | .scalar .p64 => ⟨put32 lo, z, total⟩
  | .grouped => ⟨z, movzx x.toBitVec, total⟩

private theorem commit_eq (k : Kernel) (x : UInt8) (rax z : Lane) :
    let out := Packed.advance k.layout z.toNat
    view k (commit k x rax z) = out.1 ∧
    (commit k x rax z).rax = put32 (dword rax + BitVec.ofNat 32 (Fold.weight out.2)) := by
  cases k with
  | scalar l =>
    cases l <;> simp only [view, commit, Kernel.layout, RegisterWidth.dword_put32] <;>
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.testBit_to_div_mod, dword,
        BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Packed.advance, W32, and_self]
  | grouped =>
    simp only [view, commit, Kernel.layout, Nat.testBit_to_div_mod, dword,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Packed.advance, W32, and_self]

def tick (k : Kernel) (m : Nat → UInt8) (p : Lane) (c : CPU) (x : UInt8) : CPU :=
  let w := load (slice m (address k.layout p x).toNat 0 (width k.layout))
  commit k x c.rax (shifted k.layout (count k c.rcx) w)

theorem tick_eq (k : Kernel) (m : Nat → UInt8) (p : Lane) (c : CPU) (x : UInt8)
    (r : Reg) (ready : count k c.rcx = key k.layout r) :
    let out := Packed.step k.layout m p.toNat r x
    view k (tick k m p c x) = out.1 ∧
    (tick k m p c x).rax = put32 (dword c.rax + BitVec.ofNat 32 (Fold.weight out.2)) := by
  simp only [tick, address_eq, ready]
  have h := commit_eq k x c.rax
    (shifted k.layout (key k.layout r) (read k.layout m p.toNat x))
  rw [shifted_eq] at h
  exact h

theorem grouped_tick (m : Nat → UInt8) (p : Lane) (c : CPU) (x : UInt8) :
    let out := Grouped.shift m p.toNat (view .grouped c) x
    view .grouped (tick .grouped m p c x) = out.1 ∧
    (tick .grouped m p c x).rax = put32 (dword c.rax + BitVec.ofNat 32 (Fold.weight out.2)) := by
  rw [Grouped.normalized]
  exact tick_eq .grouped m p c x _ (count_eq .grouped c)

def scaled (k : Kernel) (arg old : Lane) : CPU :=
  ⟨put32 (dword (movzx (byte arg)) <<< scale k.layout), old, 0⟩

private theorem seed_eq (k : Kernel) (arg old : Lane) :
    (view k (scaled k arg old)).ecx = (init k.layout (byte arg).toNat).ecx := by
  have h := (byte arg).isLt
  simp only [scaled, view, RegisterWidth.dword_put32, movzx, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, init]
  cases k.layout <;> simp only [scale, width] <;> omega

def normalized (k : Kernel) (c : CPU) : Lane :=
  match k.layout with
  | .p32 => put32 (dword c.r8 &&& 7)
  | .p64 => put32 ((dword c.rcx >>> 3) &&& 7)

theorem normalized_eq (k : Kernel) (c : CPU) :
    (normalized k c).toNat = finish k.layout (view k c) := by
  have low (w : DWord) : (put32 (w &&& 7)).toNat = w.toNat % 8 := by
    rw [put32, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and]
    change (w.toNat &&& (2^3-1)) % 2^64 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  cases k with
  | scalar l =>
    cases l <;> simp only [normalized, Kernel.layout, finish, view, low,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] <;> rfl
  | grouped =>
    simp only [normalized, Kernel.layout, finish, view, low,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Only the incoming masked count encodes the state. The other RCX bits
    and all of R8 are unconstrained, even at a grouped transition. -/
theorem live (k : Kernel) (t : Spec) (small : t.last.toNat < 8)
    (m : Nat → UInt8) (p : Lane) (fit : p.toNat + bytes k.layout ≤ W64)
    (data : slice m p.toNat 0 (bytes k.layout) = encoded k.layout t)
    (s : State t) (c : CPU) (x : UInt8) (ready : count k c.rcx = width k.layout * s.val) :
    let d := tick k m p c x
    let out := t.rule s x
    count k d.rcx = width k.layout * out.1.val ∧ (normalized k d).toNat = out.1.val ∧
    d.rax = put32 (dword c.rax + BitVec.ofNat 32 (Fold.weight out.2)) := by
  have h := start k.layout s.val (by have := s.isLt; omega)
  obtain ⟨v,a⟩ := tick_eq k m p c x _ (ready.trans h.1.symm)
  obtain ⟨next,event⟩ := simulate k.layout t small m p.toNat fit data s _ h x
  dsimp only
  rw [count_eq, normalized_eq, v, a, event]
  exact ⟨next.1,next.2,rfl⟩

/-- The first MOVZX overwrites R8 before indexed use. Before that load
    its initial value need not equal the abstract seed's ghost copy. -/
theorem walk (k : Kernel) (m : Nat → UInt8) (p : Lane) (xs : Traverse.Bytes)
    (c : CPU) (r : Reg) (n : DWord) (ready : count k c.rcx = key k.layout r)
    (prior : c.rax = put32 n) :
    let out := Fold.run (Packed.step k.layout m p.toNat) r xs
    let final := xs.foldl (tick k m p) c
    ((xs ≠ [] ∨ view k c = r) → view k final = out.1) ∧
      final.rax = put32 (n + BitVec.ofNat 32 out.2) := by
  induction xs generalizing c r n with
  | nil =>
    simp [Fold.run, prior]
  | cons x xs ih =>
    obtain ⟨v,a⟩ := tick_eq k m p c x r ready
    rw [prior, RegisterWidth.dword_put32] at a
    obtain ⟨f,b⟩ := ih (tick k m p c x) (Packed.step k.layout m p.toNat r x).1 _
      (by rw [count_eq,v]) a
    simp only [Fold.run, List.foldl_cons, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact ⟨fun _ => f (Or.inr v), b⟩

private def finalState (k : Kernel) (xs : Traverse.Bytes) (arg : Lane) (c : CPU) :=
  match xs, k with
  | [], .scalar _ => movzx (byte arg)
  | _, _ => normalized k c

/-- Scalar leaves skip both seed scaling and the mask on empty input.
    GB01 scales and normalizes even on that path. -/
def run (k : Kernel) (m : Nat → UInt8) (p arg old : Lane) (xs : Traverse.Bytes) :=
  match xs, k with
  | [], .scalar _ => (movzx (byte arg) <<< 32) ||| 0
  | _, _ =>
    let c := xs.foldl (tick k m p) (scaled k arg old)
    (normalized k c <<< 32) ||| c.rax

private theorem pack (s : Lane) (n : Nat) (hs : s.toNat < 8) (hn : n < 2^32) :
    ((s <<< 32) ||| put32 (BitVec.ofNat 32 n)).toNat = (s.toNat * W32 + n) % W64 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show s.toNat * 2^32 < 2^64 by omega), put32,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show n < 2^64 by omega),
    Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hn]
  unfold W32 W64
  omega

/-- Agreement with the existing register model for arbitrary row contents. -/
theorem run_result (k : Kernel) (m : Nat → UInt8) (p arg old : Lane) (xs : Traverse.Bytes)
    (s : Nat) (small : s < 8) (seed : (byte arg).toNat = s) (bound : xs.length < W32) :
    let out := Fold.run (Packed.step k.layout m p.toNat) (init k.layout s) xs
    (run k m p arg old xs).toNat = result k.layout out.1 out.2 := by
  intro out
  let c := xs.foldl (tick k m p) (scaled k arg old)
  have first := seed_eq k arg old
  rw [seed] at first
  have ready : count k (scaled k arg old).rcx = key k.layout (init k.layout s) := by
    rw [count_eq, key, key, first]
  obtain ⟨v,a⟩ := walk k m p xs (scaled k arg old) (init k.layout s) 0#32 ready rfl
  have state : (finalState k xs arg c).toNat = finish k.layout out.1 := by
    cases xs with
    | nil =>
      cases k with
      | scalar l =>
        change (movzx (byte arg)).toNat = finish l (init l s)
        rw [(start l s small).2, movzx, put32]
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, seed]
        omega
      | grouped =>
        change (normalized .grouped (scaled .grouped arg old)).toNat = finish .p64 (init .p64 s)
        rw [normalized_eq]
        exact congrArg (fun x => x / 8 % 8) first
    | cons x xs =>
      rw [finalState, normalized_eq, v (Or.inl (by simp))]
      simp
  have hs : (finalState k xs arg c).toNat < 8 := by
    rw [state]
    cases k.layout <;> exact Nat.mod_lt _ (by decide)
  have hn : out.2 < W32 := Nat.lt_of_le_of_lt (Fold.count_le_length _ _ _) bound
  rw [BitVec.zero_add] at a
  have eq : run k m p arg old xs = (finalState k xs arg c <<< 32) ||| c.rax := by
    cases xs with
    | nil => cases k <;> rfl
    | cons => rfl
  rw [eq, a, pack _ _ hs hn, state]
  rfl

def Implements (k : Kernel) (t : Spec) (data : Traverse.Bytes) : Prop :=
  ∀ (m : Nat → UInt8) (p arg old : Lane) (xs : Traverse.Bytes) (s : State t),
    p.toNat + bytes k.layout ≤ W64 → slice m p.toNat 0 (bytes k.layout) = data →
    (byte arg).toNat = s.val → xs.length < W32 →
    let out := Fold.run t.rule s xs
    (run k m p arg old xs).toNat = out.1.val * W32 + out.2

theorem implements (k : Kernel) (t : Spec) (small : t.last.toNat < 8) :
    Implements k t (encoded k.layout t) := by
  intro m p arg old xs s fit data seed bound out
  have st : s.val < 8 := by have := s.isLt; omega
  have h := through k.layout t small m p.toNat fit data s _ (start k.layout _ st) xs
  rw [run_result k m p arg old xs s.val st seed bound, result, h.1.2, h.2]
  have last : out.1.val < 8 := by have := out.1.isLt; omega
  have total : out.2 < W32 := Nat.lt_of_le_of_lt (Fold.count_le_length _ _ _) bound
  exact Nat.mod_eq_of_lt (show out.1.val * W32 + out.2 < W64 by
    unfold W32 W64 at *
    omega)

variable {f : Bool} {a : Traverse.Abi} {image table data : Traverse.Bytes}

theorem scalar {l : Layout} (claim : Packed.ClaimFor f l a image table data) :
    ∃ t, readTable table = some t ∧ Implements (.scalar l) t data := by
  obtain ⟨t, read, small, _, rfl, _⟩ := claim
  exact ⟨t, read, implements (.scalar l) t small⟩

theorem grouped {k : Nat} (claim : Grouped.ClaimFor f a k image table data) :
    ∃ t, readTable table = some t ∧ Implements .grouped t data := by
  obtain ⟨_, _, _, _, _, t, read, small, rfl, _⟩ := claim
  exact ⟨t, read, implements .grouped t small⟩

#print axioms address_eq
#print axioms displacement
#print axioms tick_eq
#print axioms grouped_tick
#print axioms live
#print axioms run_result
#print axioms scalar
#print axioms grouped
end Splendida.PackedWidth
