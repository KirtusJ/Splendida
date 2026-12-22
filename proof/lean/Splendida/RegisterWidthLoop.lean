import Splendida.RegisterWidthER

/-! Bit-width projections of the two decoded traversal frames.
    We model the data addresses, live lanes, index or pointer, the low
    length dword and the returned word. Instruction fetch, stack, ABI
    routing and permissions are separate assumptions. -/
namespace Splendida.RegisterWidth.Loop
open Register

inductive Mode where | indexed | countdown
  deriving DecidableEq, Repr

structure Frame where
  cpu : CPU
  r9 : Lane
  edx : DWord
  trace : List Nat

/-- The initial gate and the back edge use the same predicate. EF01 takes
    unsigned borrow from CMP. ER01 tests EDX, then uses ZF from DEC EDX. -/
def active (mode : Mode) (c : Frame) : Bool :=
  match mode with
  | .indexed => flags .below (dword c.r9) c.edx
  | .countdown => c.edx != 0

def address (mode : Mode) (base : Lane) (c : Frame) : Lane :=
  match mode with
  | .indexed => base + c.r9
  | .countdown => c.r9

def next (mode : Mode) (body : CPU → CPU) (mem : Nat → UInt8) (base : Lane)
    (c : Frame) : Frame :=
  let ptr := (address mode base c).toNat
  let m := c.cpu
  let after := body (reload (m.lanes .state) (mem ptr) (m.lanes .temp) m.tally)
  let trace := c.trace ++ [ptr]
  match mode with
  | .indexed => ⟨after, put32 (dword c.r9 + 1), c.edx, trace⟩
  | .countdown => ⟨after, c.r9 + 1, c.edx - 1, trace⟩

def loop (mode : Mode) (body : CPU → CPU) (mem : Nat → UInt8) (base : Lane) :
    Nat → Frame → Option Frame
  | 0, _ => none
  | fuel+1, c =>
    let d := next mode body mem base c
    if active mode d then loop mode body mem base fuel d else some d

def run (mode : Mode) (body : CPU → CPU) (mem : Nat → UInt8)
    (base len arg : Lane) (old : File Lane) : Option Frame :=
  let r9 := match mode with | .indexed => 0 | .countdown => base
  let c := Frame.mk (beginScan old arg) r9 (dword len) []
  if active mode c then loop mode body mem base c.edx.toNat c else some c

/-- A mathematical index used only in the proof. In the countdown frame
    the final pointer may wrap even when all the reads fit. -/
private def place (mode : Mode) (base : Lane) (n : DWord) (i : Nat) (m : CPU) : Frame :=
  let trace := (List.range i).map (fun j => base.toNat + j)
  match mode with
  | .indexed => ⟨m, put32 (BitVec.ofNat 32 i), n, trace⟩
  | .countdown => ⟨m, base + BitVec.ofNat 64 i, BitVec.ofNat 32 (n.toNat - i), trace⟩

variable {mode : Mode} {base : Lane} {n : DWord} {i : Nat}

private theorem beforeEnd (mode : Mode) (base : Lane) (m : CPU) (hi : i ≤ n.toNat) :
    active mode (place mode base n i m) = true ↔ i < n.toNat := by
  have hn := n.isLt
  cases mode with
  | indexed =>
    simp only [active, place, dword_put32, flags, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show i < 2^32 by omega), decide_eq_true_eq]
  | countdown =>
    simp only [active, place, bne_iff_ne, ne_eq, BitVec.toNat_eq,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n.toNat - i < 2^32 by omega)]
    change ¬ n.toNat - i = 0 ↔ _
    omega

private theorem loadAddress (mode : Mode) (m : CPU)
    (fit : base.toNat + n.toNat ≤ 2^64) (hi : i < n.toNat) :
    (address mode base (place mode base n i m)).toNat = base.toNat + i := by
  have hn := n.isLt
  have ia : i < 2^32 := by omega
  have ib : i < 2^64 := by omega
  have pa : base.toNat + i < 2^64 := by omega
  cases mode <;> simp only [address, place, BitVec.toNat_add, put32,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ia, Nat.mod_eq_of_lt ib, Nat.mod_eq_of_lt pa]

private theorem dec_left (hi : i < n.toNat) :
    BitVec.ofNat 32 (n.toNat - i) - 1 = BitVec.ofNat 32 (n.toNat - (i+1)) := by
  have hn := n.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (2^32 - 1 + (n.toNat - i) % 2^32) % 2^32 = _
  omega

private theorem next_place (mode : Mode) (body : CPU → CPU) (mem : Nat → UInt8)
    (m : CPU) (fit : base.toNat + n.toNat ≤ 2^64) (hi : i < n.toNat) :
    next mode body mem base (place mode base n i m) =
      place mode base n (i+1) (body (reload (m.lanes .state) (mem (base.toNat+i))
        (m.lanes .temp) m.tally)) := by
  simp only [next, loadAddress mode m fit hi]
  cases mode with
  | indexed =>
    simp [place, List.range_succ, BitVec.ofNat_add]
  | countdown =>
    simp [place, List.range_succ, BitVec.ofNat_add, BitVec.add_assoc]
    exact dec_left hi

private theorem loops (mode : Mode) (body : CPU → CPU) (mem : Nat → UInt8)
    (fit : base.toNat + n.toNat ≤ 2^64) (fuel : Nat) (m : CPU)
    (hf : i + fuel = n.toNat) (hi : i < n.toNat) :
    loop mode body mem base fuel (place mode base n i m) =
      some (place mode base n n.toNat (walk body m (Cursor.slice mem base.toNat i fuel))) := by
  induction fuel generalizing i m with
  | zero => omega
  | succ k ih =>
    rw [loop, next_place mode body mem m fit hi]
    simp only [beforeEnd mode base _ (show i+1 ≤ n.toNat by omega), Cursor.slice, walk]
    split
    next live => exact ih _ (by omega) live
    next =>
      have last : i+1 = n.toNat := by omega
      have zero : k = 0 := by omega
      subst k
      simp only [Cursor.slice, walk, last]

private theorem run_eq (mode : Mode) (body : CPU → CPU) (mem : Nat → UInt8)
    (base len arg : Lane) (old : File Lane)
    (fit : base.toNat + (dword len).toNat ≤ 2^64) :
    let n := dword len
    run mode body mem base len arg old =
      some (place mode base n n.toNat
        (walk body (beginScan old arg) (Cursor.slice mem base.toNat 0 n.toNat))) := by
  intro n
  let m := beginScan old arg
  have initial : (place mode base n 0 m) =
      ⟨m, match mode with | .indexed => 0 | .countdown => base, n, []⟩ := by
    cases mode with
    | indexed => rfl
    | countdown =>
      simp only [place, Nat.sub_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      change Frame.mk m (base + 0#64) n [] = _
      rw [BitVec.add_zero]
  unfold run
  change (if active mode (Frame.mk m _ n []) then
    loop mode body mem base n.toNat (Frame.mk m _ n []) else some (Frame.mk m _ n [])) = _
  rw [← initial]
  simp only [beforeEnd mode base m (Nat.zero_le n.toNat)]
  split
  next pos => exact loops mode body mem fit n.toNat m (Nat.zero_add _) pos
  next no =>
    have hz : n.toNat = 0 := by omega
    rw [hz]
    rfl

/-- These are the existing two abstract machines, each with its own
    final cursor, projected from the same completed register frame. -/
def Projects (mode : Mode) (rule : Fold.Step UInt8) (mem : Nat → UInt8)
    (base len : Lane) (s : UInt8) (c : Frame) : Prop :=
  let st := UInt8.ofBitVec (byte (c.cpu.lanes .state))
  match mode with
  | .indexed =>
    Cursor.run rule mem base.toNat len.toNat s =
      some ⟨c.r9.toNat,c.cpu.tally.toNat,st,c.trace⟩
  | .countdown =>
    Countdown.run rule mem base.toNat len.toNat s =
      some ⟨c.r9.toNat,c.edx.toNat,c.cpu.tally.toNat,st,c.trace⟩

private theorem index_end (n : DWord) :
    (put32 (BitVec.ofNat 32 n.toNat)).toNat = n.toNat := by
  have hn := n.isLt
  simp only [put32, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show n.toNat < 2^64 by omega)]

private theorem ptr_end (base : Lane) (n : DWord) :
    (base + BitVec.ofNat 64 n.toNat).toNat = (base.toNat + n.toNat) % 2^64 := by
  have hn := n.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n.toNat < 2^64 by omega)]

private theorem projects (mode : Mode) (rule : Fold.Step UInt8) (mem : Nat → UInt8)
    (base len : Lane) (s : UInt8) (m : CPU)
    (fit : base.toNat + (dword len).toNat ≤ 2^64)
    (st : m.lanes .state = extend (Fold.run rule s
      (Cursor.slice mem base.toNat 0 (dword len).toNat)).1)
    (ct : m.tally.toNat = (Fold.run rule s
      (Cursor.slice mem base.toNat 0 (dword len).toNat)).2) :
    Projects mode rule mem base len s (place mode base (dword len) (dword len).toNat m) := by
  have low : len.toNat % Cursor.W32 = (dword len).toNat :=
    (BitVec.toNat_setWidth 32 len).symm
  have bound : base.toNat + len.toNat % Cursor.W32 ≤ Cursor.W64 := by
    rw [low]; exact fit
  cases mode with
  | indexed =>
    obtain ⟨c,ran,idx,_,tr,eq⟩ := Cursor.run_value rule mem base.toNat len.toNat s bound
    rw [low] at idx tr eq
    rw [← eq] at st ct
    simp only [Projects, place, ran, index_end, st, ct, byte_extend,
      UInt8.ofBitVec_toBitVec, ← tr]
    rw [← idx]
  | countdown =>
    obtain ⟨c,ran,ptr,left,_,tr,eq⟩ := Countdown.run_value rule mem base.toNat len.toNat s bound
    rw [low] at ptr tr eq
    rw [← eq] at st ct
    change c.ptr = (_ + _) % 2^64 at ptr
    simp only [Projects, place, ran, ptr_end, st, ct, byte_extend, Nat.sub_self,
      UInt8.ofBitVec_toBitVec, ← tr, ← ptr]
    change some c = some ⟨c.ptr,0,c.count,c.st,c.trace⟩
    rw [← left]

/-- Final register and memory observations also make the post-read wrap
    of the countdown pointer explicit. The final tally is exact. -/
def AtEnd (mode : Mode) (base : Lane) (n : DWord) (c : Frame) : Prop :=
  c.trace = (List.range n.toNat).map (fun j => base.toNat + j) ∧
  match mode with
  | .indexed => c.r9.toNat = n.toNat ∧ c.edx = n
  | .countdown => c.r9.toNat = (base.toNat + n.toNat) % 2^64 ∧ c.edx = 0

private theorem stop (mode : Mode) (base : Lane) (n : DWord) (m : CPU) :
    AtEnd mode base n (place mode base n n.toNat m) := by
  cases mode with
  | indexed => exact ⟨rfl,index_end n,rfl⟩
  | countdown =>
    refine ⟨rfl,ptr_end base n,?_⟩
    simp [place]

open Representation

def Traverses (mode : Mode) (body : CPU → CPU) (rule : Fold.Step UInt8)
    (t : Spec) (e : State t → UInt8) : Prop :=
  ∀ (mem : Nat → UInt8) (base len arg : Lane) (old : File Lane) (s : State t),
    byte arg = (e s).toBitVec → base.toNat + (dword len).toNat ≤ 2^64 →
    let xs := Cursor.slice mem base.toNat 0 (dword len).toNat
    let out := Fold.run t.rule s xs
    ∃ c, run mode body mem base len arg old = some c ∧
      Projects mode rule mem base len (e s) c ∧ AtEnd mode base (dword len) c ∧
      c.cpu.lanes .state = extend (e out.1) ∧ c.cpu.tally.toNat = out.2 ∧
      (finish c.cpu).toNat = CheckedRun.packed (e out.1) out.2

theorem traverses (mode : Mode) {body : CPU → CPU} {rule : Fold.Step UInt8}
    {t : Spec} {e : State t → UInt8} (ok : IsStep body rule) (ag : Implements body t e) :
    Traverses mode body rule t e := by
  intro mem base len arg old s seed fit xs out
  have bound : xs.length < 2^32 := by
    rw [show xs.length = (dword len).toNat from Cursor.slice_length ..]
    exact (dword len).isLt
  obtain ⟨st,ct,_⟩ := scan ok old arg (e s) seed xs bound
  refine ⟨_,run_eq mode body mem base len arg old fit,projects mode rule mem base len
    (e s) _ fit st ct,stop mode base (dword len) _,?_⟩
  cases mode <;> exact ag old arg s seed xs bound

theorem indexed {a : Traverse.Abi} {image table cert : Traverse.Bytes}
    (ok : Representation.check a image table cert = true) :
    ∃ (p : List Instruction) (t : Spec) (e : State t → UInt8),
      Traverse.decode a image = some p ∧ readTable table = some t ∧
      mapFor a t.last cert = some e ∧
      Traverses .indexed (execute p) (step p) t e := by
  obtain ⟨p,t,e,img,tbl,rep,ag⟩ := RegisterWidth.checked ok
  exact ⟨p,t,e,img,tbl,rep,traverses .indexed (accepted img) ag⟩

theorem countdown {a : Traverse.Abi} {image table cert : Traverse.Bytes}
    (ok : RegisterProof.check a image table cert = true) :
    ∃ (q : List ER.Op) (t : Spec) (e : State t → UInt8),
      ER.decode a image = some q ∧ RegisterImage.decode a image = some (q.map ER.Op.erase) ∧
      readTable table = some t ∧ mapFor a t.last cert = some e ∧
      Traverses .countdown (ER.execute q) (RegisterRule.step (q.map ER.Op.erase)) t e := by
  obtain ⟨q,t,e,img,orig,tbl,rep,ag⟩ := ER.checked ok
  exact ⟨q,t,e,img,orig,tbl,rep,traverses .countdown (ER.decode_sound img).2.2 ag⟩

#print axioms indexed
#print axioms countdown
end Splendida.RegisterWidth.Loop
