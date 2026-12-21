import Splendida.Countdown

/- A block reads at consecutive fixed offsets from a stable base and
   commits its pointer and remaining count only on exit. The final short
   suffix uses the original one-byte loop. -/
namespace Splendida.Grouped
open Cursor Countdown

variable {σ : Type} (body : Fold.Step σ) (mem : Nat → UInt8)

/-- Mathematical iteration used for comparison. -/
def ticks : Nat → Position σ → Position σ
 | 0,c => c
 | i+1,c => advancePtr body mem (ticks i c)

theorem ticks_add (n m : Nat) (c : Position σ) :
    ticks body mem (n+m) c = ticks body mem m (ticks body mem n c) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (advancePtr body mem) ih

/-- Live data between the k fixed loads. Neither pointer nor length changes. -/
structure Acc (σ : Type) where
  total : Nat
  st : σ
  trace : List Nat

def gather (c : Position σ) : Nat → Acc σ
 | 0 => ⟨c.count,c.st,c.trace⟩
 | j+1 =>
    let s := gather c j
    let p := (c.ptr+j) % W64
    let v := body s.st (mem p)
    ⟨(s.total + Fold.weight v.2) % W32, v.1, s.trace ++ [p]⟩

def block (c : Position σ) (k : Nat) : Position σ :=
  let r := gather body mem c k
  ⟨(c.ptr+k) % W64,(c.left+W32-k) % W32,r.total,r.st,r.trace⟩

theorem sub_ok (n k : Nat) (limit : n < W32) (room : k ≤ n) :
    (n + W32 - k) % W32 = n-k := by
  rw [show n + W32 - k = n-k+W32 by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem block_is_ticks (c : Position σ) (p : c.ptr < W64)
    (len : c.left < W32) (k : Nat) (room : k ≤ c.left) :
    block body mem c k = ticks body mem k c := by
  induction k with
  | zero =>
    simp only [ticks,block,gather,Nat.add_zero,Nat.sub_zero,Nat.add_mod_right,
      Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt len]
  | succ k ih =>
    rw [ticks, ← ih (by omega)]
    have inc : ((c.ptr+k)%W64+1)%W64 = (c.ptr+k.succ)%W64 := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have dec : ((c.left+W32-k)%W32+W32-1)%W32 = (c.left+W32-k.succ)%W32 := by
      rw [sub_ok _ _ len (by omega), sub_ok _ _ (by omega) (by omega),
        sub_ok _ _ len (by omega)]
      omega
    simp only [block,advancePtr,gather,inc,dec]

theorem one (c : Position σ) (h : c.left > 0) (limit : c.left < W32) :
    (advancePtr body mem c).left = c.left - 1 := by
  exact sub_ok c.left 1 limit h

theorem run_single (fuel : Nat) (c : Position σ)
    (h : c.left > 0) (limit : c.left < W32) (enough : c.left ≤ fuel) :
    Countdown.loop body mem fuel c = some (ticks body mem c.left c) := by
  induction fuel generalizing c with
  | zero => omega
  | succ n ih =>
    rw [Countdown.loop]
    have dec := one body mem c h limit
    have eq : ticks body mem c.left c =
        ticks body mem (advancePtr body mem c).left (advancePtr body mem c) := by
      rw [dec,show c.left = 1+(c.left-1) by omega, ticks_add]
      rw [show 1+(c.left-1)-1 = c.left - 1 by omega]
      rfl
    rw [eq]
    split
    next h' => exact ih _ (by omega) (by omega) (by omega)
    next h' => rw [show (advancePtr body mem c).left = 0 by omega]; rfl

def groups (k : Nat) : Nat → Position σ → Option (Position σ)
 | 0,_ => none
 | fuel+1,c =>
   if c.left < k then
     if c.left = 0 then some c else Countdown.loop body mem c.left c
   else groups k fuel (block body mem c k)

theorem covers (k fuel : Nat) (pos : 0 < k) (c : Position σ)
    (p : c.ptr < W64) (len : c.left < W32) (enough : c.left < fuel) :
    groups body mem k fuel c = some (ticks body mem c.left c) := by
  induction fuel generalizing c with
  | zero => omega
  | succ n ih =>
    rw [groups]
    split
    next =>
      split
      next h => rw [h]; rfl
      next h => exact run_single body mem c.left c (by omega) len (Nat.le_refl _)
    next h =>
      have room : k ≤ c.left := by omega
      have rest : (block body mem c k).left = c.left-k := sub_ok _ _ len room
      have at' : (block body mem c k).ptr < W64 := Nat.mod_lt _ (by decide)
      rw [ih _ at' (by omega) (by omega),rest,block_is_ticks _ _ _ p len _ room,← ticks_add]
      rw [show k+(c.left-k) = c.left by omega]

def run (k ptr len : Nat) (s : σ) :=
  groups body mem k (len % W32 + 1) ⟨ptr % W64, len % W32, 0, s, []⟩

theorem equivalent (k ptr len : Nat) (s : σ) (pos : 0 < k) :
    run body mem k ptr len s = Countdown.run body mem ptr len s := by
  let c : Position σ := ⟨ptr % W64,len % W32,0,s,[]⟩
  have p : c.ptr < W64 := Nat.mod_lt _ (by decide)
  have h : c.left < W32 := Nat.mod_lt _ (by decide)
  change groups body mem k (c.left+1) c =
    if c.left = 0 then some c else Countdown.loop body mem c.left c
  rw [covers _ _ _ _ pos _ p h (by omega)]
  split
  next z => rw [z]; rfl
  next z => exact (run_single body mem _ _ (by omega) h (Nat.le_refl _)).symm

#print axioms equivalent
end Splendida.Grouped
