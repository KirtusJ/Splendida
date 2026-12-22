import Splendida.Grouped
import Splendida.Packed

/-! Loop heads are offsets in the submitted image. We record each visit before
    a block of data reads. LFENCE leaves the modeled registers and data memory
    unchanged. This trace has no timing or speculative execution semantics. -/
namespace Splendida.LoadPlan
open Traverse Cursor Countdown

def barrier (fenced : Bool) : Bytes :=
  if fenced then [0x0f, 0xae, 0xe8] else []

def bytesAt (image : Bytes) (pos : Nat) (expected : Bytes) : Bool :=
  (image.drop pos).take expected.length == expected

/-- Check the opcode, decode its actual signed little-endian displacement
    and resolve it relative to the instruction *after* that displacement. -/
def jumps (image : Bytes) (pos : Nat) (op : Bytes) (size dest : Nat) : Bool :=
  let start := pos + op.length
  let after := start + size
  let raw := Packed.load ((image.drop start).take size)
  let limit := 256 ^ size
  let delta : Int := if 2 * raw < limit then raw else (raw : Int) - limit
  bytesAt image pos op && decide (after ≤ image.length ∧ dest < image.length) &&
    decide ((after : Int) + delta = dest)

structure Plan where
  width : Nat
  head : Nat
  tail : Nat

/-- For width one the tail is never visited. Empty input visits no head. -/
def visits (p : Plan) (n : Nat) : List Nat :=
  List.replicate (n / p.width) p.head ++ List.replicate (n % p.width) p.tail

def site (p : Plan) (n : Nat) := if n < p.width then p.tail else p.head
def batch (p : Plan) (n : Nat) := if n < p.width then 1 else p.width

theorem enough (p : Plan) (pos : 0 < p.width) (n : Nat) (live : 0 < n) :
    0 < batch p n ∧ batch p n ≤ n := by
  unfold batch
  split <;> omega

private theorem visits_next (p : Plan) (pos : 0 < p.width) (n : Nat) (live : 0 < n) :
    visits p n = site p n :: visits p (n - batch p n) := by
  by_cases small : n < p.width
  · have small' : n - 1 < p.width := by omega
    simp only [site, batch, visits, if_pos small, Nat.div_eq_of_lt small,
      Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small', Nat.mod_eq_of_lt small',
      List.replicate_zero, List.nil_append]
    cases n with
    | zero => omega
    | succ n => exact List.replicate_succ
  · have room : p.width ≤ n := by omega
    simp only [site, batch, visits, if_neg small]
    rw [Nat.div_eq_sub_div pos room, Nat.mod_eq_sub_mod room, List.replicate_succ]
    rfl

variable {σ : Type} (p : Plan) (body : Fold.Step σ) (mem : Nat → UInt8)

/-- At a nonempty head the length guard selects either a full group or
    one residual byte. Record the PC as well as the ordinary machine state. -/
def loop : Nat → Position σ → Option (Position σ × List Nat)
  | 0, _ => none
  | fuel+1, c =>
    if c.left = 0 then some (c, [])
    else (loop fuel (Grouped.block body mem c (batch p c.left))).map
      fun result => (result.1, site p c.left :: result.2)

private theorem covers (pos : 0 < p.width) (fuel : Nat) (c : Position σ)
    (ptr : c.ptr < W64) (len : c.left < W32) (space : c.left < fuel) :
    loop p body mem fuel c =
      some (Grouped.ticks body mem c.left c, visits p c.left) := by
  induction fuel generalizing c with
  | zero => omega
  | succ n ih =>
    rw [loop]
    split
    next empty => simp [empty, visits, Grouped.ticks]
    next live =>
      have room := enough p pos c.left (by omega)
      have sub : (Grouped.block body mem c (batch p c.left)).left = c.left - batch p c.left :=
        Grouped.sub_ok _ _ len room.2
      have fit : (Grouped.block body mem c (batch p c.left)).ptr < W64 :=
        Nat.mod_lt _ (by decide)
      rw [ih _ fit (by omega) (by omega), sub, Grouped.block_is_ticks _ _ _ ptr len _ room.2,
          ← Grouped.ticks_add, Nat.add_sub_of_le room.2, visits_next p pos c.left (by omega)]
      rfl

def run (ptr len : Nat) (st : σ) :=
  loop p body mem (len % W32 + 1) ⟨ptr % W64, len % W32, 0, st, []⟩

def Executes : Prop :=
  ∀ (ptr len : Nat) (st : σ), ∃ d,
    run p body mem ptr len st = some (d, visits p (len % W32)) ∧
    Countdown.run body mem ptr len st = some d

/-- Erasing the visit log recovers the entire scalar position, including
    the input read trace. No alignment or nonempty-input premise is needed. -/
theorem exact_run (pos : 0 < p.width) : Executes p body mem := by
  intro ptr len st
  let c : Position σ := ⟨ptr % W64, len % W32, 0, st, []⟩
  have hptr : c.ptr < W64 := Nat.mod_lt _ (by decide)
  have hlen : c.left < W32 := Nat.mod_lt _ (by decide)
  refine ⟨Grouped.ticks body mem c.left c,
    covers p body mem pos _ c hptr hlen (Nat.lt_succ_self _), ?_⟩
  rw [← Grouped.equivalent body mem p.width ptr len st pos]
  exact Grouped.covers body mem p.width _ pos c hptr hlen (Nat.lt_succ_self _)

theorem at_visit {p : Plan} {n pc : Nat} (visit : pc ∈ visits p n)
    {image expected : Bytes} (head : bytesAt image p.head expected = true)
    (tail : bytesAt image p.tail expected = true) : bytesAt image pc expected = true := by
  simp only [visits, List.mem_append, List.mem_replicate] at visit
  rcases visit with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption

theorem same_run {σ : Type} {p : Plan} {body : Fold.Step σ} {mem : Nat → UInt8}
    (proof : Executes p body mem) {ptr len : Nat} {st : σ} {d : Position σ}
    (ran : Countdown.run body mem ptr len st = some d) :
    run p body mem ptr len st = some (d, visits p (len % W32)) := by
  obtain ⟨result, log, same⟩ := proof ptr len st
  rw [ran] at same
  cases same
  exact log

#print axioms enough
#print axioms exact_run
end Splendida.LoadPlan
