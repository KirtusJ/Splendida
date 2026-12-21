import Splendida.Packed
import Splendida.Countdown

/-! Single-step and representation theorem for two table layouts. Input and
    table reads share one immutable memory. The proof imposes no disjointness. -/
namespace Splendida.Packed
open Representation Cursor

def offset (l : Layout) (x : UInt8) := width l * x.toNat
def bytes (l : Layout) := width l * 256
def addr (l : Layout) (p : Nat) (x : UInt8) := (p + offset l x) % W64

theorem area (l : Layout) (x : UInt8) :
    offset l x + width l ≤ bytes l := by
  unfold offset bytes
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (UInt8.toNat_lt x)

theorem footprint (l : Layout) (p : Nat) (fit : p + bytes l ≤ W64) (x : UInt8) :
    addr l p x = p + offset l x ∧
    p ≤ addr l p x ∧ addr l p x + width l ≤ p + bytes l := by
  have := area l x
  have : 0 < width l := by cases l <;> decide
  rw [addr,Nat.mod_eq_of_lt (by omega)]
  omega

theorem window (m : Nat → UInt8) (p i n j k : Nat) (fit : j + k ≤ n) :
    ((slice m p i n).drop j).take k = slice m p (i+j) k := by
  induction j generalizing i n with
  | zero =>
    simp only [Nat.add_zero,List.drop_zero]
    induction k generalizing n i with
    | zero => simp [slice]
    | succ k ih =>
      cases n with
      | zero => omega
      | succ n => simp only [slice,List.take_succ_cons, ih (i+1) n (by omega)]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [slice,List.drop_succ_cons,ih (i+1) n (by omega),show i+1+j = i+j.succ by omega]

theorem rebase (m : Nat → UInt8) (p i k : Nat) :
    slice m p i k = slice m (p+i) 0 k := by
  suffices h : ∀ j, slice m p (i+j) k = slice m (p+i) j k from h 0
  intro j
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [slice, Nat.add_assoc, ih]

/-- The effective address uses a zero-extended input and a scaled index. -/
def read (l : Layout) (m : Nat → UInt8) (p : Nat) (x : UInt8) :=
  load (slice m (addr l p x) 0 (width l))

theorem fetched (l : Layout) (m : Nat → UInt8) (p : Nat)
    (fit : p + bytes l ≤ W64) (x : UInt8) :
    read l m p x = word l (slice m p 0 (bytes l)) x := by
  rw [read, (footprint l p fit x).1, ← rebase,word,← offset,window m p 0 _ _ _ (area l x), Nat.zero_add]

structure Reg where
  ecx : Nat
  r8d : Nat

/-- The guard returns the original seed on empty input. We normalize it
    to a related pair before the loop so the same exit formula applies. -/
def init (l : Layout) (s : Nat) : Reg := ⟨width l * s, s⟩

def key (l : Layout) (r : Reg) := (r.ecx % 256) % (8 * width l)

def finish : Layout → Reg → Nat
  | .p32, r => r.r8d % 8
  | .p64, r => r.ecx / 8 % 8

def related (l : Layout) (n : Nat) (r : Reg) :=
  key l r = width l * n ∧ finish l r = n

theorem start (l : Layout) (s : Nat) (h : s < 8) : related l s (init l s) := by
  cases l <;> simp only [related,init,key,width,finish] <;> omega

/-- v is the word after SHR by the masked CL. Keep the low 32 bits for
    the register moves, SHL and BT. The carry is consumed by ADC. -/
def advance (l : Layout) (v : Nat) : Reg × Bool :=
  let low := v % W32
  match l with
  | .p32 => (⟨(low*4)%W32, low⟩, decide (low / 8 % 2 = 1))
  | .p64 => (⟨low,low⟩, decide (low / 64 % 2 = 1))

theorem lane (l : Layout) (v n : Nat) (e : Bool) (hn : n < 8)
    (eq : v % base l = stride l * (n + 8 * Fold.weight e)) :
    related l n (advance l v).1 ∧ (advance l v).2 = e := by
  cases l <;> cases e <;>
    simp only [advance,base,width,stride,Fold.weight,related,key,finish,W32,
      decide_eq_true_eq,decide_eq_false_iff_not] at * <;> omega

def step (l : Layout) (m : Nat → UInt8) (p : Nat) : Fold.Step Reg :=
  fun r x => advance l (read l m p x / 2 ^ key l r)

theorem simulate (l : Layout) (t : Spec) (small : t.last.toNat < 8)
    (m : Nat → UInt8) (p : Nat) (fit : p + bytes l ≤ W64)
    (contents : slice m p 0 (bytes l) = encoded l t)
    (s : State t) (r : Reg) (rel : related l s.val r) (x : UInt8) :
    related l (t.rule s x).1.val (step l m p r x).1 ∧
      (step l m p r x).2 = (t.rule s x).2 := by
  unfold step
  rw [rel.1,fetched l m p fit x,contents]
  exact lane l _ _ _ (by have := (t.rule s x).1.isLt; omega) (extract l t small s x)

theorem through (l : Layout) (t : Spec) (small : t.last.toNat < 8)
    (m : Nat → UInt8) (p : Nat) (fit : p + bytes l ≤ W64)
    (contents : slice m p 0 (bytes l) = encoded l t)
    (s : State t) (r : Reg) (rel : related l s.val r) (xs : Traverse.Bytes) :
    related l (Fold.run t.rule s xs).1.val (Fold.run (step l m p) r xs).1 ∧
    (Fold.run (step l m p) r xs).2 = (Fold.run t.rule s xs).2 := by
  induction xs generalizing s r with
  | nil => exact ⟨rel,rfl⟩
  | cons x xs ih =>
    have ⟨h,e⟩ := simulate l t small m p fit contents s r rel x
    have ⟨f,c⟩ := ih _ _ h
    refine ⟨f, ?_⟩
    simp only [Fold.run,e,c]

#print axioms footprint
#print axioms through
end Splendida.Packed
