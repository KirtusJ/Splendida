import Splendida.Representation

/-! Canonical serialization and the load addressed by a single input byte.
    Separate a byte-row theorem from the masked register operations. -/
namespace Splendida.Packed
open Traverse Representation

inductive Layout where | p32 | p64 deriving DecidableEq

def width : Layout → Nat | .p32 => 4 | .p64 => 8

def base (l : Layout) := 2 ^ width l

def stride : Layout → Nat | .p32 => 1 | .p64 => 8

def little : Nat → Nat → Bytes
  | 0, _ => []
  | n+1, k => UInt8.ofNat k :: little n (k / 256)

def load : Bytes → Nat
  | [] => 0
  | b::bs => b.toNat + 256 * load bs

theorem little_length (w k : Nat) : (little w k).length = w := by
  induction w generalizing k <;> simp [little, *]

theorem load_little {k w : Nat} (hk : k < 256 ^ w) : load (little w k) = k := by
  induction w generalizing k with
  | zero => simp at hk; simp [little,load]; omega
  | succ w ih =>
    rw [Nat.pow_succ] at hk
    simp only [little, load, UInt8.toNat_ofNat',
      ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr hk)]
    exact Nat.mod_add_div _ 256

/-- Low field first. Padding must be zero even for unreachable fields. -/
def pack (B : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | i, k+1 => f i + B * pack B f (i+1) k

theorem fits {B : Nat} {f : Nat → Nat} (h : ∀ i, f i < B) (i n : Nat) :
    pack B f i n < B^n := by
  induction n generalizing i with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack, Nat.pow_succ, Nat.mul_comm (B^k)]
    have bound := Nat.mul_le_mul_left B (ih (i+1))
    rw [Nat.mul_succ] at bound
    have := h i
    omega

theorem slot {B : Nat} {f : Nat → Nat} (h : ∀ i, f i < B)
    (i n q : Nat) (hq : q < n) :
    (pack B f i n / B^q) % B = f (i+q) := by
  induction q generalizing i n with
  | zero =>
    cases n with
    | zero => omega
    | succ k => rw [Nat.pow_zero,Nat.div_one,pack,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (h i), Nat.add_zero]
  | succ q ih =>
    cases n with
    | zero => omega
    | succ k =>
      have pos : B > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) (h i)
      rw [Nat.pow_succ, Nat.mul_comm (B^q), ← Nat.div_div_eq_div_mul, pack,
        Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (h i), Nat.zero_add,
        ih (i+1) k (by omega), show i+1+q = i+q.succ by omega]

def field (l : Layout) (t : Spec) (x : UInt8) (i : Nat) : Nat :=
  if h : i < t.last.toNat+1 then
    let e := t.rule ⟨i,h⟩ x
    stride l * (e.1.val + 8 * Fold.weight e.2)
  else 0

theorem narrow (l : Layout) (t : Spec) (x : UInt8) (small : t.last.toNat < 8)
    (i : Nat) : field l t x i < base l := by
  unfold field
  split
  next h =>
    have hi := (t.rule ⟨i,h⟩ x).1.isLt
    have he := Fold.weight_le_one (t.rule ⟨i,h⟩ x).2
    cases l
    · change 1 * (_ + 8 * _) < 16; omega
    · change 8 * (_ + 8 * _) < 256; omega
  next => cases l <;> decide

def line (l : Layout) (t : Spec) (x : Nat) :=
  little (width l) (pack (base l) (field l t (UInt8.ofNat x)) 0 8)

def rowsAt (l : Layout) (t : Spec) : Nat → Nat → Bytes
  | _, 0 => []
  | x, n+1 => line l t x ++ rowsAt l t (x+1) n

def encoded (l : Layout) (t : Spec) := rowsAt l t 0 256

theorem rows_size (l : Layout) (t : Spec) (i n : Nat) :
    (rowsAt l t i n).length = width l * n := by
  induction n generalizing i with
  | zero => simp [rowsAt]
  | succ n ih => simp only [rowsAt, List.length_append, ih, line, little_length, Nat.mul_succ, Nat.add_comm]

theorem get_line (l : Layout) (t : Spec) (i n x : Nat) (h : x < n) :
    ((rowsAt l t i n).drop (width l * x)).take (width l) = line l t (i+x) := by
  have size (j : Nat) : (line l t j).length = width l := little_length _ _
  induction x generalizing i n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.mul_zero, List.drop_zero, rowsAt, Nat.add_zero]
      exact List.take_left' (size i)
  | succ x ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [rowsAt, Nat.mul_succ, Nat.add_comm (width l * x), ← List.drop_drop,
        List.drop_left' (size i), ih (i+1) n (by omega), show i+1+x = i+x.succ by omega]

def word (l : Layout) (data : Bytes) (x : UInt8) :=
  load ((data.drop (width l * x.toNat)).take (width l))

theorem extract (l : Layout) (t : Spec) (small : t.last.toNat < 8)
    (q : State t) (x : UInt8) :
    (word l (encoded l t) x / 2^(width l * q.val)) % base l =
      stride l * ((t.rule q x).1.val + 8 * Fold.weight (t.rule q x).2) := by
  have lim : base l ^ 8 = 256 ^ width l := by cases l <;> decide
  have tmp := fits (narrow l t x small) 0 8
  rw [lim] at tmp
  rw [word, encoded, get_line l t 0 256 x.toNat (UInt8.toNat_lt x), Nat.zero_add,
    line, UInt8.ofNat_toNat, load_little tmp, Nat.pow_mul, ← base,
    slot (narrow l t x small) 0 8 q.val (by have := q.isLt; omega), Nat.zero_add,
    field, dif_pos q.isLt]

#print axioms extract
end Splendida.Packed
