import Splendida.Octet
import Splendida.Runs

/-! Construct complete 64-byte words from the arithmetic classifier.
    No per-input precision hypothesis is needed for these words. -/
namespace Splendida.Triplet
open Splendida.Octet Splendida.Runs Splendida.Fold Splendida.Representation

abbrev Block := Fin 64 → UInt8

def eighth (x : Block) (i j : Fin 8) : UInt8 :=
  x ⟨8 * i.val + j.val, by omega⟩

def special (a b c x : UInt8) : Bool :=
  decide ((x = a ∨ x = b) ∨ x = c)

def byteFlags (a b c : UInt8) (xs : Fin 8 → UInt8) : UInt8 :=
  let w := pack 8 xs
  let hits := mark w a ||| mark w b ||| mark w c
  UInt8.ofBitVec ((gather hits).extractLsb' 0 8)

def mask (a b c : UInt8) (x : Block) : BitVec 64 :=
  pack 8 (fun i => byteFlags a b c (eighth x i))

theorem at_lane (a b c : UInt8) (x : Block) (i j : Fin 8) :
    (mask a b c x).getLsbD (8 * i.val + j.val) = special a b c (eighth x i j) := by
  have h := congrArg (fun z : BitVec 8 => z.getLsbD j.val)
    (lane_pack (fun k => byteFlags a b c (eighth x k)) i)
  simp only [lane, BitVec.getLsbD_extractLsb', j.isLt, decide_true,
    Bool.true_and, byteFlags, UInt8.toBitVec_ofBitVec, Nat.zero_add] at h
  refine h.trans ?_
  exact Bool.eq_iff_iff.mpr (by simp only [special, decide_eq_true_eq, triplet_iff])

def word (a b c : UInt8) (x : Block) : Word (special a b c) where
  bytes := List.ofFn x
  mask := mask a b c x
  fits := by simp
  bits := by
    intro i h
    have hi : i < 64 := by simpa using h
    have q := at_lane a b c x ⟨i / 8, by omega⟩ ⟨i % 8, by omega⟩
    simpa only [List.getElem_ofFn, eighth, Nat.div_add_mod] using q

theorem preserve {S : Type} (step : Step S) (a b c : UInt8)
    (h : Stable step (special a b c)) (s : S) (xs : List Block) :
    run step s (extractWords (special a b c) true (xs.map (word a b c))) =
      run step s (xs.flatMap List.ofFn) := by
  rw [words_preserve step _ h]
  rw [List.flatMap_map]
  rfl

#print axioms preserve
end Splendida.Triplet
