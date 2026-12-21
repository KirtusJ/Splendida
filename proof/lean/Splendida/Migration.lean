import Splendida.Landing
import Splendida.RegisterProof

/-! Two distinct checked ER01 programs with a shared latent circuit.
    A replayed old prefix, a possibly empty transition interval, and a
    new suffix in a separate immutable buffer. -/
namespace Splendida.Migration
open Traverse Representation CheckedRun Cascade Handoff

structure View (k : Circuit) (abi : Abi) (tab mapping image cert : Bytes) where
  spec : Spec
  rep : Pair k → State spec
  instructions : List RegisterRule.Rule
  encode : State spec → UInt8
  parsed : readTable tab = some spec
  chosen : readMap k spec mapping = some rep
  decoded : RegisterImage.decode abi image = some instructions
  supplied : mapFor abi spec.last cert = some encode
  typed : RegisterRule.typed instructions = true
  injective : ∀ x y, encode x = encode y → x = y
  reset : rep (0,0) = 0 ∧ encode 0 = 0
  onto : ∀ y, ∃ p, rep p = y
  agree : Fold.Agrees (step k) spec.rule rep
  run : ∀ (mem : Nat → UInt8) (base len : Nat) (s : State spec),
      let n := len % Cursor.W32
      let out := Fold.run spec.rule s (Cursor.slice mem base 0 n)
      base + n ≤ Cursor.W64 →
      ∃ d, Countdown.run (RegisterRule.step instructions) mem base len (encode s) = some d ∧
        d.ptr = (base+n)%Cursor.W64 ∧ d.left = 0 ∧ d.count ≤ n ∧
        d.trace = (List.range n).map (fun j => base+j) ∧
        d.st = encode out.1 ∧ d.count = out.2 ∧
        packed d.st d.count % 4294967296 = out.2 ∧
        packed d.st d.count / 4294967296 % 256 = (encode out.1).toNat ∧
        packed d.st d.count < 1099511627776

theorem view (a b d t f i m : Bytes) (abi : Abi)
    (one : Cascade.Claim a b d t f)
    (two : RegisterProof.Claim abi i t m) :
    ∃ k, readInputs a b d = some k ∧ Nonempty (View k abi t f i m) := by
  obtain ⟨k,u,r,h,t0,fr,z,all,ag,_⟩ := one
  obtain ⟨p,v,e,decoded,t1,enc,typed,init,inj,_,runs⟩ := two
  have same := Option.some.inj (t0.symm.trans t1)
  subst v
  exact ⟨k,h,⟨⟨u,r,p,e,t0,fr,decoded,enc,typed,inj,⟨z,init⟩,all,ag,runs⟩⟩⟩

variable {k : Circuit} {u v : Abi} {t f i m r g j n : Bytes}
variable (old : View k u t f i m) (new : View k v r g j n)

/-- No common memory assumption across calls. Any original pair may be used.
    The middle bytes are handled by tracking all alternatives without guessing
    which left state or length was present at the old boundary. -/
def Valid : Prop :=
  ∀ (p : Pair k) (mem : Nat → UInt8) (lo len : Nat),
    let size := len % Cursor.W32
    let past := Cursor.slice mem lo 0 size
    let cut := Fold.run (step k) p past
    let observed := old.rep cut.1
    lo + size ≤ Cursor.W64 →
    ∃ out, Countdown.run (RegisterRule.step old.instructions) mem lo len
        (old.encode (old.rep p)) = some out ∧
      out.trace = (List.range size).map (fun j => lo+j) ∧
      out.st = old.encode observed ∧ out.count = cut.2 ∧
      ∀ (gap : Bytes) (y : State new.spec),
      Only (afterBytes new.spec.rule (fiber old.rep new.rep observed) gap) y →
      ∀ (buf : Nat → UInt8) (base count : Nat),
        let w := count % Cursor.W32
        let rest := Cursor.slice buf base 0 w
        let answer := Fold.run (step k) p (past ++ (gap ++ rest))
        base + w ≤ Cursor.W64 →
        ∃ z, Countdown.run (RegisterRule.step new.instructions) buf base count
            (new.encode y) = some z ∧
          z.trace = (List.range w).map (fun j => base+j) ∧
          z.st = new.encode (new.rep answer.1) ∧
          out.count + (Fold.run old.spec.rule observed gap).2 + z.count = answer.2

theorem switch_valid : Valid old new := by
  intro p mem lo len size past cut observed fit
  obtain ⟨out,call,_,_,_,trace,st,ct,_⟩ := old.run mem lo len (old.rep p) fit
  rw [Fold.run_encode _ _ _ old.agree] at st ct
  refine ⟨out,call,trace,st,ct,?_⟩
  intro gap y ok buf base count w rest answer fits
  obtain ⟨z,call',_,_,_,trace',st',ct',_⟩ := new.run buf base count y fits
  have both := Handoff.resume old.rep new.rep observed (step k) old.spec.rule
    new.spec.rule old.agree new.agree gap rest y ok cut.1 rfl
  change z.st = new.encode (Fold.run new.spec.rule y rest).1 at st'
  change z.count = (Fold.run new.spec.rule y rest).2 at ct'
  refine ⟨z,call',trace',?_,?_⟩
  · rw [st', both.1]
    unfold answer
    rw [Fold.run_append _ p past (gap ++ rest)]
  · change out.count = cut.2 at ct
    rw [ct, ct', Nat.add_assoc, both.2]
    unfold answer
    rw [Fold.run_append _ p past (gap ++ rest)]

def Claim (u v : Abi) (a b d t f i m r g j n : Bytes) : Prop :=
  ∃ (k : Circuit) (x : View k u t f i m) (y : View k v r g j n),
    readInputs a b d = some k ∧ Valid x y ∧ Valid y x

theorem join (u v : Abi) (a b d t f i m r g j n : Bytes)
    (p : Cascade.Claim a b d t f) (x : RegisterProof.Claim u i t m)
    (q : Cascade.Claim a b d r g) (y : RegisterProof.Claim v j r n) :
    Claim u v a b d t f i m r g j n := by
  obtain ⟨z,src,⟨left⟩⟩ := view _ _ _ _ _ _ _ _ p x
  obtain ⟨w,other,⟨right⟩⟩ := view _ _ _ _ _ _ _ _ q y
  have same := Option.some.inj (src.symm.trans other)
  subst w
  exact ⟨z,left,right,src,switch_valid left right,switch_valid right left⟩

/-- Keep both copies of the three input tables in the final proposition,
    including the second copy when the proof names are already allocated. -/
def Anchored (u v : Abi) (a b d t f i m a' b' d' r g j n : Bytes) : Prop :=
  a = a' ∧ b = b' ∧ d = d' ∧ Claim u v a b d t f i m r g j n

theorem anchor (u v : Abi) (a b d t f i m a' b' d' r g j n : Bytes)
    (p : Cascade.Claim a b d t f) (x : RegisterProof.Claim u i t m)
    (q : Cascade.Claim a' b' d' r g) (y : RegisterProof.Claim v j r n)
    (h : a = a') (k : b = b') (l : d = d') :
    Anchored u v a b d t f i m a' b' d' r g j n := by
  subst a' b' d'
  exact ⟨rfl,rfl,rfl,join u v _ _ _ _ _ _ _ _ _ _ _ p x q y⟩

#print axioms anchor
#print axioms join
end Splendida.Migration
