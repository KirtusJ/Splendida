import Splendida.Machine

/- A byte-driven, ordinary near-return projection. Each step inspects one
   instruction at the front of the remaining immutable code. No loader. -/
namespace Splendida.Threshold

inductive Port where
  | sysv | win
  deriving DecidableEq, Repr

def Port.modRM : Port → UInt8
  | .sysv => 0xff
  | .win  => 0xf9

def cmpBytes (r : Port) : Comparison → Bytes
  | .short a => [0x83, r.modRM, a]
  | .wide a b c d => [0x81, r.modRM, a, b, c, d]

def encode (r : Port) : Program → Bytes
  | .below c => [0x31, 0xc0] ++ cmpBytes r c ++ [0x0f, 0x92, 0xc0, 0xc3]
  | .inclusive c => [0x31, 0xc0] ++ cmpBytes r c ++ [0x0f, 0x96, 0xc0, 0xc3]
  | .borrowNegate c => cmpBytes r c ++ [0x19, 0xc0, 0xf7, 0xd8, 0xc3]

theorem original (p : Program) : encode .sysv p = p.bytes := by
  cases p with
  | below c | inclusive c | borrowNegate c => cases c <;> rfl

inductive Op where
  | clearA | clearD | movDI
  | compare (port : Port) (k : Comparison)
  | setB | setBE | sbb | neg | ret

/-- Follow a single byte encoding. Two control instructions are deliberately
    included which can never occur in a proof of acceptance. -/
def front : Bytes → Option (Op × Bytes)
  | 0x31 :: 0xc0 :: rest => some (.clearA, rest)
  | 0x31 :: 0xd2 :: rest => some (.clearD, rest)
  | 0x89 :: 0xff :: rest => some (.movDI, rest)
  | 0x83 :: 0xff :: a :: rest => some (.compare .sysv (.short a), rest)
  | 0x83 :: 0xf9 :: a :: rest => some (.compare .win (.short a), rest)
  | 0x81 :: 0xff :: a :: b :: c :: d :: rest =>
      some (.compare .sysv (.wide a b c d), rest)
  | 0x81 :: 0xf9 :: a :: b :: c :: d :: rest =>
      some (.compare .win (.wide a b c d), rest)
  | 0x0f :: 0x92 :: 0xc0 :: rest => some (.setB, rest)
  | 0x0f :: 0x96 :: 0xc0 :: rest => some (.setBE, rest)
  | 0x19 :: 0xc0 :: rest => some (.sbb, rest)
  | 0xf7 :: 0xd8 :: rest => some (.neg, rest)
  | 0xc3 :: rest => some (.ret, rest)
  | _ => none

private def parse (src : Bytes) : Option (Port × Program) := do
  let (a, u) ← front src
  let (b, v) ← front u
  let (c, w) ← front v
  let (.ret, []) ← front w | none
  match a, b, c with
  | .clearA, .compare r k, .setB => some (r, .below k)
  | .clearA, .compare r k, .setBE => some (r, .inclusive k)
  | .compare r k, .sbb, .neg => some (r, .borrowNegate k)
  | _, _, _ => none

def read (src : Bytes) : Option (Port × Program) :=
  match parse src with
  | some (r,p) => if src = encode r p then some (r,p) else none
  | none => none

theorem parse_back (r : Port) (p : Program) : parse (encode r p) = some (r,p) := by
  cases p with
  | below c | inclusive c | borrowNegate c => cases c <;> cases r <;> rfl

theorem exact (src : Bytes) (r : Port) (p : Program) :
    read src = some (r,p) ↔ src = encode r p := by
  constructor
  · intro h
    unfold read at h
    split at h
    · split at h
      · cases h
        assumption
      · contradiction
    · contradiction
  · rintro rfl
    simp [read, parse_back]

/-- Both possible argument registers are retained. RDX is named for an
    adverse control. The other eleven registers and memory are arbitrary. -/
structure CPU where
  work : Work
  di : Wide
  cx : Wide
  dx : Wide
  other : Fin 11 → Wide
  sp : Wide
  pc : Wide
  read64 : Wide → Wide

def argument (r : Port) (s : CPU) : Word :=
  low (match r with | .sysv => s.di | .win => s.cx)

def unsigned (w : Word) : Wide := w.zeroExtend 64

def next (op : Op) (s : CPU) : CPU :=
  let w := s.work
  match op with
  | .clearA => {s with work := clear w}
  | .clearD => {s with dx := 0, work := ⟨w.rax, false, true⟩}
  | .movDI => {s with di := unsigned (low s.di)}
  | .compare r k => {s with work := cmp w (argument r s) k.constant}
  | .setB => {s with work := {w with rax := setAL w w.cf}}
  | .setBE => {s with work := {w with rax := setAL w (w.cf || w.zf)}}
  | .sbb =>
    let v := sbbSelf w
    {s with work := ⟨unsigned v, w.cf, decide (v = 0)⟩}
  | .neg =>
    let v := low w.rax
    {s with work := ⟨unsigned (-v), decide (v ≠ 0), decide (v = 0)⟩}
  | .ret => {s with pc := s.read64 s.sp, sp := s.sp + 8}

/-- The consumed prefix advances PC on a non-return step. A normal return
    succeeds only with an empty suffix. Fuel limits the *number* of steps. -/
def execute : Nat → Bytes → CPU → Option (List Wide × CPU)
  | 0, _, _ => none
  | n+1, src, s =>
    match front src with
    | none => none
    | some (.ret, tail) => if tail.isEmpty then some ([s.pc], next .ret s) else none
    | some (op, tail) =>
      let after := next op s
      let more := execute n tail {after with pc := s.pc + BitVec.ofNat 64 (src.length - tail.length)}
      more.map fun z => (s.pc :: z.1, z.2)

/-- Forget just CF and ZF on exit. The return target is still observed. -/
def observe (s : CPU) : CPU := {s with work := ⟨s.work.rax, false, false⟩}

def returned (s : CPU) (y : Wide) : CPU :=
  {s with work := ⟨y, false, false⟩, pc := s.read64 s.sp, sp := s.sp + 8}

def evaluate (src : Bytes) (s : CPU) : Option CPU :=
  (execute 4 src s).map (fun z => observe z.2)

private theorem low_unsigned (x : Word) : low (unsigned x) = x := by
  simp [low, unsigned]

theorem instruction_refinement (r : Port) (p : Program) (s : CPU) :
    evaluate (encode r p) s = some (returned s (body p (argument r s) s.work)) := by
  cases p with
  | below c | inclusive c => cases c <;> cases r <;> rfl
  | borrowNegate c =>
    change _ = some (returned s (unsigned (-sbbSelf (cmp s.work (argument r s) c.constant))))
    rw [← low_unsigned (sbbSelf (cmp s.work (argument r s) c.constant))]
    cases c <;> cases r <;> rfl

/-- Locations of all four instructions relative to entry. Reducing the last
    operand from four bytes to one moves every later instruction. -/
def locations : Program → List Wide
  | .below (.short _) | .inclusive (.short _) => [0, 2, 5, 8]
  | .below (.wide ..) | .inclusive (.wide ..) => [0, 2, 8, 11]
  | .borrowNegate (.short _) => [0, 3, 5, 7]
  | .borrowNegate (.wide ..) => [0, 6, 8, 10]

theorem schedule (r : Port) (p : Program) (s : CPU) :
    (execute 4 (encode r p) s).map Prod.fst =
      some ((locations p).map (s.pc + ·)) := by
  have path (a b c : Wide) :
      some [s.pc, s.pc+a, s.pc+a+b, s.pc+a+b+c] =
        some ([0, a, a+b, a+(b+c)].map (s.pc + ·)) := by
    simp [BitVec.add_assoc]
  cases p with
  | below c | inclusive c =>
    cases c with
    | short => cases r <;> exact path 2 3 3
    | wide => cases r <;> exact path 2 6 3
  | borrowNegate c =>
    cases c with
    | short => cases r <;> exact path 3 2 2
    | wide => cases r <;> exact path 6 2 2

def post (s : CPU) (r : Port) (k : Word) : CPU :=
  returned s (if (argument r s).toNat ≤ k.toNat then 1 else 0)

def Correct (r : Port) (k : Word) (src : Bytes) : Prop :=
  ∀ s, evaluate src s = some (post s r k)

/-- Bind a raw input to the receiver's port. An ABI refusal has no promised
    numerical discrepancy, and a supported mismatch has a least one. -/
inductive Result where
  | outside | wrongPort (found : Port)
  | accepts | mismatch (x : Word) (actual expected : Bool)
  deriving DecidableEq, Repr

def assess (r : Port) (k : Word) (src : Bytes) : Result :=
  match read src with
  | none => .outside
  | some (found, p) =>
    if found ≠ r then .wrongPort found
    else if cutoff p = k.toNat + 1 then .accepts
    else
      let x := witness p k
      .mismatch x (decide (x.toNat < cutoff p)) (decide (x.toNat ≤ k.toNat))

theorem correct_iff (r : Port) (p : Program) (k : Word) :
    Correct r k (encode r p) ↔ cutoff p = k.toNat + 1 := by
  constructor
  · intro good
    by_cases different : cutoff p = k.toNat + 1
    · exact different
    let x := witness p k
    let s : CPU := ⟨⟨0,false,false⟩, unsigned x, unsigned x, 0, fun _ => 0, 0, 0, fun _ => 0⟩
    have arg : argument r s = x := by cases r <;> exact low_unsigned x
    have y := good s
    rw [instruction_refinement, post, arg] at y
    have value := congrArg (fun q => q.work.rax) (Option.some.inj y)
    exact ((firstDifference p k different s.work).1 value).elim
  · intro cut s
    simp only [instruction_refinement, fullResult, cut, Nat.lt_succ_iff, post]

theorem accepts_iff (r : Port) (k : Word) (src : Bytes) :
    assess r k src = .accepts ↔ (∃ p, src = encode r p) ∧ Correct r k src := by
  constructor
  · intro h
    unfold assess at h
    split at h
    · contradiction
    · rename_i found p parsed
      split at h
      · contradiction
      · rename_i eq
        have e : found = r := by simpa using eq
        subst found
        have same := (exact src r p).mp parsed
        subst src
        split at h
        · exact ⟨⟨p,rfl⟩,(correct_iff r p k).mpr (by assumption)⟩
        · contradiction
  · rintro ⟨⟨p,rfl⟩, h⟩
    simp [assess, (exact _ r p).mpr rfl, (correct_iff r p k).mp h]

theorem port_iff (r found : Port) (k : Word) (src : Bytes) :
    assess r k src = .wrongPort found ↔ found ≠ r ∧ ∃ p, src = encode found p := by
  constructor
  · intro h
    unfold assess at h
    split at h
    · contradiction
    · rename_i f p parsed
      split at h
      · cases h
        exact ⟨by assumption, p, (exact _ _ _).mp parsed⟩
      · split at h <;> contradiction
  · rintro ⟨h,p,rfl⟩
    simp [assess, (exact _ found p).mpr rfl, h]

theorem unsupported_iff (r : Port) (k : Word) (src : Bytes) :
    assess r k src = .outside ↔ ¬ ∃ a p, src = encode a p := by
  constructor
  · rintro h ⟨a,p,rfl⟩
    simp only [assess, (exact _ a p).mpr rfl] at h
    split at h
    · contradiction
    · split at h <;> contradiction
  · intro no
    unfold assess
    split
    · rfl
    · rename_i a p got
      exact (no ⟨a,p, (exact _ _ _).mp got⟩).elim

theorem least (r : Port) (k : Word) (src : Bytes) (x : Word) (a b : Bool)
    (h : assess r k src = .mismatch x a b) :
    a ≠ b ∧ b = decide (x.toNat ≤ k.toNat) ∧
    (∀ s : CPU, argument r s = x →
      evaluate src s = some (returned s (if a then 1 else 0))) ∧
    ∀ s : CPU, (argument r s).toNat < x.toNat →
      evaluate src s = some (post s r k) := by
  unfold assess at h
  split at h
  · contradiction
  · rename_i found p parsed
    split at h
    · contradiction
    · rename_i eq
      have e : found = r := by simpa using eq
      subst found
      have same := (exact src r p).mp parsed
      subst src
      split at h
      · contradiction
      · rename_i diff
        cases h
        refine ⟨?_, rfl, ?_, ?_⟩
        · have fail := (firstDifference p k diff ⟨0,false,false⟩).1
          rw [fullResult] at fail
          intro same
          apply fail
          simpa only [decide_eq_true_eq] using
            congrArg (fun y : Bool => if y then (1 : Wide) else 0) same
        · intro s arg
          rw [instruction_refinement, fullResult, arg]
          simp
        · intro s before
          rw [instruction_refinement, (firstDifference p k diff s.work).2 _ before]
          rfl

end Splendida.Threshold
