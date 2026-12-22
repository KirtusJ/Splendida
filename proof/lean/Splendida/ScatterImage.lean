import Splendida.LoadPlan
import Splendida.RegisterWidth
import Splendida.Slots
import Splendida.Representation

/-! EW01 transfer in the decoded model. The input is a checked EF01 source
    and an exact second image. The meanings of the instruction patterns,
    the frame contract and valid memory remain machine-level premises. -/
namespace Splendida.ScatterImage
open Traverse Register Representation

/-- The ADD belongs to the source and remains after the new store guard. -/
structure Cut where
  front : Bytes
  lane : Reg
  back : Bytes
  before : List Instruction
  after : List Instruction

def add : Reg → Bytes
  | .input => [0x44,1,0xc0]
  | .state => [0x44,1,0xd0]
  | .temp  => [0x44,1,0xd8]

def testSelf : Reg → UInt8
  | .input => 0xc0
  | .state => 0xd2
  | .temp  => 0xdb

def Cut.body (c : Cut) := c.front ++ add c.lane ++ c.back
def Cut.program (c : Cut) := c.before ++ Instruction.emit c.lane :: c.after

/-- Walk instruction boundaries. An immediate containing 0x44 is not an ADD. -/
def locate : Nat → Bytes → Option (Nat × Reg)
  | 0, _ => none
  | fuel+1, bytes => do
    let (i, rest) ← Traverse.first bytes
    match i with
    | .emit r => return (0,r)
    | .put .. =>
      let (offset,r) ← locate fuel rest
      return (bytes.length - rest.length + offset,r)

def recover (a : Abi) (source : Bytes) : Option Cut := do
  let n := source.length - ((entry a).length + 31)
  guard (6 ≤ n ∧ n ≤ 114)
  let body := (source.drop ((entry a).length + 15)).take n
  let (k,r) ← locate 38 body
  let front := body.take k
  let back := body.drop (k+3)
  return ⟨front,r,back,← Traverse.read 38 front,← Traverse.read 38 back⟩

/-- The cut is only a suggestion. Check the exact source frame, both
    fragments and the typed program that includes the intervening ADD. -/
def Binds (a : Abi) (source : Bytes) (c : Cut) : Prop :=
  source = Traverse.frame a c.body ∧
  Traverse.read 38 c.front = some c.before ∧
  Traverse.read 38 c.back = some c.after ∧
  Traverse.decode a source = some c.program

instance (a : Abi) (source : Bytes) (c : Cut) : Decidable (Binds a source c) := by
  unfold Binds
  infer_instance

def prologue : Abi → Bytes
  | .sysv => [0xf3,0x0f,0x1e,0xfa,0x48,0x89,0xf9]
  | .windows => [0xf3,0x0f,0x1e,0xfa]

/-- Input check, fenced load, split body with a fenced indexed store,
    loop latch, retry from the original frame, and the two returns. -/
def literal (a : Abi) (c : Cut) : Bytes :=
  let span := c.body.length + 46
  prologue a ++
    [0x31,0xd2,0x8b,0x41,20,0x3b,0x41,16,0x77,4,0x48,0x8b,0x51,8] ++
    [0x31,0xc0,0x45,0x31,0xc9,0x45,0x31,0xdb,0x44,0x0f,0xb6,0x51,24,
     0x44,0x3b,0x49,20,0x0f,0x83] ++ Packed.little 4 span ++
    [0x0f,0xae,0xe8,0x4c,0x8b,1,0x47,0x0f,0xb6,4,8] ++ c.front ++
    [0x48,0x85,0xd2,0x74,17,0x45,0x85,testSelf c.lane,0x74,12,
     0x3b,0x41,16,0x73,7,0x0f,0xae,0xe8,0x44,0x89,0x0c,0x82] ++
    add c.lane ++ c.back ++
    [0x41,0xff,0xc1,0x44,0x3b,0x49,20,0x0f,0x82] ++ Packed.little 4 (Cursor.W32-span) ++
    [0x48,0x85,0xd2,0x75,28,0x85,0xc0,0x74,24,0x3b,0x41,16,0x77,13,
     0x48,0x8b,0x51,8,0x48,0x85,0xd2,0x0f,0x85] ++ Packed.little 4 (Cursor.W32-(span+50)) ++
    [0x48,0x0f,0xba,0xe8,63,0xc3,0x49,0xc1,0xe2,32,0x4c,9,0xd0,0xc3]

/-- Resolve all ten signed displacements from the submitted bytes.
    All three ways of skipping the store return to the same original ADD. -/
def placed (a : Abi) (c : Cut) (image : Bytes) : Bool :=
  let pass := (prologue a).length + 14
  let head := pass + 23
  let gate := head + 11 + c.front.length
  let resume := gate + 22
  let done := resume + 3 + c.back.length + 13
  let jump := LoadPlan.jumps image
  let atPC := LoadPlan.bytesAt image
  jump (pass-6) [0x77] 1 pass &&
  jump (head-6) [0x0f,0x83] 4 done &&
  atPC head [0x0f,0xae,0xe8,0x4c,0x8b,1,0x47,0x0f,0xb6,4,8] &&
  atPC (gate+5) [0x45,0x85,testSelf c.lane] &&
  jump (gate+3) [0x74] 1 resume &&
  jump (gate+8) [0x74] 1 resume &&
  jump (gate+13) [0x73] 1 resume &&
  atPC (gate+15) [0x0f,0xae,0xe8,0x44,0x89,0x0c,0x82] &&
  atPC resume (add c.lane) &&
  jump (done-6) [0x0f,0x82] 4 head &&
  jump (done+3) [0x75] 1 (done+33) &&
  jump (done+7) [0x74] 1 (done+33) &&
  jump (done+12) [0x77] 1 (done+27) &&
  jump (done+21) [0x0f,0x85] 4 pass

def layout (a : Abi) (source image : Bytes) : Bool :=
  match recover a source with
  | none => false
  | some c =>
    decide (image.length ≤ 245) && decide (Binds a source c) &&
    placed a c image && image == literal a c

def check (a : Abi) (source table cert image : Bytes) : Bool :=
  layout a source image && Representation.check a source table cert

theorem literal_length (a : Abi) (c : Cut) :
    (literal a c).length = c.body.length + (if a = .sysv then 131 else 128) := by
  simp only [literal, Cut.body, List.length_append, List.length_cons, List.length_nil,
    Packed.little_length]
  cases a <;> simp [prologue] <;> omega

/-- At most one scatter image can match a source and ABI, even if different
    policies or representations can certify that source. -/
theorem unique {a : Abi} {source left right : Bytes}
    (x : layout a source left = true) (y : layout a source right = true) : left = right := by
  unfold layout at x y
  cases h : recover a source with
  | none => simp [h] at x
  | some c =>
    simp only [h, Bool.and_eq_true, beq_iff_eq] at x y
    exact x.2.trans y.2.symm

private theorem eval_append (v : Run) (p q : List Instruction) :
    eval v (p ++ q) = eval (eval v p) q := by
  induction p generalizing v with
  | nil => rfl
  | cons i p ih => exact ih (runOne v i)

private theorem monotone (v : Run) (p : List Instruction) :
    v.adds ≤ (eval v p).adds ∧
    (v.adds = (eval v p).adds → (eval v p).count = v.count) := by
  induction p generalizing v with
  | nil => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | cons i p ih =>
    rw [eval]
    cases i with
    | put d e => exact ih (runOne v (.put d e))
    | emit r =>
      have next : v.adds + 1 ≤ (eval (runOne v (.emit r)) p).adds :=
        (ih (runOne v (.emit r))).1
      constructor
      · exact Nat.le_trans (Nat.le_succ _) next
      · intro h; omega

/-- The new TEST observes the event lane *before* the ADD. A suffix
    can overwrite that lane, so reading the final value would be wrong. -/
def sample (c : Cut) (s x j : UInt8) : Nat :=
  ((eval (enter s x j) c.before).lanes c.lane).toNat

def observed (c : Cut) (j : UInt8) : Fold.Step UInt8 := fun s x =>
  ((eval (enter s x j) c.program).lanes .state, decide (sample c s x j ≠ 0))

theorem at_add {a : Abi} {source : Bytes} {c : Cut} (ok : Binds a source c)
    (s x j : UInt8) :
    sample c s x j = Fold.weight (Register.step c.program s x).2 ∧
    observed c j s x = Register.step c.program s x := by
  let v := enter s x j
  let mid := eval v c.before
  let added := runOne mid (.emit c.lane)
  let out := eval added c.after
  have one := Traverse.accept ok.2.2.2 s x j
  have splitRun : eval v c.program = out := by
    rw [Cut.program, eval_append]
    rfl
  have once : out.adds = 1 := by rw [← splitRun]; exact one.1
  have lo : mid.adds + 1 ≤ out.adds := (monotone added c.after).1
  have left : v.adds = mid.adds := by change 0 = _; omega
  have right : added.adds = out.adds := by change mid.adds + 1 = _; omega
  have count : out.count = sample c s x j := by
    calc
      out.count = added.count := (monotone added c.after).2 right
      _ = mid.count + sample c s x j := rfl
      _ = 0 + sample c s x j := congrArg (· + _) ((monotone v c.before).2 left)
      _ = _ := Nat.zero_add _
  have bit : sample c s x j = Fold.weight (Register.step c.program s x).2 := by
    rw [← count, ← splitRun]
    exact congrArg Prod.snd one.2.2
  have state : (eval v c.program).lanes .state = (Register.step c.program s x).1 :=
    congrArg Prod.fst one.2.2
  refine ⟨bit, Prod.ext state ?_⟩
  change decide (sample c s x j ≠ 0) = _
  rw [bit]
  cases (Register.step c.program s x).2 <;> decide


private theorem infer_append (t : Typing) (p q : List Instruction) :
    infer t (p ++ q) = (infer t p).bind (fun u => infer u q) := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    simp only [List.cons_append, infer]
    cases inferOne t i with
    | none => rfl
    | some t' => exact ih t'

private theorem before_add {a : Abi} {source : Bytes} {c : Cut} (ok : Binds a source c) :
    ∃ t, infer start c.before = some t ∧ t.spent = false ∧ t.lanes c.lane = .bit := by
  have typedSource := Traverse.decode_typed ok.2.2.2
  cases found : infer start c.program with
  | none => simp [typed, found] at typedSource
  | some u =>
    rw [Cut.program, infer_append] at found
    obtain ⟨t,pre,post⟩ := Option.bind_eq_some.mp found
    obtain ⟨_,allowed,_⟩ := Option.bind_eq_some.mp post
    simp only [inferOne] at allowed
    split at allowed
    next ready => exact ⟨t,pre,by simpa using ready⟩
    next => contradiction

open RegisterWidth in
/-- TEST uses the entire dword. The lane is live and clean at this exact
    cut, even with arbitrary scratch bits. EAX still holds the entry count. -/
theorem gate32 {a : Abi} {source : Bytes} {c : Cut} (ok : Binds a source c)
    (n : DWord) (s x : UInt8) (scratch : Lane) :
    let m := execute c.before (RegisterWidth.entry n s x scratch)
    m.tally = put32 n ∧
    (dword (m.lanes c.lane)).toNat = Fold.weight (Register.step c.program s x).2 := by
  intro m
  obtain ⟨t,pre,fresh,bit⟩ := before_add ok
  have sim := RegisterWidth.progress (entry_refines n s x scratch) c.before t pre
  have live : t.lanes c.lane ≠ .dead := by rw [bit]; decide
  have count := sim.valid.smallCount
  rw [sim.valid.once, fresh] at count
  have zero : (eval (enter s x 0) c.before).count = 0 := Nat.eq_zero_of_le_zero count
  have tally : m.tally = put32 n := by
    have eq := sim.count
    rw [zero] at eq
    exact eq.trans (congrArg put32 (BitVec.add_zero _))
  refine ⟨tally, ?_⟩
  have lane : m.lanes c.lane = extend ((eval (enter s x 0) c.before).lanes c.lane) :=
    sim.reads c.lane live
  rw [lane, dword_extend, nat_extend32]
  exact (at_add ok s x 0).1

open RegisterWidth in
/-- Run the preceding input bytes with the original body. Reload the
    current byte and execute only the instructions up to the insertion. -/
def atGate (c : Cut) (q : UInt8) (pre : Bytes) (x : UInt8) (old : File Lane) : CPU :=
  let m := walk (execute c.program) (beginScan old (extend q)) pre
  execute c.before (reload (m.lanes .state) x (m.lanes .temp) m.tally)

open RegisterWidth in
def SlotClaim (t : Spec) (e : State t → UInt8) (c : Cut) : Prop :=
  ∀ (s : State t) (pre : Bytes) (x : UInt8) (tail : Bytes) (cap : Nat) (old : File Lane),
    (pre ++ x :: tail).length < 2^32 → cap < 2^32 →
    let m := atGate c (e s) pre x old
    let slot := (dword m.tally).toNat
    let bit := (dword (m.lanes c.lane)).toNat
    let past := Fold.run t.rule s pre
    slot = past.2 ∧ bit = Fold.weight (t.rule past.1 x).2 ∧
    ((Fold.run t.rule s (pre ++ x :: tail)).2 ≤ cap → bit ≠ 0 →
      slot < cap ∧ 4*slot + 4 ≤ 4*cap ∧ 4*cap < 2^34 ∧ pre.length < 2^32)

open RegisterWidth in
/-- For each emitting byte of a writing pass, the guarded slot is exactly
    the preceding event count and has room for four bytes. -/
theorem slot_bound {a : Abi} {source : Bytes} {c : Cut} (ok : Binds a source c)
    (t : Spec) (e : State t → UInt8) (agree : Fold.Agrees t.rule (Register.step c.program) e) :
    SlotClaim t e c := by
  intro s pre x tail cap old n32 cap32 m slot bit past
  have pre32 : pre.length < 2^32 := by
    simp only [List.length_append, List.length_cons] at n32
    omega
  have small : past.2 < 2^32 :=
    Nat.lt_of_le_of_lt (Fold.count_le_length t.rule s pre) pre32
  let prior := walk (execute c.program) (beginScan old (extend (e s))) pre
  have ⟨st,ct⟩ := walk_eq (RegisterWidth.accepted ok.2.2.2) pre (e s) 0#32
    (beginScan old (extend (e s))) (by simp [beginScan, write]) rfl
  rw [Fold.run_encode _ _ _ agree] at st ct
  rw [BitVec.zero_add] at ct
  have cut : m = execute c.before (RegisterWidth.entry (BitVec.ofNat 32 past.2)
      (e past.1) x (prior.lanes .temp)) := by
    unfold m atGate
    dsimp only
    rw [st,ct]
    rfl
  have ⟨tally,lane⟩ := gate32 ok (BitVec.ofNat 32 past.2) (e past.1) x (prior.lanes .temp)
  have index : slot = past.2 := by
    unfold slot
    rw [cut, tally, dword_put32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have event : bit = Fold.weight (t.rule past.1 x).2 := by
    unfold bit
    rw [cut, lane, agree]
  refine ⟨index,event,?_⟩
  intro fit nonzero
  have emits : (t.rule past.1 x).2 = true := by
    rw [event] at nonzero
    cases h : (t.rule past.1 x).2 <;> simp [h,Fold.weight] at nonzero ⊢
  have room : past.2 < cap := by
    simpa [past] using Scatter.emitting_prefix_slot t.rule s 0 0 cap pre x tail emits
      (by simpa using fit)
  have ⟨inside,size⟩ := Scatter.slot_byte_extent past.2 cap room cap32
  rw [index]
  exact ⟨room,inside,size,pre32⟩

/-- On a direct or retry pass, the original ADD still advances the
    cursor. The store also requires an available slot. -/
def dispatch (op : Fold.Step UInt8) (s : UInt8) (xs : Bytes) (buf : List Nat) :
    Nat × List Nat :=
  let out := Fold.run op s xs
  let word := out.1.toNat * 2^32 + out.2
  let write := Scatter.guardedWritePass op s 0 0 buf.length buf xs
  if xs.length ≤ buf.length then (word,write)
  else if out.2 = 0 then (word,buf)
  else if buf.length < out.2 then (2^63 + out.2,buf)
  else (word,write)

/-- A direct pass fits by the one-event-per-byte bound. A retry begins
    from the original state. A count-only pass with no events need not retry. -/
theorem dispatch_exact (op : Fold.Step UInt8) (s : UInt8) (xs : Bytes) (buf : List Nat) :
    dispatch op s xs buf =
      if (Fold.run op s xs).2 ≤ buf.length then
        ((Fold.run op s xs).1.toNat * 2^32 + (Fold.run op s xs).2,
         Scatter.positions op s 0 xs ++ buf.drop (Fold.run op s xs).2)
      else (2^63 + (Fold.run op s xs).2, buf) := by
  by_cases fit : (Fold.run op s xs).2 ≤ buf.length
  · have write := (Scatter.guardedWritePass_eq_preflight op s 0 buf.length buf xs fit).trans
      (Scatter.writePass_exact op s 0 buf xs fit)
    simp only [dispatch, if_pos fit, if_neg (Nat.not_lt.mpr fit), write]
    split
    · rfl
    · split
      next zero =>
        have empty := List.eq_nil_of_length_eq_zero
          ((Scatter.positions_length op s 0 xs).trans zero)
        simp only [zero, empty, List.nil_append, List.drop_zero]
      next => rfl
  · have bound := Fold.count_le_length op s xs
    have long : ¬ xs.length ≤ buf.length := by omega
    have someEvent : (Fold.run op s xs).2 ≠ 0 := by omega
    simp only [dispatch, if_neg long, if_neg someEvent,
      if_pos (Nat.lt_of_not_ge fit), if_neg fit]

/-- Natural-number observation of the returned word and all output slots.
    Capacity is the length of the supplied list, measured in u32 entries.
    A slot extent is relative to the buffer, with no address-base claim. -/
def Outcome (t : Spec) (e : State t → UInt8) (op : Fold.Step UInt8) : Prop :=
  ∀ (s : State t) (xs : Bytes) (buf : List Nat),
    xs.length < 2^32 → buf.length < 2^32 →
    let out := Fold.run t.rule s xs
    let hits := Scatter.positions t.rule s 0 xs
    let result := dispatch op (e s) xs buf
    hits.length = out.2 ∧
    hits.Pairwise (· < ·) ∧
    (∀ i ∈ hits, i < 2^32) ∧
    if hits.length ≤ buf.length then
      result.1 = (e out.1).toNat * 2^32 + hits.length ∧ result.1 < 2^40 ∧
      result.2 = hits ++ buf.drop hits.length ∧
      ∀ k, k < hits.length → 4*k + 4 ≤ 4*buf.length ∧ 4*buf.length < 2^34
    else
      result.1 = 2^63 + hits.length ∧ result.1 < 2^64 ∧ result.2 = buf

theorem refine_output (t : Spec) (e : State t → UInt8) (op : Fold.Step UInt8)
    (agree : Fold.Agrees t.rule op e) : Outcome t e op := by
  intro s xs buf n32 cap32 out hits result
  have ct : hits.length = out.2 := Scatter.positions_length t.rule s 0 xs
  have small : hits.length < 2^32 :=
    Nat.lt_of_le_of_lt (Scatter.positions_length_le t.rule s 0 xs) n32
  refine ⟨ct, Scatter.positions_strict t.rule s 0 xs,
    Scatter.positions_mem_u32 t.rule s xs n32, ?_⟩
  have summary : result =
      if hits.length ≤ buf.length then
        ((e out.1).toNat * 2^32 + hits.length, hits ++ buf.drop hits.length)
      else (2^63 + hits.length,buf) := by
    rw [ct]
    unfold result
    rw [dispatch_exact, Fold.run_encode _ _ _ agree, Scatter.positions_encode _ _ _ agree]
  rw [summary]
  split
  next fit =>
    have byte := UInt8.toNat_lt (e out.1)
    exact ⟨rfl, by dsimp; omega, rfl, fun k hk =>
      Scatter.slot_byte_extent k buf.length (Nat.lt_of_lt_of_le hk fit) cap32⟩
  next => exact ⟨rfl, by dsimp; omega, rfl⟩

def Receipt (a : Abi) (source table cert image : Bytes) : Prop :=
  ∃ (c : Cut) (t : Spec) (e : State t → UInt8),
    recover a source = some c ∧ Binds a source c ∧
    image.length ≤ 245 ∧ image = literal a c ∧ placed a c image = true ∧
    readTable table = some t ∧ mapFor a t.last cert = some e ∧
    e 0 = 0 ∧ (∀ x y, e x = e y → x = y) ∧
    (∀ s x j, sample c s x j = Fold.weight (Register.step c.program s x).2) ∧
    SlotClaim t e c ∧
    ∀ j, Fold.Agrees t.rule (observed c j) e ∧ Outcome t e (observed c j)

theorem sound (a : Abi) (source table cert image : Bytes)
    (ok : check a source table cert image = true) : Receipt a source table cert image := by
  obtain ⟨frame,policy⟩ := Bool.and_eq_true_iff.mp ok
  unfold layout at frame
  split at frame
  next => contradiction
  next c recovered =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at frame
    obtain ⟨⟨⟨size,bound⟩,targets⟩,code⟩ := frame
    obtain ⟨p,t,e,decoded,tbl,repr,_,zero,inj,_⟩ :=
      Representation.sound a source table cert policy
    have same : p = c.program := Option.some.inj (decoded.symm.trans bound.2.2.2)
    subst p
    unfold Representation.check at policy
    simp only [decoded,tbl,repr] at policy
    have agree := (agreement t e (Register.step c.program) policy).2.2
    refine ⟨c,t,e,recovered,bound,size,code,targets,tbl,repr,zero,inj,
      fun s x j => (at_add bound s x j).1, slot_bound bound t e agree, ?_⟩
    intro j
    have exactStep : observed c j = Register.step c.program :=
      funext fun s => funext fun x => (at_add bound s x j).2
    rw [exactStep]
    exact ⟨agree, refine_output _ _ _ agree⟩

#print axioms literal_length
#print axioms unique
#print axioms at_add
#print axioms gate32
#print axioms slot_bound
#print axioms dispatch_exact
#print axioms refine_output
#print axioms sound
end Splendida.ScatterImage
