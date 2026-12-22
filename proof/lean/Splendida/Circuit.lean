import Std

/-! Abstract one-byte synchronous circuits. Wires distinguish the two
    members of a result pair. Only an input may select the external byte.
    This model takes well-formed references and table meanings as premises. -/
namespace Splendida.Circuit

abbrev Value := Fin 8
abbrev Pair := Value × Bool
abbrev State (r : Nat) := Fin r → Value
abbrev Table := Value → UInt8 → Pair

inductive Wire (r n : Nat) where
  | literal (v : Value)
  | reg (i : Fin r)
  | next (i : Fin n)
  | pulse (i : Fin n)
  deriving DecidableEq

inductive Input (r n : Nat) where
  | event
  | narrow (w : Wire r n)
  deriving DecidableEq

structure Node (G : Type) (r n : Nat) where
  gate : G
  seed : Wire r n
  input : Input r n
  deriving DecidableEq

/-- The first r projections become the next state. The remaining outputs
    are an ordered list, including any repeated observations. -/
structure Graph (G : Type) (r n : Nat) where
  node : Fin n → Node G r n
  next : Fin r → Wire r n
  outputs : List (Wire r n)

variable {G : Type} {r n m : Nat}

def Wire.prior (k : Nat) : Wire r n → Bool
  | .next i | .pulse i => decide (i.val < k)
  | _ => true

def Input.prior (k : Nat) : Input r n → Bool
  | .event => true
  | .narrow w => w.prior k

def Ordered (g : Graph G r n) : Prop :=
  ∀ i, (g.node i).seed.prior i.val = true ∧ (g.node i).input.prior i.val = true

def Wire.route (ρ : Fin n → Fin m) : Wire r n → Wire r m
  | .literal v => .literal v
  | .reg i => .reg i
  | .next i => .next (ρ i)
  | .pulse i => .pulse (ρ i)

def Input.route (ρ : Fin n → Fin m) : Input r n → Input r m
  | .event => .event
  | .narrow w => .narrow (w.route ρ)

def Node.route (ρ : Fin n → Fin m) (a : Node G r n) : Node G r m :=
  ⟨a.gate, a.seed.route ρ, a.input.route ρ⟩

/-- Each source node maps to a candidate node. Independent nodes may
    exchange order, and identical calls may share a candidate node. -/
structure Substitution (src : Graph G r n) (dst : Graph G r m) (ρ : Fin n → Fin m) : Prop where
  source : Ordered src
  candidate : Ordered dst
  calls : ∀ i, dst.node (ρ i) = (src.node i).route ρ
  registers : ∀ i, dst.next i = (src.next i).route ρ
  observations : dst.outputs = src.outputs.map (Wire.route ρ)

def read (s : State r) (p : Fin n → Pair) : Wire r n → Value
  | .literal v => v
  | .reg i => s i
  | .next i => (p i).1
  | .pulse i => if (p i).2 then 1 else 0

def byte (s : State r) (x : UInt8) (p : Fin n → Pair) : Input r n → UInt8
  | .event => x
  | .narrow w => UInt8.ofNat (read s p w).val

def call (f : G → Table) (s : State r) (x : UInt8) (p : Fin n → Pair) (a : Node G r n) : Pair :=
  f a.gate (read s p a.seed) (byte s x p a.input)

/-- Fill the first k positions in order. Unwritten cells have a default
    value. An ordered call cannot inspect one of those cells. -/
def fill (f : G → Table) (g : Graph G r n) (s : State r) (x : UInt8) : Nat → Fin n → Pair
  | 0, _ => (0,false)
  | k+1, i =>
    if i.val = k then call f s x (fill f g s x k) (g.node i)
    else fill f g s x k i

def pairs (f : G → Table) (g : Graph G r n) (s : State r) (x : UInt8) :=
  fill f g s x n

private theorem written (f : G → Table) (g : Graph G r n) (s : State r) (x : UInt8)
    (i : Fin n) (k : Nat) (bound : i.val < k) :
    fill f g s x k i = call f s x (fill f g s x i.val) (g.node i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [fill]
    split
    next eq => rw [eq]
    next => exact ih (by omega)

private theorem read_route {p : Fin n → Pair} {q : Fin m → Pair} {ρ : Fin n → Fin m}
    {k : Nat} (agree : ∀ i : Fin n, i.val < k → p i = q (ρ i))
    (s : State r) (w : Wire r n) (ready : w.prior k = true) :
    read s p w = read s q (w.route ρ) := by
  cases w with
  | literal | reg => rfl
  | next i | pulse i =>
    simp only [Wire.prior, decide_eq_true_eq] at ready
    simp only [read, Wire.route, agree i ready]

private theorem call_route {p : Fin n → Pair} {q : Fin m → Pair} {ρ : Fin n → Fin m}
    {k : Nat} (agree : ∀ i : Fin n, i.val < k → p i = q (ρ i))
    (f : G → Table) (s : State r) (x : UInt8) (a : Node G r n)
    (ready : a.seed.prior k = true ∧ a.input.prior k = true) :
    call f s x p a = call f s x q (a.route ρ) := by
  have input : byte s x p a.input = byte s x q (a.input.route ρ) := by
    cases h : a.input with
    | event => rfl
    | narrow w =>
      have h' := ready.2
      rw [h] at h'
      simp only [byte, Input.route, read_route agree s w h']
  simp only [call, Node.route, read_route agree s a.seed ready.1, input]

/-- Re-evaluating one node against the completed array gives the original
    pair because later assignments never change its input wires. -/
theorem equation (f : G → Table) (g : Graph G r n) (ok : Ordered g)
    (s : State r) (x : UInt8) (i : Fin n) :
    pairs f g s x i = call f s x (pairs f g s x) (g.node i) := by
  have prior : ∀ j : Fin n, j.val < i.val → fill f g s x i.val j = pairs f g s x (id j) := by
    intro j lt
    exact (written f g s x j i.val lt).trans (written f g s x j n j.isLt).symm
  have same : (g.node i).route id = g.node i := by
    rcases g.node i with ⟨gate,seed,input⟩
    cases seed <;> cases input with
    | event => rfl
    | narrow w => cases w <;> rfl
  have eq := call_route prior f s x (g.node i) (ok i)
  rw [same] at eq
  exact (written f g s x i n i.isLt).trans eq

variable {src : Graph G r n} {dst : Graph G r m} {ρ : Fin n → Fin m} {f g : G → Table}

/-- Induct over the source prefix. The target side uses its own completed
    array, so the witness needs neither injectivity nor monotonicity. -/
theorem pairs_eq (map : Substitution src dst ρ) (rows : ∀ a q b, f a q b = g a q b)
    (s : State r) (x : UInt8) (i : Fin n) :
    pairs f src s x i = pairs g dst s x (ρ i) := by
  have same : f = g := funext fun a => funext fun q => funext fun b => rows a q b
  subst g
  have all (k : Nat) : ∀ j : Fin n, j.val < k →
      pairs f src s x j = pairs f dst s x (ρ j) := by
    induction k with
    | zero => intro j lt; omega
    | succ k ih =>
      intro j lt
      have older : ∀ z : Fin n, z.val < j.val →
          pairs f src s x z = pairs f dst s x (ρ z) :=
        fun z hz => ih z (by omega)
      rw [equation f src map.source s x j, equation f dst map.candidate s x (ρ j), map.calls]
      exact call_route older f s x (src.node j) (map.source j)
  exact all n i i.isLt

def step (f : G → Table) (net : Graph G r n) (s : State r) (x : UInt8) :
    State r × List Value :=
  let fetch := read s (pairs f net s x)
  (fun i => fetch (net.next i), net.outputs.map fetch)

theorem step_eq (map : Substitution src dst ρ) (rows : ∀ a q b, f a q b = g a q b) :
    step f src = step g dst := by
  funext s x
  have wire (w : Wire r n) : read s (pairs f src s x) w =
      read s (pairs g dst s x) (w.route ρ) := by
    apply read_route (k := n) (fun i _ => pairs_eq map rows s x i)
    cases w with
    | literal | reg => rfl
    | next i | pulse i => exact decide_eq_true i.isLt
  simp only [step, map.registers, map.observations, List.map_map]
  exact Prod.ext (funext fun i => wire (src.next i))
    (congrArg (fun h => src.outputs.map h) (funext wire))

/-- Reassemble the register prefix and the remaining observations in order. -/
def project (out : State r × List Value) : List Value :=
  List.ofFn out.1 ++ out.2

/-- Return the final register file and the full projection at every event. -/
def run (one : State r → UInt8 → State r × List Value) :
    State r → List UInt8 → State r × List (List Value)
  | s, [] => (s,[])
  | s, x :: xs =>
    let out := one s x
    let rest := run one out.1 xs
    (rest.1, project out :: rest.2)

theorem run_eq (map : Substitution src dst ρ) (rows : ∀ a q b, f a q b = g a q b) :
    run (step f src) = run (step g dst) :=
  congrArg run (step_eq map rows)

/-- One entry belongs to one fixed deterministic gate. -/
structure CacheEntry where
  seed : Value
  input : UInt8
  value : Pair
  deriving DecidableEq

def Valid (op : Table) : Option CacheEntry → Prop
  | none => True
  | some e => e.value = op e.seed e.input

private def refill (op : Table) (q : Value) (b : UInt8) :
    Pair × Option CacheEntry :=
  let fresh := op q b
  (fresh,some ⟨q,b,fresh⟩)

def cached (op : Table) (old : Option CacheEntry) (q : Value) (b : UInt8) :
    Pair × Option CacheEntry :=
  match old with
  | some e =>
    if e.seed = q ∧ e.input = b then (e.value,old)
    else refill op q b
  | none => refill op q b

/-- A hit or miss returns the full pair and preserves local validity.
    This lemma makes no assertion about cache storage or invalidation. -/
theorem cache_exact {op : Table} {old : Option CacheEntry} (ok : Valid op old)
    (q : Value) (b : UInt8) :
    (cached op old q b).1 = op q b ∧ Valid op (cached op old q b).2 := by
  cases old with
  | none => exact ⟨rfl,rfl⟩
  | some e =>
    unfold cached
    dsimp only
    split
    next hit =>
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨ok,ok⟩
    next => exact ⟨rfl,rfl⟩

#print axioms equation
#print axioms pairs_eq
#print axioms step_eq
#print axioms run_eq
#print axioms cache_exact
end Splendida.Circuit
