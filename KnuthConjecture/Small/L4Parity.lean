import KnuthConjecture.Small.L3Bridge
import KnuthConjecture.Small.L4ParityQuantities

set_option autoImplicit false
namespace L4Parity

def isAndGateB (gd : GateDef) : Bool :=
  match gd.fn with
  | .xorLike _ => false
  | .andLike _ _ _ => true

def wireIsInputB (w : Wire) (i : Nat) : Bool :=
  match w with
  | .inp j => decide (j = i)
  | .gate _ => false
  | .const _ => false

def gateReadsInputB (gd : GateDef) (i : Nat) : Bool :=
  wireIsInputB gd.lhs i || wireIsInputB gd.rhs i

def inputHasNonlinearConsumerB
    (c : Circuit) (i : Nat) : Bool :=
  (List.range c.length).any fun k =>
    let gd := c.getD k GATE_DEFAULT
    isAndGateB gd && gateReadsInputB gd i

/-- Number of the first four primary inputs with a DIRECT `andLike`
    consumer (`p_dir` in the informal write-up: `wireIsInputB` matches only
    `Wire.inp j = j`, checked against a gate's OWN `lhs`/`rhs`, with no
    transitive closure through XOR). This is the `p` R3/R9 actually need.

    A DIFFERENT, larger quantity -- "does `x_i` reach some `andLike` gate
    at all, possibly through a chain of XOR gates" (`p_reach`) -- is
    ALWAYS 4 for `MOD 3 0 4`: if `x_i` never reached an `andLike` gate,
    every signal depending on `x_i` would be an XOR of `x_i` and
    XOR-constants, so the discrete derivative `D_i` of the circuit's
    output would be constant; but `D_i (MOD 3 0 4)` takes both values
    (e.g. at the all-false input `D_i = true`, at inputs with exactly one
    other true bit `D_i = false`), a direct contradiction. So `p_reach = 4`
    unconditionally and is USELESS as an R3 target -- do not conflate it
    with `p` below when stating or using R3. -/
def p (c : Circuit) : Nat :=
  ((List.range 4).filter
    (fun i => inputHasNonlinearConsumerB c i)).length

def isInputANDGateB (gd : GateDef) : Bool :=
  match gd.fn, gd.lhs, gd.rhs with
  | .andLike _ _ _, .inp _, .inp _ => true
  | _, _, _ => false

def noInputANDB (c : Circuit) : Bool :=
  (List.range c.length).all fun k =>
    !(isInputANDGateB (c.getD k GATE_DEFAULT))

def NoInputAND (c : Circuit) : Prop :=
  noInputANDB c = true

/--
A gate is an internal private XOR node exactly when it is a real circuit
position, is xorLike, and has one consumer gate position.
-/
def PrivateXorNode (c : Circuit) (k : Nat) : Prop :=
  k < c.length ∧
  gateOutDeg c k = 1 ∧
  ∃ a : Bool,
    (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a

/--
A leaf stops backward expansion. Primary inputs and constants always stop.
A gate wire stops exactly when it is a real gate position that is not a
private xorLike node.
-/
def ParityLeaf (c : Circuit) : Wire → Prop
  | .inp _ => True
  | .const _ => True
  | .gate k =>
      k < c.length ∧ ¬ PrivateXorNode c k

mutual

/-- A parity tree rooted at a nonprivate branching XOR gate. The `Nat`
    index is the syntactic leaf count. -/
inductive ParityTree (c : Circuit) : Wire → Nat → Prop
  | root
      (k : Nat)
      (hk : k < c.length)
      (a : Bool)
      (hfn :
        (c.getD k GATE_DEFAULT).fn =
          GateFn.xorLike a)
      (hbranch : 2 ≤ gateOutDeg c k)
      {mL mR : Nat}
      (hL :
        ParityBranch c
          (c.getD k GATE_DEFAULT).lhs mL)
      (hR :
        ParityBranch c
          (c.getD k GATE_DEFAULT).rhs mR) :
      ParityTree c (Wire.gate k) (mL + mR)

/-- A private (non-root) branch: a leaf, or a private XOR node recursing
    into two further private branches. -/
inductive ParityBranch (c : Circuit) : Wire → Nat → Prop
  | leaf
      (w : Wire)
      (hleaf : ParityLeaf c w) :
      ParityBranch c w 1
  | node
      (k : Nat)
      (hk : k < c.length)
      (a : Bool)
      (hfn :
        (c.getD k GATE_DEFAULT).fn =
          GateFn.xorLike a)
      (hprivate : gateOutDeg c k = 1)
      {mL mR : Nat}
      (hL :
        ParityBranch c
          (c.getD k GATE_DEFAULT).lhs mL)
      (hR :
        ParityBranch c
          (c.getD k GATE_DEFAULT).rhs mR) :
      ParityBranch c (Wire.gate k) (mL + mR)

end

def isPrimaryOrXorWireB
    (c : Circuit) : Wire → Bool
  | .inp _ => true
  | .const _ => false
  | .gate k =>
      decide (k < c.length) &&
      isXorGateB (c.getD k GATE_DEFAULT)

def singletonIfPort
    (c : Circuit) (w : Wire) : List Wire :=
  match isPrimaryOrXorWireB c w with
  | true => [w]
  | false => []

/--
Primary-input or XOR-output wires that occur directly as an operand of an
`andLike` gate. Duplicates are removed in `p_A`.
-/
def nonlinearPortWires (c : Circuit) : List Wire :=
  (List.range c.length).flatMap fun k =>
    let gd := c.getD k GATE_DEFAULT
    match gd.fn with
    | .xorLike _ => []
    | .andLike _ _ _ =>
        singletonIfPort c gd.lhs ++
        singletonIfPort c gd.rhs

/--
Number of distinct primary/XOR signals that directly feed nonlinear gates.
`Wire` already has `DecidableEq` in the base model, as needed for
`eraseDups`.
-/
def p_A (c : Circuit) : Nat :=
  (nonlinearPortWires c).eraseDups.length

/--
R3's direct-consumer predicate: each primary input has AT MOST ONE direct
`andLike` consumer. It is proved for `Canonical40` by the later
`L4R3Complete` capstone; this file only defines the counting interface.
The restriction argument using `L(3,0) = 3` or `L(3,2) = 4` alone is
insufficient, because the two-deletion case is tight.
-/
def directAndConsumerCount (c : Circuit) (i : Nat) : Nat :=
  ((List.range c.length).filter
    (fun k =>
      isAndGateB (c.getD k GATE_DEFAULT) &&
        gateReadsInputB (c.getD k GATE_DEFAULT) i)).length

def R3PrimaryAndUnique40 (c : Circuit) : Prop :=
  ∀ i, i < 4 → directAndConsumerCount c i ≤ 1

/--
R3/no-input-AND structural fact: `p ≤ 2` (with `p` the DIRECT-consumer
count above -- NOT the "reaches some `andLike` through any chain of XOR"
notion, which is always 4 for `MOD 3 0 4` and hence useless as a target;
see `p`'s own docstring). Not derivable from `R3PrimaryAndUnique40` alone
by pure graph topology: three different primary inputs could each feed a
different `andLike` gate directly, one apiece, with no input AND, all
satisfying `R3PrimaryAndUnique40` yet giving `p = 3`. This is a genuinely
separate obligation, not a corollary.
-/
def NoInputAND_p_le_two (c : Circuit) : Prop :=
  NoInputAND c → p c ≤ 2

/--
R9 part 1 specialized to `n = 4`: at least four distinct primary/XOR ports
feed nonlinear gates in the canonical minimal counterexample.
-/
def R9PortLower4 (c : Circuit) : Prop :=
  4 ≤ p_A c

/-- R9 part 2, for every selected private parity tree. -/
def R9ParityUpper (c : Circuit) : Prop :=
  ∀ {root m_val : Nat},
    ParityTree c (Wire.gate root) m_val →
    p_A c ≤ p c + Xcount c - m_val + 2

theorem q_ge_one_of_d1_le_BX
    (c : Circuit)
    (h : d1 c ≤ BX c) :
    1 ≤ q c := by
  unfold q
  omega

theorem xor_lower_bound_of_R9
    (c : Circuit)
    {m_val : Nat}
    (hlower : 4 ≤ p_A c)
    (hupper :
      p_A c ≤ p c + Xcount c - m_val + 2) :
    4 + m_val - 2 - p c ≤ Xcount c := by omega

end L4Parity
