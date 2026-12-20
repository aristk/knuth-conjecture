/-- The two non-degenerate `B_2` (binary Boolean function) gate kinds:
    `xorLike a := x ⊕ y ⊕ a` and `andLike a b c := ((x⊕a)∧(y⊕b))⊕c`. -/
inductive GateFn where
  | xorLike (a : Bool)
  | andLike (a b c : Bool)
deriving DecidableEq, Repr

def evalGate : GateFn → Bool → Bool → Bool
  | .xorLike a, x, y => xor (xor x y) a
  | .andLike a b c, x, y => xor (and (xor x a) (xor y b)) c

/-- Measure weight used in `mu(D) = 3*X(D) + 2*A(D)`: 3 for `xorLike`
    (type-⊕), 2 for `andLike` (type-∧). -/
def weight : GateFn → Nat
  | .xorLike _ => 3
  | .andLike _ _ _ => 2

/-- A wire reference: a circuit input, another gate's output, or (after
    `substCircuit`) a literal folded-in constant. -/
inductive Wire where
  | inp   (i : Nat)
  | gate  (i : Nat)
  | const (b : Bool)
deriving DecidableEq

structure GateDef where
  fn  : GateFn
  lhs : Wire
  rhs : Wire
deriving DecidableEq

abbrev Circuit := List GateDef

def getWire (x : Nat → Bool) (prior : List Bool) : Wire → Bool
  | .inp i   => x i
  | .gate i  => prior.getD i false
  | .const b => b

def runCircuitAux (x : Nat → Bool) : List Bool → Circuit → List Bool
  | _, [] => []
  | prior, gd :: rest =>
      let v := evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs)
      v :: runCircuitAux x (prior ++ [v]) rest

def circuitOutput (c : Circuit) (x : Nat → Bool) : Bool :=
  (runCircuitAux x [] c).getLastD false

/-- The paper's measure `mu(D) = 3*X(D) + 2*A(D)` (`X`/`A` = number of
    xorLike/andLike gates), as a sum of per-gate `weight`. -/
def mu (c : Circuit) : Nat := (c.map (fun gd => weight gd.fn)).sum

/-- `wireRefOk off w`: wire `w`, appearing in a gate at (global) position
    `off`, only ever reads an ALREADY-computed value — i.e. if it is a
    `gate j` reference, `j` must be `< off`. Inputs and constants are
    always fine. -/
def wireRefOk (off : Nat) : Wire → Prop
  | .gate j => j < off
  | _       => True

/-- **Well-formedness ("DAG"/topological order) invariant.** `WFFrom off
    c`: every gate in `c`, laid out starting at global position `off`,
    reads only positions strictly before its OWN global position. `WF c
    := WFFrom 0 c` is well-formedness of a whole circuit from scratch. -/
def WFFrom (off : Nat) : Circuit → Prop
  | []          => True
  | gd :: rest  => wireRefOk off gd.lhs ∧ wireRefOk off gd.rhs ∧ WFFrom (off + 1) rest

def WF (c : Circuit) : Prop := WFFrom 0 c
