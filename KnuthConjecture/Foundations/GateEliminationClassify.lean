import KnuthConjecture.Foundations.GateEliminationDegreeBound

/-- Placeholder `GateDef` for `List.getD` at an out-of-range or
    otherwise unneeded position -- never actually read at any position
    the definitions below query for a real reason (every genuine use
    site first establishes, or does not need, that the position is
    in-range), matching `ChainExistential.lean`'s own established
    trick for avoiding `List.enum`/`.get ⟨_,_⟩`-style proof obligations
    in a computable definition. -/
def GATE_DEFAULT : GateDef := ⟨GateFn.xorLike false, Wire.inp 0, Wire.inp 0⟩

/-- Python's `is_sum`, restricted to a bare `GateFn` (`SUMK` ↔
    `xorLike`, `MULK` ↔ `andLike`). -/
def isSumFn : GateFn → Bool
  | .xorLike _     => true
  | .andLike _ _ _ => false

/-- Whether a gate reads raw input `i` on either wire. -/
def refsInpB (gd : GateDef) (i : Nat) : Bool :=
  gd.lhs == Wire.inp i || gd.rhs == Wire.inp i

/-- Whether a gate reads gate-position `p`'s output on either wire. -/
def refsGateB (gd : GateDef) (p : Nat) : Bool :=
  gd.lhs == Wire.gate p || gd.rhs == Wire.gate p

/-- Number of gates in `c` directly consuming raw input `i` -- `od(x)`
    in Python, specialized to an input. -/
def inpOutDeg (c : Circuit) (i : Nat) : Nat :=
  ((List.range c.length).filter (fun q => refsInpB (c.getD q GATE_DEFAULT) i)).length

/-- Number of gates in `c` directly consuming gate-position `p`'s
    output -- `od(g[0])` in Python, specialized to a gate. -/
def gateOutDeg (c : Circuit) (p : Nat) : Nat :=
  ((List.range c.length).filter (fun q => refsGateB (c.getD q GATE_DEFAULT) p)).length

/-- Positions of ALL direct consumers of raw input `i` (Python's
    `succs_of(c)[x]`, specialized to one input). -/
def consumersOfInp (c : Circuit) (i : Nat) : List Nat :=
  (List.range c.length).filter (fun q => refsInpB (c.getD q GATE_DEFAULT) i)

theorem getD_eq_get (c : Circuit) (p : Nat) (hp : p < c.length) :
    c.getD p GATE_DEFAULT = c.get ⟨p, hp⟩ := by
  unfold List.getD
  rw [List.getElem?_eq_getElem hp]
  rfl

/-- One subset-combination (selected by `mask`) of a direction list
    `D`'s own entries, XORed together pointwise -- `mask.length ≠
    D.length` just truncates to the shorter, same as `List.zip` would. -/
def spanShift : List (Nat → Bool) → List Bool → (Nat → Bool)
  | [],      _        => fun _ => false
  | _,       []        => fun _ => false
  | d :: ds, m :: ms => fun i => if m then xor (d i) (spanShift ds ms i) else spanShift ds ms i
