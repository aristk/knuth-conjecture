import KnuthConjecture.Foundations.GateEliminationClassify

set_option autoImplicit false
namespace L4Parity

def isXorGateB (gd : GateDef) : Bool :=
  match gd.fn with
  | .xorLike _ => true
  | .andLike _ _ _ => false

def d1 (c : Circuit) : Nat :=
  ((List.range 4).filter
    (fun i => decide (inpOutDeg c i = 1))).length

def BX (c : Circuit) : Nat :=
  ((List.range c.length).filter
    (fun k =>
      isXorGateB (c.getD k GATE_DEFAULT) &&
        decide (2 ≤ gateOutDeg c k))).length

def q (c : Circuit) : Nat :=
  1 + BX c - d1 c

end L4Parity
