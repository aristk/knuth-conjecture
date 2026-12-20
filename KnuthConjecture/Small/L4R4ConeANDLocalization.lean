import KnuthConjecture.Small.L4R4PrimaryTreeExistencePartial

set_option autoImplicit false
namespace L4R4ConeANDLocalization
open L4Canonical
open L4Parity
open L4R4PrimaryTree
open L4ActualGraphCounts
open L4FormulaUnrollBridge

/-- The output of gate `k` occurs in the backward cone of the given wire.
    This is a syntactic relation: it makes no semantic assumptions about
    the value computed by the gate. -/
inductive GateInBackwardCone (c : Circuit) (k : Nat) : Wire → Prop
  | here : GateInBackwardCone c k (.gate k)
  | gate_l (p : Nat) :
      GateInBackwardCone c k (c.getD p GATE_DEFAULT).lhs →
      GateInBackwardCone c k (.gate p)
  | gate_r (p : Nat) :
      GateInBackwardCone c k (c.getD p GATE_DEFAULT).rhs →
      GateInBackwardCone c k (.gate p)

end L4R4ConeANDLocalization
