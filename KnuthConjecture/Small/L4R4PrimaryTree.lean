import KnuthConjecture.Small.L4Parity

set_option autoImplicit false
namespace L4R4PrimaryTree
open L4Parity

/-- A branch whose terminal wires are among the four primary inputs. -/
inductive PrimaryParityBranch (c : Circuit) : Wire → List Nat → Prop
  | leaf (i : Nat) (hi : i < 4) :
      PrimaryParityBranch c (.inp i) [i]
  | node
      (k : Nat) (hk : k < c.length) (a : Bool)
      (hfn : (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a)
      (hprivate : gateOutDeg c k = 1)
      {left right : List Nat}
      (hL : PrimaryParityBranch c (c.getD k GATE_DEFAULT).lhs left)
      (hR : PrimaryParityBranch c (c.getD k GATE_DEFAULT).rhs right) :
      PrimaryParityBranch c (.gate k) (left ++ right)

/-- A branching XOR root with private XOR nodes below it. -/
inductive PrimaryParityTree (c : Circuit) : Nat → List Nat → Prop
  | root
      (k : Nat) (hk : k < c.length) (a : Bool)
      (hfn : (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a)
      (hbranch : 2 ≤ gateOutDeg c k)
      {left right : List Nat}
      (hL : PrimaryParityBranch c (c.getD k GATE_DEFAULT).lhs left)
      (hR : PrimaryParityBranch c (c.getD k GATE_DEFAULT).rhs right) :
      PrimaryParityTree c k (left ++ right)

structure SelectedPrimaryParityTree (c : Circuit) where
  root : Nat
  leaves : List Nat
  tree : PrimaryParityTree c root leaves

theorem PrimaryParityBranch.toParityBranch
    {c : Circuit} {w : Wire} {leaves : List Nat}
    (h : PrimaryParityBranch c w leaves) :
    ParityBranch c w leaves.length := by
  induction h with
  | leaf i hi =>
      exact ParityBranch.leaf (.inp i) trivial
  | node k hk a hfn hprivate hL hR ihL ihR =>
      simpa only [List.length_append] using
        (ParityBranch.node k hk a hfn hprivate ihL ihR)

theorem PrimaryParityTree.toParityTree
    {c : Circuit} {root : Nat} {leaves : List Nat}
    (h : PrimaryParityTree c root leaves) :
    ParityTree c (.gate root) leaves.length := by
  cases h with
  | root hk a hfn hbranch hL hR =>
      simpa only [List.length_append] using
        (ParityTree.root root hk a hfn hbranch
          hL.toParityBranch hR.toParityBranch)

end L4R4PrimaryTree
