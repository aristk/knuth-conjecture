import KnuthConjecture.Small.L4R4MixedBlocker

set_option autoImplicit false
namespace L4R4ThreeLeafRoot
open L4R4PrimaryTree

theorem PrimaryParityTree.root_lt
    {c : Circuit} {root : Nat} {leaves : List Nat}
    (h : PrimaryParityTree c root leaves) :
    root < c.length := by
  cases h with
  | root hroot a hfn hbranch hL hR =>
      exact hroot

theorem PrimaryParityTree.root_shape
    {c : Circuit} {root : Nat} {leaves : List Nat}
    (h : PrimaryParityTree c root leaves) :
    ∃ a : Bool,
      (c.getD root GATE_DEFAULT).fn = GateFn.xorLike a ∧
      2 ≤ gateOutDeg c root := by
  cases h with
  | root hroot a hfn hbranch hL hR =>
      exact ⟨a, hfn, hbranch⟩

end L4R4ThreeLeafRoot
