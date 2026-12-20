import KnuthConjecture.Small.L4R4LeafPaths
import KnuthConjecture.Small.L4R9ListCore

set_option autoImplicit false
namespace L4R4NonlinearConsumer
open L4Canonical
open L4R4PrimaryTree

open L4R3TerminalOutputComplete
open CircuitTwoBadBridge
open R1Star

theorem branch_leaf_or_private
    {c : Circuit} {w : Wire} {leaves : List Nat}
    (B : PrimaryParityBranch c w leaves) :
    leaves.length = 1 ∨
      ∃ k : Nat, w = Wire.gate k ∧ k < c.length ∧
        (∃ a : Bool, (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a) ∧
        gateOutDeg c k = 1 := by
  cases B with
  | leaf i hi => exact Or.inl rfl
  | node k hk a hfn hprivate hL hR =>
      exact Or.inr ⟨k, rfl, hk, ⟨a, hfn⟩, hprivate⟩

/-- A three-leaf primary tree has a private XOR immediately below its root. -/
theorem three_leaf_private_child
    (c : Circuit) (hwf : WFFrom 0 c)
    {root : Nat} {leaves : List Nat}
    (T : PrimaryParityTree c root leaves)
    (hlen : leaves.length = 3) :
    ∃ k : Nat, k < root ∧ k < c.length ∧
      (∃ a : Bool, (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a) ∧
      gateOutDeg c k = 1 := by
  cases T with
  | root hroot bias hfn hbranch hL hR =>
      have href := WFFrom_getD 0 c hwf root hroot
      rcases branch_leaf_or_private hL with hleafL | ⟨k, hwire, hk, hxor, hprivate⟩
      · rcases branch_leaf_or_private hR with hleafR | ⟨k, hwire, hk, hxor, hprivate⟩
        · simp only [List.length_append] at hlen
          omega
        · refine ⟨k, ?_, hk, hxor, hprivate⟩
          have hrefR : wireRefOk root (c.getD root GATE_DEFAULT).rhs := by
            simpa using href.2
          rw [hwire] at hrefR
          exact hrefR
      · refine ⟨k, ?_, hk, hxor, hprivate⟩
        have hrefL : wireRefOk root (c.getD root GATE_DEFAULT).lhs := by
          simpa using href.1
        rw [hwire] at hrefL
        exact hrefL

end L4R4NonlinearConsumer
