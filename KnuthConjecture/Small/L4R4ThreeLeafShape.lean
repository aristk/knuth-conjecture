import KnuthConjecture.Small.L4R4MinimalConeAND

set_option autoImplicit false
namespace L4R4ThreeLeafShape
open L4R4PrimaryTree
open L4R4MinimalConeAND

/-- A `PrimaryParityBranch` with exactly 2 leaves is one private `xorLike`
    gate whose own two children are both primary-input leaves. -/
theorem two_leaf_branch_shape
    {c : Circuit} {w : Wire} {leaves : List Nat}
    (h : PrimaryParityBranch c w leaves)
    (htwo : leaves.length = 2) :
    ∃ (k : Nat) (bias : Bool) (i j : Nat),
      w = Wire.gate k ∧
      k < c.length ∧
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike bias ∧
      gateOutDeg c k = 1 ∧
      (c.getD k GATE_DEFAULT).lhs = Wire.inp i ∧
      (c.getD k GATE_DEFAULT).rhs = Wire.inp j ∧
      leaves = [i, j] := by
  cases h with
  | leaf i hi =>
      simp at htwo
  | node k hk bias hfn hprivate hL hR =>
      rename_i left right
      simp only [List.length_append] at htwo
      have hposL : 0 < left.length := primary_branch_length_pos hL
      have hposR : 0 < right.length := primary_branch_length_pos hR
      have hL1 : left.length = 1 := by omega
      have hR1 : right.length = 1 := by omega
      obtain ⟨i, hLi⟩ := primary_branch_one_leaf_is_input hL hL1
      obtain ⟨j, hRj⟩ := primary_branch_one_leaf_is_input hR hR1
      rw [hLi] at hL
      rw [hRj] at hR
      have hleft : left = [i] := by
        cases hL with
        | leaf _ _ => rfl
      have hright : right = [j] := by
        cases hR with
        | leaf _ _ => rfl
      refine ⟨k, bias, i, j, rfl, hk, hfn, hprivate, hLi, hRj, ?_⟩
      rw [hleft, hright]
      rfl

end L4R4ThreeLeafShape
