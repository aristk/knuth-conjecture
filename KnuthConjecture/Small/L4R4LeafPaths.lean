import KnuthConjecture.Small.L4R4ThreeLeafRoot

set_option autoImplicit false
namespace L4R4LeafPaths
open R1Star
open CircuitTwoBadBridge
open L4Canonical
open L4R4PrimaryTree
open L4R1GoodCollision

theorem PrimaryParityBranch.leaf_lt_of_mem
    {c : Circuit} {w : Wire} {leaves : List Nat}
    (h : PrimaryParityBranch c w leaves)
    {i : Nat} (hi : i ∈ leaves) :
    i < 4 := by
  induction h with
  | leaf j hj =>
      simp only [List.mem_singleton] at hi
      subst i
      exact hj
  | node k hk a hfn hprivate hL hR ihL ihR =>
      rcases List.mem_append.mp hi with hleft | hright
      · exact ihL hleft
      · exact ihR hright

theorem PrimaryParityBranch.privatePath_of_mem
    {c : Circuit} {w : Wire} {leaves : List Nat}
    (h : PrimaryParityBranch c w leaves)
    {i : Nat} (hi : i ∈ leaves) :
    PrivateXorPath c i w := by
  induction h with
  | leaf j hj =>
      simp only [List.mem_singleton] at hi
      subst i
      exact PrivateXorPath.input
  | node k hk a hfn hprivate hL hR ihL ihR =>
      rcases List.mem_append.mp hi with hleft | hright
      · exact PrivateXorPath.gate_l k a hfn hprivate (ihL hleft)
      · exact PrivateXorPath.gate_r k a hfn hprivate (ihR hright)

theorem PrimaryParityTree.leaf_lt_of_mem
    {c : Circuit} {root : Nat} {leaves : List Nat}
    (h : PrimaryParityTree c root leaves)
    {i : Nat} (hi : i ∈ leaves) :
    i < 4 := by
  cases h with
  | root hk a hfn hbranch hL hR =>
      rcases List.mem_append.mp hi with hleft | hright
      · exact PrimaryParityBranch.leaf_lt_of_mem hL hleft
      · exact PrimaryParityBranch.leaf_lt_of_mem hR hright

theorem PrimaryParityTree.privateInto_root_of_mem
    {c : Circuit} {root : Nat} {leaves : List Nat}
    (h : PrimaryParityTree c root leaves)
    {i : Nat} (hi : i ∈ leaves)
    (hdeg : inpOutDeg c i = 1) :
    Nonempty (PrivateXorInto c i root) := by
  cases h with
  | root hk a hfn hbranch hL hR =>
      rcases List.mem_append.mp hi with hleft | hright
      · exact ⟨
          { carrier := (c.getD root GATE_DEFAULT).lhs
            carrier_path :=
              PrimaryParityBranch.privatePath_of_mem hL hleft
            carrier_operand := Or.inl rfl
            input_deg1 := hdeg }⟩
      · exact ⟨
          { carrier := (c.getD root GATE_DEFAULT).rhs
            carrier_path :=
              PrimaryParityBranch.privatePath_of_mem hR hright
            carrier_operand := Or.inr rfl
            input_deg1 := hdeg }⟩

theorem two_degree_one_primary_leaves_impossible
    (c : Circuit) (hcan : Canonical40 c)
    (T : SelectedPrimaryParityTree c)
    {i j : Nat}
    (hi : i ∈ T.leaves) (hj : j ∈ T.leaves)
    (hij : i ≠ j)
    (hdi : inpOutDeg c i = 1)
    (hdj : inpOutDeg c j = 1) :
    False := by
  have hroot : T.root < c.length :=
    L4R4ThreeLeafRoot.PrimaryParityTree.root_lt T.tree
  obtain ⟨a, hfn, hbranch⟩ :=
    L4R4ThreeLeafRoot.PrimaryParityTree.root_shape T.tree
  obtain ⟨Pi⟩ :=
    PrimaryParityTree.privateInto_root_of_mem T.tree hi hdi
  obtain ⟨Pj⟩ :=
    PrimaryParityTree.privateInto_root_of_mem T.tree hj hdj
  have hG : ∀ {k : Nat}, PrivateXorInto c k T.root →
      ∃ b : Bool,
        ∃ _P : PrivateXorInto c k T.root,
          T.root < c.length ∧
          (c.getD T.root GATE_DEFAULT).fn = GateFn.xorLike b ∧
          2 ≤ gateOutDeg c T.root :=
    fun P => ⟨a, P, hroot, hfn, hbranch⟩
  have hGi := hG Pi
  have hGj := hG Pj
  exact
    (good_branch_positions_distinct
      0 (by omega) c hcan.1.2.1
      (by simpa [WF] using hcan.1.1)
      (PrimaryParityTree.leaf_lt_of_mem T.tree hi)
      (PrimaryParityTree.leaf_lt_of_mem T.tree hj)
      hij hGi hGj) rfl

end L4R4LeafPaths
