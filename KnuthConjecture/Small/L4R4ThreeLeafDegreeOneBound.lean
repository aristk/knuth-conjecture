import KnuthConjecture.Small.L4R4ThreeLeafEquality

set_option autoImplicit false
namespace L4R4ThreeLeafDegreeOneBound
open L4Canonical
open L4Parity
open L4R4PrimaryTree
open L4R4ThreeLeafEquality
open L4R4LeafPaths
open L4R1Extraction
open R1Star
open L4GraphReducedMinimal

/-- For a canonical length-six MOD circuit, the actual parity slack
    is zero. Together with the certified R1 upper bound, this forces
    the exact equality d1 = BX + 1. -/
theorem canonical40_d1_eq_BX_add_one
    (c : Circuit)
    (hcan : Canonical40 c) :
    d1 c = BX c + 1 := by
  have hzero : q c = 0 :=
    (L4SixGateActualSlack.canonical40_actual_zero_slack c hcan).2.2
  have hmin : LengthMinimalFor (MOD 3 0 4) c :=
    L4SixGateActualSlack.lengthMinimalFor_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hR1 : d1 c ≤ BX c + 1 := by
    have h :=
      L4R1Complete.r1_degree_one_branching_MOD3_4
        0 (by omega) c hmin
    simpa [L4ActualGraphCounts.d1N, L4Parity.d1] using h
  unfold q at hzero
  omega

/-- An input of global degree one that is a leaf of a complete primary
    parity tree has an R1 good branch at that tree's root. -/
theorem degree_one_primary_leaf_has_good_branch
    (c : Circuit)
    (T : SelectedPrimaryParityTree c)
    {i : Nat}
    (hmem : i ∈ T.leaves)
    (hdeg : inpOutDeg c i = 1) :
    HasGoodBranch c i := by
  have hroot : T.root < c.length :=
    L4R4ThreeLeafRoot.PrimaryParityTree.root_lt T.tree
  obtain ⟨bias, hfn, hbranch⟩ :=
    L4R4ThreeLeafRoot.PrimaryParityTree.root_shape T.tree
  obtain ⟨Pi⟩ :=
    L4R4LeafPaths.PrimaryParityTree.privateInto_root_of_mem
      T.tree hmem hdeg
  exact ⟨T.root, bias, Pi, hroot, hfn, hbranch⟩

/-- In the one-branching-XOR equality case, a second distinct degree-one
    input cannot be another good input: the MOD-specific good-branch
    separation theorem would force BX >= 2. R1 therefore makes that
    second input bad. The leaf-collision theorem also excludes it from
    the selected primary tree's leaf set. -/
theorem canonical40_BX_one_other_degree_one_is_bad
    (c : Circuit)
    (hcan : Canonical40 c)
    (T : SelectedPrimaryParityTree c)
    {i j : Nat}
    (hiMem : i ∈ T.leaves)
    (hij : i ≠ j)
    (hj : j < 4)
    (hdi : inpOutDeg c i = 1)
    (hdj : inpOutDeg c j = 1)
    (hBX : BX c = 1) :
    j ∉ T.leaves ∧ Nonempty (BadWitness c j) := by
  have hi : i < 4 :=
    L4R4LeafPaths.PrimaryParityTree.leaf_lt_of_mem T.tree hiMem
  have hjOutside : j ∉ T.leaves := by
    intro hjMem
    exact L4R4LeafPaths.two_degree_one_primary_leaves_impossible
      c hcan T hiMem hjMem hij hdi hdj
  have hgoodi : HasGoodBranch c i :=
    degree_one_primary_leaf_has_good_branch c T hiMem hdi
  have hmin : LengthMinimalFor (MOD 3 0 4) c :=
    L4SixGateActualSlack.lengthMinimalFor_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  rcases L4R1Extraction.degree_one_good_or_bad
      0 (by omega) c hmin hj hdj with hgoodj | hbadj
  · have hwf : WF c := by
      simpa [WF] using hcan.1.1
    have hBXtwo : 2 ≤ BX c :=
      L4R1Counting.BX_ge_two_of_two_good
        0 (by omega) c hcan.1.2.1 hwf
        hi hj hij hgoodi hgoodj
    omega
  · exact ⟨hjOutside, hbadj⟩

end L4R4ThreeLeafDegreeOneBound
