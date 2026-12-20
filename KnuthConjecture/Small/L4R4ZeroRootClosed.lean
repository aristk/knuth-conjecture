import KnuthConjecture.Small.L4R4PrimaryExtractionPrivateClosure
import KnuthConjecture.Small.L4R4TwoInputBranchingXor

set_option autoImplicit false
namespace L4R4ZeroRootClosed
open L4Canonical
open L4Parity
open L4R4PrimaryTree
open L4R4PrimaryExtraction
open L4R4PrimaryExtractionProgress
open L4R4PrimaryExtractionPrivateClosure
open L4R4SecondReaderAND

theorem zero_root_two_leaf_residual_impossible
    (c : Circuit) (hcan : Canonical40 c) :
    ¬ R4ZeroRootTwoLeafResidual40 c := by
  rintro ⟨bias, i, j, hdeg, hfn, hi, hj, hij, hL, hR, _hesc⟩
  have h0 : 0 < c.length := by
    rw [hcan.1.2.2]
    omega
  exact
    L4R4TwoInputBranchingXor.sixGate_two_input_branching_xor_impossible
      c hcan.1 h0 hfn hi hj hij hL hR (by omega)

/-- The primary extraction holds unless the independent cone-AND residual
occurs. -/
theorem canonical40_primary_extraction_or_cone_residual
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c) :
    (∃ T : SelectedPrimaryParityTree c, 3 ≤ T.leaves.length) ∨
    R4IndependentConeANDResidual40 c := by
  rcases canonical40_primary_extraction_companion_source_eliminated
      c hcan hnoAnd with htree | hzero | hcone
  · exact Or.inl htree
  · exact False.elim (zero_root_two_leaf_residual_impossible c hcan hzero)
  · exact Or.inr hcone

/-- The capstone now depends on the independent cone-AND residual alone. -/
theorem R4PrimaryExtraction40_of_no_cone_residual
    (c : Circuit) (hnoCone : ¬ R4IndependentConeANDResidual40 c) :
    R4PrimaryExtraction40 c := by
  intro hcan hnoAnd
  rcases canonical40_primary_extraction_or_cone_residual c hcan hnoAnd with
    htree | hcone
  · exact htree
  · exact False.elim (hnoCone hcone)

end L4R4ZeroRootClosed
