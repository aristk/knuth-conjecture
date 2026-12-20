import KnuthConjecture.Small.L4R4ZeroCompanionPrivateClosure
import KnuthConjecture.Small.L4R4ZeroCompanionRootSourceProgress33

set_option autoImplicit false
namespace L4R4PrimaryExtractionPrivateClosure
open L4Canonical
open L4Parity
open L4R4PrimaryTree
open L4R4PrimaryExtraction
open L4R4PrimaryExtractionProgress
open L4R4PrimaryExtractionNext
open L4R4SecondReaderAND
open R1Star
open CircuitTwoBadBridge

/-- Eliminate both companion-source arms from the refined frontier.  The
same certificate is retained: a root source is excluded by the actual
output-pair contradiction, and a private source by its saved BadWitness.
Only the zero-root case and independent-cone AND case remain. -/
theorem canonical40_primary_extraction_companion_source_eliminated
    (c : Circuit) (hcan : Canonical40 c)
    (hnoAnd : NoInputAND c) :
    (∃ T : SelectedPrimaryParityTree c, 3 ≤ T.leaves.length) ∨
    R4ZeroRootTwoLeafResidual40 c ∨
    R4IndependentConeANDResidual40 c := by
  rcases L4R4PrimaryExtractionNext.canonical40_primary_extraction_root_companion_refined_frontier
      c hcan hnoAnd with htree | hrest
  · exact Or.inl htree
  · rcases hrest with hroot0 | hrest
    · exact Or.inr (Or.inl hroot0)
    · rcases hrest with hcomp | hcone
      · obtain ⟨F, hcase⟩ := hcomp
        rcases hcase with hprivate | hroot
        · rcases zero_companion_frontier_source_root_or_private
              c hcan F with hsourceRoot | hsourcePrivate
          · exact False.elim (hprivate hsourceRoot)
          · exact False.elim
              (zero_companion_private_source_impossible
                c hcan hnoAnd F ⟨hprivate, hsourcePrivate⟩)
        · exact False.elim
            (zero_companion_root_source_impossible c hcan F hroot.1)
      · exact Or.inr (Or.inr hcone)

end L4R4PrimaryExtractionPrivateClosure
