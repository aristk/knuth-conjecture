import KnuthConjecture.Small.KnuthGeneral
import KnuthConjecture.Small.L3Unembed

set_option autoImplicit false
namespace KnuthLiftBridge
open KnuthMenu KnuthMenuLemmas KnuthGeneral L4GraphReducedMinimal L4ActualGraphCounts

/-- The menu step at `n` and the bound below `n` give the bound at `n`. -/
theorem kLower_of_menuStep {n : Nat} (hIH : KBelow n) (hstep : MenuStep n) : KLower n := by
  intro r c hwf hcomp
  obtain ⟨d0, hmin, hle⟩ := L4R1Complete.exists_lengthMinimalFor_of_witness _ c hwf hcomp
  apply Classical.byContradiction
  intro hlt
  obtain ⟨m, r', d, hm3, hmn, hdwf, hdcomp, hineq⟩ := hstep r d0 hmin (by omega)
  have := hIH m hm3 hmn r' d hdwf hdcomp
  omega

end KnuthLiftBridge
