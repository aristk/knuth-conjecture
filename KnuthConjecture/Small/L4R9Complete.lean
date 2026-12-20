import KnuthConjecture.Small.L4R9ParityUpper
import KnuthConjecture.Small.L4R9PortLower

set_option autoImplicit false
namespace L4R9Complete
open L4Parity
open L4R9PortLower
open L4R9ParityUpper

/-- R9(1) and R9(2) for the actual canonical six-gate MOD_3^{0,4} circuit. -/
theorem canonical40_R9
    (c : Circuit)
    (hcan : L4Canonical.Canonical40 c) :
    R9PortLower4 c ∧ R9ParityUpper c := by
  exact ⟨canonical40_R9PortLower4 c hcan,
    canonical40_R9ParityUpper c hcan⟩

end L4R9Complete
