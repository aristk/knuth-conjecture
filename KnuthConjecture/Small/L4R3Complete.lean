import KnuthConjecture.Small.L4R3TerminalOutputComplete

set_option autoImplicit false
namespace L4R3Complete
open L4Parity
open L4Canonical
open L4R3TerminalOutputComplete

theorem R3PrimaryAndUnique40_of_Canonical40
    (c : Circuit)
    (hcan : Canonical40 c) :
    R3PrimaryAndUnique40 c := by
  exact
    canonical40_R3PrimaryAndUnique40
      c hcan

theorem no_two_direct_and_consumers_Canonical40
    (c : Circuit)
    (hcan : Canonical40 c)
    {i : Nat}
    (hi : i < 4) :
    ¬ 2 ≤ directAndConsumerCount c i := by
  intro htwo
  have huniq :=
    R3PrimaryAndUnique40_of_Canonical40
      c hcan i hi
  omega

end L4R3Complete
