import KnuthConjecture.Small.L4R4ThreeLeafD1Three
import KnuthConjecture.Small.L4R4ThreeLeafD1Two
import KnuthConjecture.Small.L4R4TwoInputGate

set_option autoImplicit false
namespace L4R4CompleteThreeLeafDegreeOneBound
open L4Canonical
open L4Parity
open L4R4PrimaryTree
open L4R4ThreeLeafEquality

theorem canonical40_three_leaf_degree_one_bound
    (c : Circuit) :
    Canonical40ThreeLeafDegreeOneBound c := by
  intro hcan hnoAnd T hlen
  have heq := L4R4ThreeLeafDegreeOneBound.canonical40_d1_eq_BX_add_one c hcan
  have hle3 := L4R4TwoInputGate.canonical40_d1_le_three c hcan
  have hBXge1 := L4R4ThreeLeafEquality.selected_primary_tree_root_mem_BX c T
  have hcases : d1 c = 2 ∨ d1 c = 3 := by omega
  rcases hcases with h2 | h3
  · exact (L4R4ThreeLeafD1Two.canonical40_no_three_leaf_tree_at_d1_two
      c hcan hnoAnd T hlen h2).elim
  · exact (L4R4ThreeLeafD1Three.canonical40_no_three_leaf_tree_at_d1_three
      c hcan hnoAnd T hlen h3).elim

end L4R4CompleteThreeLeafDegreeOneBound
