import KnuthConjecture.Small.KnuthCritGeneral

set_option autoImplicit false
namespace KnuthCritGeneral.CritAt
open KnuthMenu L4ActualGraphCounts KnuthR1
variable {m s : Nat} {D : Circuit}

theorem length_eq (h : CritAt m s D) : D.length = 3 * m - 3 := by
  have hm := h.hm
  have hlow := KnuthGeneral.size_ge_ih (n := m + 1) (by omega)
    (by simpa using h.below) D h.minimal.wf h.minimal.computes
  have := h.len
  omega

end KnuthCritGeneral.CritAt
