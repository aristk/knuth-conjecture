import KnuthConjecture.Network.EightCheck
import KnuthConjecture.Network.ComplementTest

set_option autoImplicit false

/-! # The only possible supports of the two extra characters under an anti-period -/

namespace KnuthNet.Eight
open TableSearch

set_option maxHeartbeats 60000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem canonical {k d r : Nat} {p q : Bool} (hd : k+d = 3 ∨ k+d = 5)
    (hr : k+r = 3 ∨ k+r = 5) (hl : k+d+r ≤ 6)
    (ht : TableSearch.complement (signs k d r p q) = true) :
    k = 0 ∧ d = 3 ∧ r = 3 ∧ p = true ∧ q = true := by
  have choices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd with hd | hd <;> rcases hr with hr | hr
  all_goals simp only [Nat.add_comm _ d,Nat.add_comm _ r] at hd hr
  all_goals first | omega | skip
  all_goals have ed := Nat.eq_sub_of_add_eq hd
  all_goals have er := Nat.eq_sub_of_add_eq hr
  all_goals subst d; subst r
  all_goals revert ht
  all_goals cases p <;> cases q <;> decide +kernel

#print axioms canonical
end KnuthNet.Eight
