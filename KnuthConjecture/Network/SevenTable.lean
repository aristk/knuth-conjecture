import KnuthConjecture.Network.SignTable

set_option autoImplicit false

/-! # Five reads and two remaining products

Order the five independent signs in four groups according to whether
they occur in both products, only the first, only the second or neither.
Only the lengths of the first three groups are needed.
-/

namespace KnuthNet.Seven

open TableSearch

def search (k d r : Nat) (p q c : Bool) : Bool :=
  let X := [0,1,2,3,4].map column
  let u := neg p (codeXor (X.take (k+d)))
  let v := neg q (codeXor (X.take k ++ (X.drop (k+d)).take r))
  possible (goal c (u :: v :: X)) 5 X

set_option Elab.async false
set_option maxHeartbeats 5000000 in
theorem checked (k d r : Nat) (p q c : Bool) (hu : 3 ≤ k + d)
    (hv : 3 ≤ k + r) (ht : k + d + r ≤ 5) : search k d r p q c = false := by
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;> try omega
  all_goals cases c <;> cases p <;> cases q <;> decide +kernel

#print axioms checked

end KnuthNet.Seven
