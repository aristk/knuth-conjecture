import KnuthConjecture.Network.ChoiceTable

set_option autoImplicit false

/-! # The external part of a cyclic network on five independent signs

If the equations use at most three inputs, at most five ordinary
gates remain. With four inputs to the equations at most four remain.
In each case we allow every affine combination of these inputs.
-/

namespace KnuthNet.TableSearch

def cube (p d : Nat) : Bool :=
  let X := [0,1,2,3,4].map column
  anyChoice (allows (goal true X) d) (d+1) (X.drop p ++ sums (X.take p)) []

set_option Elab.async false
set_option maxHeartbeats 30000000

theorem cube_three : cube 3 5 = false := by decide +kernel
theorem cube_four : cube 4 4 = false := by decide +kernel

#print axioms cube_three
#print axioms cube_four

end KnuthNet.TableSearch
