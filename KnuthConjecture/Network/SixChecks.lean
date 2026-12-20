import KnuthConjecture.Network.SixTable
import KnuthConjecture.Network.SearchSplit

set_option autoImplicit false

namespace KnuthNet.Six

open TableSearch

/-! Split the largest checks by the first truth table to keep the size
    of each kernel reduction small. -/

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem checked (a d : Nat) (p c read : Bool)
    (ha : a ≤ 2) (hd : d ≤ 3) (hl : 2 ≤ a + d) : search a d p c read = false := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases ha' with rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl <;> try omega
  all_goals cases read <;> cases c <;> cases p
  all_goals
    first
    | unfold search first
      apply stepThree
      · decide
      all_goals first | unfold tryGate | skip
      all_goals apply splitGate
      all_goals decide +kernel
    | decide +kernel

#print axioms checked

end KnuthNet.Six
