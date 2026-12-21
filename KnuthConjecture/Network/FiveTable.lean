import KnuthConjecture.Network.SignTable

set_option autoImplicit false

/-! # Four independent reads and a product of two or three of them -/

namespace KnuthNet.Five

open TableSearch

def four := [0,1,2,3].map column

def search (k : Nat) (p c : Bool) :=
  possible (goal c (neg p (codeXor (four.take k)) :: four)) 4 four

set_option maxHeartbeats 1500000 in
theorem pair (p c : Bool) (h : search 2 p c = true) : p = true ∧ c = true := by
  cases p <;> cases c <;> first | exact ⟨rfl,rfl⟩ | exact False.elim (Bool.false_ne_true
    ((by decide +kernel : _ = false).symm.trans h))

set_option maxHeartbeats 1500000 in
theorem triple (p c : Bool) (h : search 3 p c = true) : c = false := by
  cases c
  · rfl
  cases p <;> exact False.elim (Bool.false_ne_true ((by decide +kernel : _ = false).symm.trans h))

set_option maxHeartbeats 1500000 in
theorem no_triple (p c : Bool) (h : search 3 p c = true) : False := by
  obtain rfl := triple p c h
  cases p <;> exact Bool.false_ne_true ((by decide +kernel : _ = false).symm.trans h)

end KnuthNet.Five
