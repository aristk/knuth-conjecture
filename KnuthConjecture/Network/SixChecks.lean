import KnuthConjecture.Network.SixTable

set_option autoImplicit false

namespace KnuthNet.Six

open TableSearch

/-! Split the largest checks by the first truth table to keep the size
    of each kernel reduction small. -/

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000
set_option Elab.async false

private theorem stepThree {t x y bgt : Nat} {R : List Nat} {k : List Nat → Bool}
    (h : bgt = 3) (a : tryGate t x y k R = false) (b : tryGate t x y k (x :: R) = false)
    (c : tryGate t x y k (y :: R) = false)
    (d : gates x y (fun z => k (z :: x :: y :: R)) = false) : step t bgt k x y R = false := by
  subst bgt
  simp [step, trial, a, b, c, d]

private theorem five {x y : Nat} {k : Nat → Bool}
    (a : k (Nat.xor x y) = false) (b : k (Nat.land x y) = false)
    (c : k (Nat.xor x (Nat.land x y)) = false) (d : k (Nat.xor y (Nat.land x y)) = false)
    (e : k (Nat.lor x y) = false) : gates x y k = false := by
  simp only [gates, a, b, c, d, e, Bool.or_self]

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
      all_goals apply five
      all_goals decide +kernel
    | decide +kernel

#print axioms checked

end KnuthNet.Six
