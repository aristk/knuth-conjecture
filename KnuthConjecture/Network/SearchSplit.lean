import KnuthConjecture.Network.TableSearch

set_option autoImplicit false

/-! # Splitting a finite gate search into smaller kernel reductions -/

namespace KnuthNet.TableSearch

theorem stepThree {t x y bgt : Nat} {R : List Nat} {k : List Nat → Bool}
    (h : bgt = 3) (a : tryGate t x y k R = false) (b : tryGate t x y k (x :: R) = false)
    (c : tryGate t x y k (y :: R) = false)
    (d : gates x y (fun z => k (z :: x :: y :: R)) = false) : step t bgt k x y R = false := by
  subst bgt
  simp [step, trial, a, b, c, d]

theorem splitGate {x y : Nat} {k : Nat → Bool}
    (a : k (Nat.xor x y) = false) (b : k (Nat.land x y) = false)
    (c : k (Nat.xor x (Nat.land x y)) = false) (d : k (Nat.xor y (Nat.land x y)) = false)
    (e : k (Nat.lor x y) = false) : gates x y k = false := by
  simp only [gates, a, b, c, d, e, Bool.or_self]

end KnuthNet.TableSearch
