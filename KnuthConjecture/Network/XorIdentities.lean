import KnuthConjecture.Network.Phase

set_option autoImplicit false

/-! # Transporting phases in parities -/

namespace KnuthNet

open KnuthMatrix

theorem xor_move (s u v : Bool) : u = xor s v ↔ xor s u = v := by
  constructor
  · rintro rfl
    simp
  intro eq
  rw [← eq]
  simp

theorem xor_balance (s t a b : Bool) : xor a b = xor s t ↔ xor s a = xor t b := by
  have exchange (x y u v : Bool) (h : xor x y = xor u v) : xor u x = xor v y := by
    apply bxor_false145
    rw [xor_exchange,h,Bool.xor_self]
  refine ⟨exchange _ _ _ _,fun h => ?_⟩
  rw [Bool.xor_comm a b,Bool.xor_comm s t]
  exact (exchange _ _ _ _ h).symm

theorem xor_cancel_phase (s u v : Bool) : xor (xor s u) (xor s v) = xor u v := by
  rw [xor_exchange,Bool.xor_self,Bool.false_xor]

/-- Deleting the row carrying x leaves the parity y. -/
theorem xor_residual {x y z : Bool} (h : xor (xor x y) z = x) : z = y := by
  apply (Bool.xor_right_inj (x := xor x y)).mp
  rw [h,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem xor_cancel_mid (a b c : Bool) : xor (xor a b) (xor b c) = xor a c := by
  rw [Bool.xor_comm a b,xor_cancel_phase]

theorem xor_unshift (s u v : Bool) : xor s (xor u (xor (xor s u) v)) = v := by
  rw [← Bool.xor_assoc]
  exact Bool.bne_self_left _ _

theorem xor_restore (s v p a : Bool) :
    xor (xor s (xor v (xor (xor (xor s v) p) a))) p = a := by
  rw [Bool.xor_assoc (xor s v),xor_unshift,Bool.xor_comm p a]
  simp

theorem xor_section (s x w v d : Bool) (e : w = xor (xor s (xor x v)) d) :
    xor s (xor (xor x w) v) = d := by
  rw [Bool.xor_right_comm,← Bool.xor_assoc]
  exact (xor_move _ _ _).mp e

theorem xor_opposite (p q a b : Bool) (e : xor a b = !(xor p q)) :
    xor p a = !(xor q b) := by
  rw [← Bool.xor_not] at e
  exact ((xor_balance _ _ _ _).mp e).trans (Bool.not_xor q b)

theorem xor_diff (a b : Bool) : xor a b = true ↔ a ≠ b := by
  constructor
  · rintro e rfl
    simp at e
  intro ne
  rw [Bool.eq_not_of_ne ne,Bool.not_xor_self]

theorem xor_test (a b : Bool) : (!(xor a b)) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,Bool.not_eq_true']
  exact ⟨fun h => bxor_false145 h,fun h => by rw [h,Bool.xor_self]⟩

theorem same_other {a b c : Bool} (ha : a ≠ b) (hc : c ≠ b) : c = a :=
  (Bool.eq_not_of_ne hc).trans (Bool.eq_not_of_ne ha).symm

end KnuthNet
