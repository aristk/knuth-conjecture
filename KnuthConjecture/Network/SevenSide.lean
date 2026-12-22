import KnuthConjecture.Network.SevenEdge

set_option autoImplicit false

/-! # The two faces of the exceptional pair of characters -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

theorem Word.change (p : Word) (e y a b d : Bool) :
    p.val (!e) y a b d = xor p.u (p.val e y a b d) := by
  cases h : p.u <;> simp [Word.val,Word.side,Triple.val,h,Bool.xor_left_comm,Bool.xor_comm]

theorem same_sign (a b : Bool) : (signZ a - signZ b) % 3 = 0 ↔ a = b := by
  have := Bool.toNat_le a
  have := Bool.toNat_le b
  rw [Block.num_eq,Block.sign_num,Block.sign_num]
  omega

theorem three_signs (a b d : Bool) :
    (signZ a + signZ b + signZ d) % 3 = 0 ↔ a = b ∧ b = d := by
  have := Bool.toNat_le a
  have := Bool.toNat_le b
  have := Bool.toNat_le d
  rw [Block.num_eq,Block.num_eq b d,Block.sign_num,Block.sign_num,Block.sign_num]
  omega

theorem equal_pair (e a b : Bool) : a = e ∧ b = e ↔ e = a ∧ a = b :=
  ⟨fun ⟨x,y⟩ => ⟨x.symm,x.trans y.symm⟩,fun ⟨x,y⟩ => ⟨x.symm,(x.trans y).symm⟩⟩

theorem opposite_pair (e a b : Bool) :
    a = (!e) ∧ b = (!e) ↔ e = (!a) ∧ (!a) = (!b) := by
  rw [← equal_pair,Bool.not_eq_eq_eq_not,Bool.not_eq_eq_eq_not]

variable {k : Int} {e : Bool} {p q : Word} (h : Exception k e p q)
include h

theorem Exception.inside (y a b d : Bool) :
    query k p q e y a b d = agree3 a b (!d) := by
  have z := h.zero
  rw [Bool.eq_iff_iff]
  simp [query,Word.val,h.plain,h.absent,h.first,h.second,Triple.val,agree3]
  by_cases eq : b = a
  · subst b
    simp [signZ_not]
    rw [← same_sign,signZ_not]
    omega
  rw [Bool.eq_not_of_ne eq]
  have := signZ_pm y
  simp [signZ_not]
  omega

theorem Exception.other (y a b d : Bool) :
    query k p q (!e) y a b d = true ↔
      (signZ e + signZ y + signZ a + signZ b + signZ d +
        signZ (xor p.u (xor y (!(xor a b)))) + signZ (xor q.u (xor (xor a b) d))) % 3 = 0 := by
  have z := h.zero
  rw [query,decide_eq_true_iff,Word.change,Word.change,Bool.xor_assoc a b d]
  simp [Word.val,h.plain,h.absent,h.first,h.second,Triple.val,signZ_not]
  omega

theorem Exception.same (y a d : Bool) :
    query k p q (!e) y a a d = true ↔
      (signZ e + signZ y - signZ a + signZ d +
        signZ (xor p.u (!y)) + signZ (xor q.u d)) % 3 = 0 := by
  rw [h.other]
  simp
  omega

theorem Exception.different (y a d : Bool) :
    query k p q (!e) y a (!a) d = true ↔
      (signZ e + signZ y + signZ d +
        signZ (xor p.u y) + signZ (xor q.u (!d))) % 3 = 0 := by
  rw [h.other]
  simp [signZ_not]
  omega

end KnuthNet.Seven
