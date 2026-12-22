import KnuthConjecture.Network.SevenDisplay

set_option autoImplicit false

/-! # When the answer is unchanged on flipping one bit -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {k : Int} {p q : Triple} {P R : Word} {e : Bool}

theorem cancel_two (k : Int) : ∃ a b, (k + signZ a + signZ b) % 3 = 0 := by
  by_cases z : k % 3 = 0
  · exact ⟨false,true,by simp [signZ];omega⟩
  by_cases o : k % 3 = 1
  · exact ⟨false,false,by simp [signZ];omega⟩
  exact ⟨true,true,by simp [signZ];omega⟩

theorem Ignores.neither (h : Ignores k P R e) (l : P.v = false) (r : R.v = false)
    (a b d) :
    (k + signZ e + signZ a + signZ b + signZ d + signZ ((P.side e).val a b d) +
      signZ ((R.side e).val a b d)) % 3 = 0 := by
  have he := h a b d
  rw [Bool.eq_iff_iff] at he
  simp only [query,Word.val,l,r,Bool.false_and,Bool.false_xor,
    decide_eq_true_iff] at he
  rw [show signZ false = 1 from rfl,show signZ true = -1 from rfl] at he
  omega

theorem Ignores.one (h : Ignores k P R e) (l : P.v = true) (r : R.v = false)
    (a b d) (transmit : (P.side e).val a b d = false) :
    (k + signZ e + signZ a + signZ b + signZ d + signZ ((R.side e).val a b d)) % 3 = 0 := by
  have he := h a b d
  rw [Bool.eq_iff_iff] at he
  simp only [query,Word.val,l,r,Bool.false_and,Bool.true_and,Bool.false_xor,
    transmit,Bool.xor_false,decide_eq_true_iff] at he
  rw [show signZ false = 1 from rfl,show signZ true = -1 from rfl] at he
  omega

theorem Ignores.both (h : Ignores k P R e) (l : P.v = true) (r : R.v = true)
    (a b d) (nz : (k + signZ e + signZ a + signZ b + signZ d) % 3 ≠ 0) :
    (P.side e).val a b d = false ∧ (R.side e).val a b d = false := by
  have he := h a b d
  rw [Bool.eq_iff_iff] at he
  simp only [query,Word.val,l,r,Bool.true_and,Bool.false_xor,Bool.true_xor,signZ_not,
    decide_eq_true_iff] at he
  rw [show signZ false = 1 from rfl,show signZ true = -1 from rfl] at he
  have hl := signZ_pm ((P.side e).val a b d)
  have hr := signZ_pm ((R.side e).val a b d)
  have pos (x : Bool) (hx : signZ x = 1) : x = false := by cases x <;> first | rfl | contradiction
  exact ⟨pos _ (by omega),pos _ (by omega)⟩

end KnuthNet.Seven
