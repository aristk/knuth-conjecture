import KnuthConjecture.Network.SevenWeight

set_option autoImplicit false

/-! # Neither or both extra characters involve the disappearing bit -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {k : Int} {p q : Triple} {P R : Word} {e : Bool}

theorem Triple.opposite (p : Triple) (b d) :
    p.val true b d = xor p.a (p.val false b d) := by
  simp [val,Bool.xor_left_comm]

theorem Triple.always_aux (k : Int)
    (h : ∀ a b d, (k + signZ a + signZ b + signZ d + signZ (p.val a b d)
      + signZ (q.val a b d)) % 3 = 0)
    (ha : p.a = true) : False := by
  obtain ⟨b,d,zero⟩ := cancel_two k
  have x := h false b d
  have y := h true b d
  rw [Triple.opposite,ha,Bool.true_xor,signZ_not,q.opposite] at y
  rw [show signZ false = 1 from rfl] at x
  rw [show signZ true = -1 from rfl] at y
  by_cases e : q.a = true
  · have eq (b d) : (k + signZ b + signZ d) % 3 = 0 := by
      have u := h false b d
      have v := h true b d
      rw [show signZ false = 1 from rfl] at u
      rw [show signZ true = -1 from rfl,p.opposite,q.opposite,e,ha,Bool.true_xor,
        Bool.true_xor,signZ_not,signZ_not] at v
      omega
    have u := eq false false
    have v := eq false true
    simp [signZ] at u v
    omega
  rw [Bool.eq_false_iff.mpr e,Bool.false_xor] at y
  have := signZ_pm (q.val false b d)
  omega

theorem Triple.always (k : Int)
    (h : ∀ a b d, (k + signZ a + signZ b + signZ d + signZ (p.val a b d)
      + signZ (q.val a b d)) % 3 = 0) : False := by
  have hp := Bool.eq_false_iff.mpr (always_aux k h)
  have hq := Bool.eq_false_iff.mpr (always_aux (p := q) (q := p) k (fun a b d =>
    by rw [Int.add_right_comm];exact h a b d))
  have s := h false false false
  have t := h true false false
  rw [p.opposite,q.opposite,hp,hq,Bool.false_xor,Bool.false_xor] at t
  rw [show signZ false = 1 from rfl] at s t
  rw [show signZ true = -1 from rfl] at t
  omega

theorem Triple.rigid (k : Int) (h : ∀ a b d,
    (k + signZ a + signZ b + signZ d) % 3 ≠ 0 → p.val a b d = false) :
    p.a = false ∧ p.b = false ∧ p.d = false := by
  obtain ⟨u,v,z⟩ := cancel_two k
  have yes (t) : (k + signZ u + signZ v + signZ t) % 3 ≠ 0 := by have := signZ_pm t;omega
  have i (a) := h a u v (by have := signZ_pm a;omega)
  have j (b) := h u b v (by have := signZ_pm b;omega)
  have l (d) := h u v d (yes d)
  have ha := (i false).trans (i true).symm
  have hb := (j false).trans (j true).symm
  have hd := (l false).trans (l true).symm
  have l (x y : Bool) : x = xor y x ↔ y = false := by cases x <;> simp
  have r (x y : Bool) : x = xor x y ↔ y = false := by cases x <;> simp
  simpa [Triple.val,l,r] using And.intro ha (And.intro hb hd)

#print axioms Triple.rigid

end KnuthNet.Seven
