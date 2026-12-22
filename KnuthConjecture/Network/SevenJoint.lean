import KnuthConjecture.Network.SevenTrace

set_option autoImplicit false

/-! # One extra character involves the disappearing bit -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {k : Int} {p q : Triple} {P R : Word} {e : Bool}

def Cancels (k : Int) (p q : Triple) :=
  ∀ a b d, p.val a b d = false →
    (k + signZ a + signZ b + signZ d + signZ (q.val a b d)) % 3 = 0

variable (h : Cancels k p q)
include h

theorem Cancels.nonzero {a b d} (e : p.val a b d = false) :
    (k + signZ a + signZ b + signZ d) % 3 ≠ 0 := by
  have := h _ _ _ e
  have := signZ_pm (q.val a b d)
  omega

theorem Cancels.single (ha : p.a = true) (hb : p.b = false) (hd : p.d = false) : False := by
  obtain ⟨b,d,z⟩ := cancel_two (k + signZ p.phase)
  exact (h.nonzero (a := p.phase) (b := b) (d := d) (by simp [Triple.val,ha,hb,hd])) z

/-- On the parity plane each of the three mixed points would require
the opposite phase from the constant point. A character cannot do this. -/
theorem Cancels.all (ha : p.a = true) (hb : p.b = true) (hd : p.d = true) : False := by
  let t := p.phase
  have base := h t t t (by simp [Triple.val,ha,hb,hd,t])
  have ne {a b d} (e : p.val a b d = false)
      (mixed : signZ a + signZ b + signZ d = -signZ t)
      (eq : q.val a b d = q.val t t t) : False := by
    have := h _ _ _ e
    rw [eq] at this
    have := signZ_pm t
    omega
  by_cases ab : q.a = q.b
  · apply ne (a := !t) (b := !t) (d := t)
    · simp [Triple.val,ha,hb,hd,t]
    · rw [signZ_not];omega
    simp [Triple.val,ab]
  by_cases bd : q.b = q.d
  · apply ne (a := t) (b := !t) (d := !t)
    · simp [Triple.val,ha,hb,hd,t]
    · rw [signZ_not];omega
    simp [Triple.val,bd]
  have ad : q.a = q.d := by rw [Bool.eq_not_of_ne ab,Bool.eq_not_of_ne bd,Bool.not_not]
  apply ne (a := !t) (b := t) (d := !t)
  · simp [Triple.val,ha,hb,hd,t]
  · rw [signZ_not];omega
  simp [Triple.val,ad,Bool.xor_left_comm]

theorem Cancels.two (ha : p.a = true) (hb : p.b = true) (hd : p.d = false) :
    p.phase = true ∧ k % 3 = 0 ∧
      (q = ⟨true,false,false,true⟩ ∨ q = ⟨false,true,true,true⟩) := by
  have hp : p.phase = true := by
    cases e : p.phase
    · obtain ⟨v,d,z⟩ := cancel_two k
      have nz := h.nonzero (a := !v) (b := !v) (d := d) (by simp [Triple.val,ha,hb,hd,e])
      rw [signZ_not] at nz
      omega
    rfl
  have mix (a d) := h.nonzero (a := a) (b := !a) (d := d)
    (by simp [Triple.val,ha,hb,hd,hp])
  have bal : k % 3 = 0 := by
    have m := mix false false
    have n := mix false true
    simp [signZ] at m n
    omega
  have law (a d) : q.val a (!a) d = !d := by
    have he := h a (!a) d (by simp [Triple.val,ha,hb,hd,hp])
    rw [signZ_not] at he
    apply Bool.eq_not_of_ne
    intro eq
    rw [eq] at he
    have := signZ_pm d
    omega
  refine ⟨hp,bal,?_⟩
  have x := law false false
  have y := law true false
  have z := law true true
  simp [Triple.val] at x y z
  have a := Bool.eq_not_of_ne (Ne.symm y)
  have b := Bool.eq_not_of_ne (Ne.symm x)
  have d : q.d = true := by
    rw [a] at z
    cases t : q.d
    · simp [t] at z
    rfl
  have rep : q = ⟨q.phase,!q.phase,!q.phase,true⟩ := by
    calc q = ⟨q.phase,q.a,q.b,q.d⟩ := rfl
         _ = _ := by rw [a,b,d]
  cases t : q.phase
  · right;rw [t] at rep;exact rep
  left;rw [t] at rep;exact rep

#print axioms Cancels.all

end KnuthNet.Seven
