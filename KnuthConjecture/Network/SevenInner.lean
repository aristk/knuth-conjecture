import KnuthConjecture.Network.SevenSide

set_option autoImplicit false

/-! # Fixing a sign in the second product -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

open Block

theorem two_ends (e : Bool) (f : Bool → Bool → Bool → Bool → Bool)
    (left : ∀ y a b, f e y a b = true ↔ a = e ∧ b = e)
    (right : ∀ y a b, f (!e) y a b = true ↔ y = (!e) ∧ a = (!e) ∧ b = (!e))
    (t : Quad) : f (B t) (xor e (W t)) (A t) (C t) = spike (e,e,e) t := by
  rw [spike,Bool.eq_iff_iff]
  have te : t.2 = (A t,B t,C t) := rfl
  by_cases mid : B t = e
  · rw [mid,left]
    cases hw : W t <;> simp [te,agree3,mid]
    exact fun _ => eq_comm
  rw [Bool.eq_not_of_ne mid,right]
  cases hw : W t <;> simp [te,agree3,Bool.eq_not_of_ne mid]
  exact fun _ => Bool.not_eq_eq_eq_not.symm.trans eq_comm

variable {k : Int} {e : Bool} {p q : Word} (h : Exception k e p q)
include h

theorem Exception.high (r : q.u = true) (l : p.u = true) (y a b : Bool) :
    query k p q (!e) y a b (!e) = true ↔ y = (!e) ∧ a = (!e) ∧ b = (!e) := by
  by_cases eq : b = a
  · subst b
    rw [h.same]
    simp [l,r,signZ_not]
    have ht := three_signs e (!y) (!a)
    rw [signZ_not,signZ_not] at ht
    rw [opposite_pair e y a,← ht]
    omega
  rw [Bool.eq_not_of_ne eq,h.different]
  have := signZ_pm e
  simp [l,r,signZ_not]
  constructor
  · intro;omega
  rintro ⟨_,bad,rfl⟩
  simp at bad

theorem Exception.low (r : q.u = true) (l : p.u = false) (y a b : Bool) :
    query k p q (!e) y (!e) (!a) b = true ↔ y = (!e) ∧ a = (!e) ∧ b = (!e) := by
  by_cases eq : a = e
  · subst a
    rw [h.same]
    have := signZ_pm e
    simp [l,r,signZ_not]
    omega
  rw [Bool.eq_not_of_ne eq,h.different]
  simp [l,r]
  have ht := three_signs e (!y) (!b)
  rw [signZ_not,signZ_not] at ht
  rw [opposite_pair e y b,← ht]
  omega

theorem Exception.inner (r : q.u = true) (cheap : Cheap (Seven.test k p q)) : False := by
  cases l : p.u
  · let g (t : Quad) : Quint := (B t,xor e (W t),!e,xor true (A t),C t)
    have pm : quint.Perm [F,V,H,Q,J] :=
      ((List.Perm.swap _ _ _).cons _).trans (List.perm_middle (a := Q)
        (l₁ := [F,V,H]) (l₂ := [J])).symm
    refine cheap.one pm g ⟨!e,fun _ => rfl⟩ ?_
    have eq : Seven.test k p q ∘ g = spike (e,e,e) := by
      have left (y a b : Bool) : query k p q e y (!e) (!a) b = true ↔ a = e ∧ b = e := by
        simp [h.inside,agree3]
        exact (equal_pair _ _ _).symm
      funext t
      change query k p q (B t) (xor e (W t)) (!e) (xor true (A t)) (C t) = _
      rw [Bool.true_xor]
      exact two_ends e (fun x y a b => query k p q x y (!e) (!a) b) left (h.low r l) t
    rw [eq]
    exact spike.lower _ e true
  let g (t : Quad) : Quint := (B t,xor e (W t),A t,C t,!e)
  have pm : quint.Perm [J,V,F,Q,H] := (List.perm_middle (a := J)
    (l₁ := [Q,V,F,H]) (l₂ := [])).trans
      ((List.perm_middle (a := Q) (l₁ := [V,F]) (l₂ := [H])).symm.cons _)
  refine cheap.one pm g ⟨!e,fun _ => rfl⟩ ?_
  have eq : Seven.test k p q ∘ g = spike (e,e,e) := by
    have left (y a b : Bool) : query k p q e y a b (!e) = true ↔ a = e ∧ b = e := by
      simp [h.inside,agree3]
      exact fun he => by rw [he]
    exact funext (two_ends e (fun x y a b => query k p q x y a b (!e)) left (h.high r l))
  rw [eq]
  simpa only [Bool.false_xor,Function.comp_def] using! spike.lower (e,e,e) e false

#print axioms Exception.inner

end KnuthNet.Seven
