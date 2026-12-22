import KnuthConjecture.Network.SevenSide

set_option autoImplicit false

/-! # Fixing the private input of the first character -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

open Block

variable {k : Int} {e : Bool} {p q : Word} (h : Exception k e p q)
include h

/-- With no control in the second product the opposite face has a single point. -/
theorem Exception.one (r : q.u = false) (a b d : Bool) :
    query k p q (!e) (!e) a b d = true ↔
      (a,b,d) = Control.solid (xor p.u (!e)) := by
  by_cases eq : b = a
  · subst b
    rw [h.same]
    cases i : p.u
    · simp [r,Control.solid,signZ_not]
      have ht := three_signs e (!a) (!d)
      rw [signZ_not,signZ_not] at ht
      rw [opposite_pair e a d,← ht]
      omega
    simp [r,Control.solid,signZ_not]
    have ht := three_signs e a d
    rw [equal_pair e a d,← ht]
    omega
  rw [Bool.eq_not_of_ne eq,h.different]
  have := signZ_pm e
  have contra (t : Bool) : ¬(a = t ∧ (!a) = t ∧ d = t) := by
    rintro ⟨rfl,z,_⟩
    simp at z
  simp only [Control.solid,Prod.mk.injEq,contra,iff_false]
  cases p.u <;> simp [r,signZ_not] <;> omega

theorem Exception.outer (r : q.u = false) (cheap : Cheap (Seven.test k p q)) : False := by
  let c := xor p.u (!e)
  let g (t : Quad) : Quint := (xor (!e) (W t),!e,B t,C t,xor true (A t))
  have pm : quint.Perm [V,Q,J,F,H] :=
    (List.Perm.swap _ _ _).trans (((List.perm_middle (a := J) (l₁ := [F,H]) (l₂ := [])).cons _).cons _)
  refine cheap.one pm g ⟨!e,fun _ => rfl⟩ ?_
  have eq : Seven.test k p q ∘ g = spike (!c,c,c) := by
    funext t
    change query k p q (xor (!e) (W t)) (!e) (B t) (C t) (xor true (A t)) = _
    rw [spike,Bool.eq_iff_iff,Bool.true_xor]
    cases hw : W t
    · simp only [Bool.xor_false,h.one r,Control.solid,Bool.false_eq_true,ite_false,decide_eq_true_iff]
      change (B t,C t,!A t) = (c,c,c) ↔ (A t,B t,C t) = (!c,c,c)
      simp only [Prod.mk.injEq,Bool.not_eq_eq_eq_not,and_comm,and_left_comm]
    simp [h.inside,agree3]
    exact ⟨fun ⟨u,v⟩ => ⟨(u.trans v).symm,u⟩,fun ⟨u,v⟩ => ⟨v,(u.trans v).symm⟩⟩
  rw [eq]
  exact spike.lower _ (!e) true

end KnuthNet.Seven
