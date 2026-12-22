import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.TripleSum

set_option autoImplicit false

/-! # Four reads and a fifth sign

If the fifth sign depends on three inputs, its quadruple has
positive or negative product. If it depends on four, fixing one
input gives us the choice of product. A negative product exposes
majority, provided the residual bias is nonzero.
-/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

def test4 (c d w x y z : Bool) : Bool :=
  decide (((if c then 1 else 0 : Int) + signZ w + fourSum d x y z) % 3 = 0)

def five (k : Nat) (p c : Bool) (t : Quad) : Bool :=
  test4 c (if k = 4 then xor p (W t) else p) (W t) (A t) (B t) (C t)

theorem positive (c w x y z : Bool) :
    test4 c false w x y z = control c (xor (!c) w,x,y,z) := by
  unfold test4
  rw [fourSum.positive]
  by_cases h : agree3 x y z = true
  · have eq := h
    simp [agree3] at eq
    obtain ⟨rfl, rfl⟩ := eq
    cases c <;> cases w <;> simp [control, W, A, B, C, X, Y, Z, h, signZ] <;>
      split <;> simp_all
  have ne : (x || y || z) = true := by
    apply Classical.byContradiction
    intro hn
    have he := Bool.eq_false_iff.mpr hn
    simp at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
    exact h rfl
  rw [ite_eq_right h]
  cases c <;> cases w <;> simp [control, W, A, B, C, X, Y, Z, Bool.eq_false_iff.mpr h, ne, signZ]

theorem negative (c w : Bool) (hc : w = false ∨ c = false) :
    Lower (fun t : Trio => test4 c true w (X t) (Y t) (Z t)) trio 4 := by
  apply Lower.sample id majority .rfl
  refine ⟨xor (!c) w, fun t => ?_⟩
  change test4 _ _ _ (X t) (Y t) (Z t) = xor _ (major (X t) (Y t) (Z t))
  unfold test4
  rw [fourSum.major]
  generalize major (X t) (Y t) (Z t) = u
  -- The bias determines the phase. The majority bit must be opposite to it.
  let p := xor (!c) w
  have balance : ((if c then 1 else 0 : Int) + signZ w + signZ p) % 3 = 0 := by
    cases c
    · simp [p, signZ_not]
      omega
    · have := hc.resolve_right (by decide)
      subst w
      rfl
  change decide (((if c then 1 else 0 : Int) + signZ w + 2 * signZ u) % 3 = 0) = xor p u
  rw [Bool.eq_iff_iff, decide_eq_true_eq, xor_diff]
  have := signZ_pm p
  by_cases same : u = p
  · rw [same]
    constructor
    · intro eq
      exfalso
      omega
    · exact fun h => False.elim (h rfl)
  rw [Bool.eq_not_of_ne same,signZ_not]
  exact ⟨fun _ => by simp, fun _ => by omega⟩

theorem needs_control {g : Quad → Bool} (x y z : Bool)
    (h : g (false,x,y,z) ≠ g (true,x,y,z)) : ¬Determines g [A,B,C] :=
  fun hc => h (hc _ _ (by simp [A,B,C]))

theorem triple_lower (p c : Bool) : Lower (five 3 p c) quad 5 := by
  cases p
  · let t (r : Quad) : Quad := (xor (!c) (W r), r.2)
    apply Lower.sample t ((control_lower c).phase (!c)) .rfl
    refine ⟨false, fun r => ?_⟩
    change test4 c false (xor (!c) (W r)) (A r) (B r) (C r) = _
    rw [positive, Bool.false_xor]
    simp
    rfl
  apply Lower.fix (f := five 3 true c) (a := W) (R := [A,B,C]) _ .rfl (fun t : Trio => (false,t))
    ⟨false, fun _ => rfl⟩ (negative c false (.inl rfl))
  apply needs_control c c c
  cases c <;> exact Ne.symm Bool.false_ne_true

theorem product_lower (p c : Bool) (bad : ¬(p = false ∧ c = true)) :
    Lower (five 4 p c) quad 5 := by
  have h : (!p) = false ∨ c = false := by cases p <;> simp_all
  have face : (five 4 p c) ∘ (fun t : Trio => (!p,t)) =
      (fun t : Trio => test4 c true (!p) (X t) (Y t) (Z t)) := by
    funext t
    simp [five, W, A, B, C]
  apply Lower.fix (a := W) (R := [A,B,C]) _ .rfl (fun t : Trio => (!p,t))
    ⟨!p, fun _ => rfl⟩
  · rw [face]
    exact negative c (!p) h
  apply needs_control (!p) (!p) p
  cases p
  · obtain rfl := h.resolve_left (by decide)
    exact Bool.false_ne_true
  cases c
  · exact Ne.symm Bool.false_ne_true
  exact Bool.false_ne_true

#print axioms triple_lower
#print axioms product_lower

end KnuthNet.Restriction
