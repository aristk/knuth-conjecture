import KnuthConjecture.AlgebraicDegree
import KnuthConjecture.Complexity
import KnuthConjecture.LowerBound.Final
import KnuthConjecture.Small.KnuthSevenCritical

/-!
# Unconditional bounds

The general lower bound is the affine restriction theorem with additive
constant eleven. The structural proofs at lengths three through six give
the sharp bound for all three residues there. They also settle the
critical residue at length seven.
-/

set_option autoImplicit false

namespace KnuthConjecture

theorem lower_bound (n r : Nat) : 3 * n ≤ complexity n r + 11 := by
  by_cases hn : 2 ≤ n
  · rw [complexity_eq_L hn]
    obtain ⟨C, hw, hc⟩ := KnuthTiny.witness n r
    obtain ⟨D, hd, he, hl⟩ := (L_spec n r C hw hc).2
    rw [← hl]
    apply size_ge_3n_11_GMOD3_B2 (fun _ => false) n D r hd
    intro x
    rw [he, GMOD3_eq_MODOver_of_sign_false _ _ _ _ (by simp)]
    rfl
  omega

#print axioms lower_bound

theorem gate_bound {n r : Nat} {C : B2Circuit} {b : Bool} (h : Realizes n r C b) :
    3 * n ≤ C.gates.length + 11 := by
  have := (complexity_spec n r).lower _ _ h
  have := lower_bound n r
  omega

#print axioms gate_bound

theorem exact_small {n : Nat} (hn : n ≤ 6) (r : Nat) :
    complexity n r = predicted n r := by
  by_cases h : 3 ≤ n
  · rw [complexity_eq_L (by omega), predicted_eq h]
    apply KnuthUpper.L_eq_knuthK_of_KLower h
    rcases show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega with rfl | rfl | rfl | rfl
    · exact KnuthMenu.kLower_three
    · exact KnuthMenu.kLower_four
    · exact KnuthFiveExact.kLower_five
    · exact KnuthSixFinal.kLower_six
  apply complexity_eq_iff.mpr
  apply minimum_iff.mpr
  rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl | rfl | rfl
  · exact KnuthTiny.exact_zero r
  · exact KnuthTiny.exact_one r
  · exact KnuthTiny.exact_two r

#print axioms exact_small

theorem seven_lower (r : Nat) : 15 ≤ complexity 7 r := by
  rw [complexity_eq_L (by omega)]
  exact KnuthSevenCritical.L_7_lower r

#print axioms seven_lower

theorem seven_critical (r : Nat) (h : (7 + r) % 3 = 0) : Minimum 7 r 15 := by
  rw [← complexity_eq_iff, complexity_eq_L (by omega)]
  exact KnuthSevenCritical.L_7_critical r h

#print axioms seven_critical

end KnuthConjecture
