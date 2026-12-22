import KnuthConjecture.Small.KnuthOutputGuard

set_option autoImplicit false
namespace KnuthOnceAnd
open KnuthMenu KnuthMenuLemmas L4GraphReducedMinimal L4ActualGraphCounts
open KnuthOutputGuard L4R4ConeANDResidualClosed R1Star
open L4R3ReplaceGateAt

/-- Every coordinate two-flat meets every residue class modulo three. -/
theorem MOD3_two_flat_nonzero (n r s v : Nat) (hs : s < n) (hv : v < n)
    (hsv : s ≠ v) (x : Nat → Bool) :
    ∃ b d : Bool, MOD 3 r n (upd (upd x v d) s b) = true := by
  have h0 := popcountBelow_upd_lt n s hs false (upd x v false)
  have h1 := popcountBelow_upd_lt n s hs true (upd x v false)
  have hv0 := popcountBelow_upd_lt n v hv false x
  have hv1 := popcountBelow_upd_lt n v hv true x
  have h2 := popcountBelow_upd_lt n s hs true (upd x v true)
  rw [show (upd x v false) s = x s by simp [upd, hsv]] at h0 h1
  rw [show (upd x v true) s = x s by simp [upd, hsv]] at h2
  simp only [Bool.false_eq_true, ite_false, ite_true] at h0 h1 h2 hv0 hv1
  apply Classical.byContradiction
  intro hn
  have no (b d : Bool) : MOD 3 r n (upd (upd x v d) s b) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    exact hn ⟨b, d, hh⟩
  have n0 := no false false
  have n1 := no true false
  have n2 := no true true
  simp only [MOD, decide_eq_false_iff_not] at n0 n1 n2
  omega

end KnuthOnceAnd
