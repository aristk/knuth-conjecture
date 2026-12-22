import KnuthConjecture.Network.FourInputs
import KnuthConjecture.Network.SignBasis

set_option autoImplicit false

/-! # The sum on a quadruple

Three bits are read, and their parity gives the fourth up to phase.
Opposite signs cancel in pairs. A negative product leaves twice
the majority sign. A positive product gives zero unless all signs
coincide.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet.Restriction

def fourth (d i j q : Bool) : Bool := xor d (xor i (xor j q))

def fourSum (d i j q : Bool) : Int :=
  signZ (fourth d i j q) + (signZ i + (signZ j + signZ q))

theorem signZ_not (x : Bool) : signZ (!x) = -signZ x := by
  cases x <;> rfl

theorem fourth.neg (a b c d : Bool) (eq : xor b c = xor a (!d)) : a = fourth true b c d := by
  rw [fourth, ← Bool.xor_assoc b c d, eq]
  simp

theorem fourth.shift (a b c d e f g : Bool) :
    xor (fourth true (xor a e) (xor b f) (xor c g)) d =
      fourth (!(xor d (xor e (xor f g)))) a b c := by
  simp only [fourth, Bool.true_xor, Bool.not_xor]
  simp only [Bool.xor_comm, Bool.xor_left_comm]

theorem fourSum.major (a b c : Bool) :
    fourSum true a b c = 2 * signZ (KnuthChart.major a b c) := by
  by_cases h : a = b
  · subst b
    have hm : KnuthChart.major a a c = a := by cases a <;> simp [KnuthChart.major]
    have he : fourth true a a c = !c := by simp [fourth]
    rw [fourSum, hm, he, signZ_not]
    omega
  rw [Bool.eq_not_of_ne h]
  have hm : KnuthChart.major (!b) b c = c := by cases b <;> simp [KnuthChart.major]
  have he : fourth true (!b) b c = c := by simp [fourth]
  rw [fourSum, hm, he, signZ_not]
  omega

theorem fourSum.positive (a b c : Bool) :
    fourSum false a b c = if agree3 a b c then 4 * signZ a else 0 := by
  by_cases h : a = b
  · subst b
    have he : fourth false a a c = c := by simp [fourth]
    rw [fourSum, he]
    by_cases k : a = c
    · subst c
      simp [agree3]
      omega
    rw [Bool.eq_not_of_ne k, signZ_not]
    have hn : agree3 (!c) (!c) c = false := by cases c <;> rfl
    rw [hn]
    simp
    omega
  have hn : agree3 a b c = false := Bool.eq_false_iff.mpr (by simp [agree3, h])
  rw [hn, Bool.eq_not_of_ne h]
  have he : fourth false (!b) b c = !c := by simp [fourth]
  rw [fourSum, he, signZ_not, signZ_not]
  simp
  omega

theorem fourSum.flip (p d i j q : Bool) : fourSum d (xor p i) (xor p j) (xor p q) =
    signZ p * fourSum d i j q := by
  have eq : fourth d (xor p i) (xor p j) (xor p q) = xor p (fourth d i j q) := by
    simp [fourth, Bool.xor_left_comm, Bool.xor_comm]
  simp only [fourSum, eq, signZ_xor, Int.mul_add]

theorem fourSum.mod_eq (d a b c x y z : Bool)
    (e : fourSum d a b c % 3 = fourSum d x y z % 3) : fourSum d a b c = fourSum d x y z := by
  have vals (i j k : Bool) :
      ∃ t : Int, -1 ≤ t ∧ t ≤ 1 ∧ fourSum d i j k = (if d then 2 else 4) * t := by
    have h := signZ_pm i
    cases d
    · rw [fourSum.positive]
      split
      · exact ⟨_, by omega, by omega, rfl⟩
      exact ⟨0, by decide, by decide, rfl⟩
    rw [fourSum.major]
    have := signZ_pm (KnuthChart.major i j k)
    exact ⟨_, by omega, by omega, rfl⟩
  obtain ⟨s, _, _, hs⟩ := vals a b c
  obtain ⟨t, _, _, ht⟩ := vals x y z
  cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hs ht <;> omega

end KnuthChart
