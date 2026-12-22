import KnuthConjecture.Foundations.GateEliminationBasic
import KnuthConjecture.Foundations.ModInSkn

namespace L3

theorem mod3_3_hindep (r : Nat) :
    ∀ x y : Nat → Bool,
      (∀ k ∈ ([0, 1, 2] : List Nat), x k = y k) →
        MOD 3 r 3 x = MOD 3 r 3 y := by
  intro x y h
  unfold MOD popcountBelow
  apply decide_eq_decide.mpr
  rw [List.countP_congr]
  intro k hk
  rw [h k hk]

end L3
