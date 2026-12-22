import KnuthConjecture.Foundations.CircuitRelabel

/-- Transposition of two indices. -/
def swapIdx (a b : Nat) : Nat → Nat :=
  fun m => if m = a then b else if m = b then a else m

theorem swapIdx_self (a b : Nat) : swapIdx a b a = b := by simp [swapIdx]

theorem swapIdx_other (a b : Nat) : swapIdx a b b = a := by
  unfold swapIdx
  by_cases h : b = a
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h, ite_eq_left rfl]
