import KnuthConjecture.Charts.NormalizerBelow
import KnuthConjecture.Foundations.GateEliminationDegreeBound

open ValidateWeightedGENormalization

/-- The output value is the last position's own entry. -/
theorem circuitOutput_eq_getD_last (c : Circuit) (hne : c ≠ []) (x : Nat → Bool) :
    circuitOutput c x = (runCircuitAux x [] c).getD (c.length - 1) false := by
  have hl := runCircuitAux_length x [] c
  have hrne : runCircuitAux x [] c ≠ [] := by
    intro hcon
    rw [hcon] at hl
    exact hne (List.eq_nil_of_length_eq_zero hl.symm)
  unfold circuitOutput
  rw [getLastD_eq_getD_last _ false hrne, hl]

theorem hasDegLE_of_eq {f g : (Nat → Bool) → Bool} {d : Nat}
    (h : HasDegLE g d) (heq : ∀ x, f x = g x) : HasDegLE f d := by
  obtain ⟨t, hlt, het⟩ := h
  exact ⟨t, hlt, fun x => (heq x).trans (het x)⟩
