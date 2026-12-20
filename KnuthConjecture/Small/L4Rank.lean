import KnuthConjecture.Foundations.GateEliminationWeakDegree

set_option autoImplicit false
namespace L4Rank

/-- Local copy of `ValidateInvariantRecursionBelow.hasDegLE_of_eq` -- not
    reused via import to avoid pulling in that file's much larger,
    unrelated 23/9-thread dependency chain for a three-line lemma. -/
theorem hasDegLE_of_eq {f g : (Nat → Bool) → Bool} {d : Nat}
    (h : HasDegLE g d) (heq : ∀ x, f x = g x) : HasDegLE f d := by
  obtain ⟨t, hlt, het⟩ := h
  exact ⟨t, hlt, fun x => (heq x).trans (het x)⟩

end L4Rank
