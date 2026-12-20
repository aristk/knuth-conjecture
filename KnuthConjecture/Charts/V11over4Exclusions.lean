import KnuthConjecture.Charts.V11over4Marks

open ValidateWeightedGENormalization (referencesInput)

/-- A coset is closed under adding an element of the span of its directions. -/
theorem coset_xor_span_fl (x0 : Nat → Bool) (D : List (Nat → Bool)) (y w : Nat → Bool)
    (hy : CosetPts x0 D y) (hw : InDirectionSpan D w) : CosetPts x0 D (xorDir y w) := by
  obtain ⟨m1, hm1⟩ := hy
  obtain ⟨m2, hm2⟩ := hw
  obtain ⟨mask, hmask⟩ := spanShift_xor D m1 m2
  refine ⟨mask, ?_⟩
  subst hm1
  subst hm2
  funext i
  have h := congrFun hmask i
  unfold xorDir at h ⊢
  rw [h]
  exact Bool.xor_assoc _ _ _
