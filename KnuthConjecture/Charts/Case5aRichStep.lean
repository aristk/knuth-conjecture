import KnuthConjecture.Charts.WeightedGENormalization

open ValidateWeightedGENormalization

/-- **`runCircuitAux` only depends on the inputs the circuit actually
    reads.** The repo had single-position congruence
    (`runCircuitAux_congr_at`) and `take`-prefix agreement, but not this
    -- and it is what turns "the operand's VALUE is a biased copy of
    `x1`" into "`x1` is referenced". -/
theorem runCircuitAux_congr_of_refs (x y : Nat → Bool) :
    ∀ (c : Circuit), (∀ k, referencesInput c k = true → x k = y k) →
      ∀ prior, runCircuitAux x prior c = runCircuitAux y prior c := by
  intro c
  induction c with
  | nil => intro _ prior; rfl
  | cons gd rest ih =>
    intro hagree prior
    have hsub : ∀ k, referencesInput rest k = true → referencesInput (gd :: rest) k = true := by
      intro k hk
      unfold referencesInput at hk ⊢
      simp only [List.any_cons, Bool.or_eq_true]
      exact Or.inr hk
    have hwire : ∀ (w : Wire), (w = gd.lhs ∨ w = gd.rhs) →
        getWire x prior w = getWire y prior w := by
      intro w hw
      cases w with
      | inp i =>
          have hr : referencesInput (gd :: rest) i = true := by
            unfold referencesInput
            simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq]
            rcases hw with h | h
            · exact Or.inl (Or.inl h.symm)
            · exact Or.inl (Or.inr h.symm)
          simp only [getWire]
          exact hagree i hr
      | gate p => rfl
      | const b => rfl
    simp only [runCircuitAux, hwire gd.lhs (Or.inl rfl), hwire gd.rhs (Or.inr rfl)]
    rw [ih (fun k hk => hagree k (hsub k hk)) _]
