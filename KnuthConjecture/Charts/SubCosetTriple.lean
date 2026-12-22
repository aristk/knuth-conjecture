import KnuthConjecture.Charts.SubCoset

open ValidateWeightedGENormalization

/-- **`spanShift` over unit directions is pointwise selection.** With one
    mask bit per free coordinate, the span element is exactly the
    selected set's indicator -- `false` outside `F`, and the bit itself
    inside. -/
theorem spanShift_unitDirs_map : ∀ (F : List Nat), F.Nodup → ∀ (g : Nat → Bool) (t : Nat),
    spanShift (unitDirs F) (F.map g) t = if t ∈ F then g t else false
  | [], _, _, _ => by simp [unitDirs, spanShift]
  | a :: rest, hnd, g, t => by
    obtain ⟨hna, hndr⟩ := List.nodup_cons.mp hnd
    have ih := spanShift_unitDirs_map rest hndr g
    show (if g a then xor (unitDir a t) (spanShift (unitDirs rest) (rest.map g) t)
          else spanShift (unitDirs rest) (rest.map g) t) = _
    by_cases hta : t = a
    · subst hta
      rw [ih t, ite_eq_right hna, unitDir_self]
      simp
    · rw [ih t, unitDir_ne a t (fun h => hta h.symm)]
      have hmem : (t ∈ a :: rest) = (t ∈ rest) := by
        simp only [List.mem_cons, eq_iff_iff]
        exact ⟨fun h => h.elim (fun he => absurd he hta) id, Or.inr⟩
      by_cases htr : t ∈ rest <;> simp [hmem, htr]
