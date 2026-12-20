import KnuthConjecture.Charts.AffineChart

open ValidateWeightedGENormalization

/-- A small list-cardinality lemma kept local to the chart development:
    a nodup list contained in another list cannot be longer. -/
theorem chartList_length_le_of_nodup_subset :
    ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
  intro A
  induction A with
  | nil => intro B _ _; simp
  | cons x rest ih =>
      intro B hnd hsub
      rw [List.nodup_cons] at hnd
      have hxB : x ∈ B := hsub x List.mem_cons_self
      have hrest : ∀ y ∈ rest, y ∈ B.erase x := by
        intro y hy
        have hyx : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
        exact (List.mem_erase_of_ne hyx).mpr
          (hsub y (List.mem_cons_of_mem x hy))
      have hle := ih (B.erase x) hnd.2 hrest
      have hlen := List.length_erase_of_mem hxB
      have hpos : 0 < B.length := List.length_pos_of_mem hxB
      simp only [List.length_cons]
      omega
