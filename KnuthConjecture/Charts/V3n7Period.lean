import KnuthConjecture.Charts.V14over5Linear

set_option autoImplicit false

theorem indep_swap37 (n : Nat) (X Y : List (List Bool)) (hX : ∀ b ∈ X, b.length = n)
    (hY : ∀ b ∈ Y, b.length = n) (hI : Indep145 n (X ++ Y)) : Indep145 n (Y ++ X) := by
  intro w hw hc
  have hwl : w.length = (Y ++ X).length := mem_allMasks_iff145.mp hw
  rw [List.length_append] at hwl
  have hy' : (w.take Y.length).length = Y.length := by simp; omega
  have hx' : (w.drop Y.length).length = X.length := by simp; omega
  have hw' : w = w.take Y.length ++ w.drop Y.length := (List.take_append_drop _ _).symm
  rw [hw', comb_append145 n Y X hX _ _ hy'] at hc
  have hc2 : comb145 n (X ++ Y) (w.drop Y.length ++ w.take Y.length) = zerosM145 n := by
    rw [comb_append145 n X Y hY _ _ hx', xorM_comm145]
    exact hc
  have hmem : w.drop Y.length ++ w.take Y.length ∈ allMasks (X ++ Y).length := by
    rw [mem_allMasks_iff145, List.length_append, List.length_append, hy', hx']
  have hz := hI _ hmem hc2
  unfold zerosM145 at hz ⊢
  rw [List.eq_replicate_iff] at hz ⊢
  refine ⟨by rw [List.length_append, hwl], fun b hb => ?_⟩
  apply hz.2 b
  rw [hw'] at hb
  rw [List.mem_append] at hb ⊢
  exact hb.symm
