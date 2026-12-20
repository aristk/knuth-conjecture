import KnuthConjecture.Charts.RichCosetEntry

open ValidateWeightedGENormalization

theorem GMOD3_congr_on (sign : Nat → Bool) (r : Nat) (S : List Nat) (x y : Nat → Bool)
    (h : ∀ i ∈ S, x i = y i) : GMOD3 sign r S x = GMOD3 sign r S y := by
  have hsum : wsumOver sign S x = wsumOver sign S y := by
    unfold wsumOver
    congr 1
    exact List.map_congr_left (fun i hi => by simp only [wcontrib, h i hi])
  unfold GMOD3
  rw [hsum]
