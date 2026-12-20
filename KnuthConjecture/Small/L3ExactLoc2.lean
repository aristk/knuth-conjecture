import KnuthConjecture.Small.L3Loc2

theorem runB2Aux_append (x : Nat → Bool) :
    ∀ (gs hs : List B2Gate) (pr : List Bool),
      runB2Aux x pr (gs ++ hs)
        = runB2Aux x pr gs ++ runB2Aux x (pr ++ runB2Aux x pr gs) hs
  | [], hs, pr => by simp [runB2Aux]
  | g :: gs, hs, pr => by
      show g.eval x pr :: runB2Aux x (pr ++ [g.eval x pr]) (gs ++ hs)
        = (g.eval x pr :: runB2Aux x (pr ++ [g.eval x pr]) gs) ++ _
      rw [runB2Aux_append x gs hs (pr ++ [g.eval x pr]), List.append_assoc]
      rfl
