import KnuthConjecture.Foundations.GateEliminationClassify

open ValidateWeightedGENormalization

/-- Every gate of `c` reads only inputs of the universe `{0,…,n-1}` --
    what makes `classify c n`'s counting universe an actual bound. -/
def InputsInUniverse (c : Circuit) (n : Nat) : Prop :=
  ∀ q, q < c.length → ∀ k, refsInpB (c.getD q GATE_DEFAULT) k = true → k < n
