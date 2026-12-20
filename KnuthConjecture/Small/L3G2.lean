import KnuthConjecture.Small.L3B2

/-- `MOD` only sees the residue mod `m`, so a bound proved for
    `r = 0, 1, 2` covers every `r`. -/
theorem MOD_mod_residue (m r n : Nat) (x : Nat → Bool) :
    MOD m r n x = MOD m (r % m) n x := by
  simp [MOD]
