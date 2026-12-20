import KnuthConjecture.Charts.InvariantRecursionBelow
import KnuthConjecture.Foundations.GateEliminationMOD3Degree

/-- **`Acount ≥ deg - 1`, for `MOD 3 r n` at a top-coefficient residue.**
    Any well-formed circuit computing `MOD 3 r n` on the full space has
    at least `n - 1` nonlinear gates.  General in `n`; the `TR r n = true`
    side condition is what `not_hasDegLE_MOD3_full` needs, and it is
    `decide`-able at any concrete `n`. -/
theorem Acount_ge_of_computes_MOD3 (c : Circuit) (hwf : WFFrom 0 c) (n r : Nat)
    (hn : 0 < n) (htop : TR r n = true)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x) :
    n - 1 ≤ Acount c := by
  apply Classical.byContradiction
  intro hlt
  have hle : Acount c + 1 ≤ n - 1 := by omega
  have hdeg : HasDegLE (circuitOutput c) (Acount c + 1) :=
    circuitOutput_degLE (Acount c) c rfl hwf
  have hdeg' : HasDegLE (MOD 3 r n) (Acount c + 1) :=
    hasDegLE_of_eq hdeg (fun x => (hcomp x).symm)
  exact not_hasDegLE_MOD3_full r n hn htop (hasDegLE_mono hdeg' hle)
