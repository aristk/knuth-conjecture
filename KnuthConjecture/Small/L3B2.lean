import KnuthConjecture.Charts.Size23by9B2
import KnuthConjecture.Small.L3Bridge

/-- Every `B2Circuit` computing `f` reduces to a `WFFrom` circuit of no
    greater length computing the same `f` -- provided `f` is neither a
    constant nor a coordinate, which is what rules out the two degenerate
    output wires.  Stated for an arbitrary `f` and an arbitrary number of
    inputs: nothing here is specific to `n = 3`. -/
theorem exists_wf_le_of_b2 {f : (Nat → Bool) → Bool} (C : B2Circuit)
    (hwf : C.WF) (hcomp : ∀ x, C.output x = f x)
    (hconst : ∀ b : Bool, ∃ x, f x ≠ b)
    (hproj : ∀ i : Nat, ∃ x, f x ≠ x i) :
    ∃ c : Circuit, WFFrom 0 c ∧ c.length ≤ C.gates.length ∧
      ∀ x, circuitOutput c x = f x := by
  obtain ⟨hgates, hout⟩ := hwf
  cases hC : C.out with
  | gate j =>
      rw [hC] at hout
      have hj : j < C.gates.length := by simpa [wireRefOk] using hout
      refine ⟨(C.gates.take (j + 1)).map embedGate,
        WFFrom_embed 0 _ (B2WFFrom_take (j + 1) 0 C.gates hgates), ?_, ?_⟩
      · simp only [List.length_map, List.length_take]
        omega
      · intro x
        have hx := hcomp x
        unfold B2Circuit.output at hx
        rw [hC] at hx
        unfold circuitOutput
        rw [runCircuitAux_embed, runB2Aux_take,
          getLastD_take_succ _ j (by rw [runB2Aux_length]; exact hj)]
        exact hx
  | inp i =>
      exfalso
      obtain ⟨x, hx⟩ := hproj i
      have h := hcomp x
      unfold B2Circuit.output at h
      rw [hC] at h
      exact hx h.symm
  | const b =>
      exfalso
      obtain ⟨x, hx⟩ := hconst b
      have h := hcomp x
      unfold B2Circuit.output at h
      rw [hC] at h
      exact hx h.symm
