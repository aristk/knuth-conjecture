import KnuthConjecture.Small.L4FormulaUnrollBridge
import KnuthConjecture.Small.L4R3FalseBlockedCore

set_option autoImplicit false
namespace L4Parity
open L4Canonical
open L4FormulaUnrollBridge
open L4ActualGraphCounts
open L4GraphReducedMinimal
open L4SixGateActualSlack
open L4R3Antichain
open L4R3CascadeLength
open L4R3FalseBlockedCore

/-- Under `NoInputAND`, an `andLike` gate cannot have two primary operands. -/
private theorem noInputAND_forbids_primary_primary_and
    (c : Circuit)
    (hno : NoInputAND c)
    {p i j : Nat}
    {a b cc : Bool}
    (hp : p < c.length)
    (hfn :
      (c.getD p GATE_DEFAULT).fn =
        GateFn.andLike a b cc)
    (hL :
      (c.getD p GATE_DEFAULT).lhs =
        Wire.inp i)
    (hR :
      (c.getD p GATE_DEFAULT).rhs =
        Wire.inp j) :
    False := by
  have hall :
      (List.range c.length).all
        (fun k =>
          !(isInputANDGateB
            (c.getD k GATE_DEFAULT))) = true := by
    simpa [NoInputAND, noInputANDB] using hno

  have hpNo :=
    (List.all_eq_true.mp hall) p (by simp [hp])

  have hin :
      isInputANDGateB
        (c.getD p GATE_DEFAULT) = true := by
    unfold isInputANDGateB
    rw [hfn, hL, hR]

  rw [hin] at hpNo
  contradiction

private theorem source4Before_input_or_gate
    {q : Nat} {w : Wire}
    (h : Source4Before q w) :
    (∃ j : Nat, j < 4 ∧ w = Wire.inp j) ∨
    (∃ u : Nat, u < q ∧ w = Wire.gate u) := by
  cases h with
  | inp j hj =>
      exact Or.inl ⟨j, hj, rfl⟩
  | gate u hu =>
      exact Or.inr ⟨u, hu, rfl⟩

/-- A direct AND consumer of `i` must use an earlier gate as its other operand. -/
private theorem directAnd_other_operand_is_gate
    (c : Circuit)
    (hcan : Canonical40 c)
    (hno : NoInputAND c)
    {i m : Nat}
    (hm : IsDirectAndConsumerAt c i m) :
    ∃ u : Nat,
      u < m ∧
      (((c.getD m GATE_DEFAULT).lhs = Wire.inp i ∧
        (c.getD m GATE_DEFAULT).rhs = Wire.gate u) ∨
       ((c.getD m GATE_DEFAULT).rhs = Wire.inp i ∧
        (c.getD m GATE_DEFAULT).lhs = Wire.gate u)) := by
  rcases hm with
    ⟨hmLt, a, b, cc, hmfn, hmSide⟩

  have hred : GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1

  obtain ⟨hsrcL, hsrcR, _hne⟩ :=
    graphReduced4_sources_valid_distinct
      c hcan.1.1 hred hmLt

  rcases hmSide with hL | hR
  · rcases source4Before_input_or_gate hsrcR with
      ⟨j, hj, hRj⟩ | ⟨u, hu, hRu⟩
    · exfalso
      exact
        noInputAND_forbids_primary_primary_and
          c hno hmLt hmfn hL hRj
    · exact
        ⟨u, hu,
          Or.inl ⟨hL, hRu⟩⟩
  · rcases source4Before_input_or_gate hsrcL with
      ⟨j, hj, hLj⟩ | ⟨u, hu, hLu⟩
    · exfalso
      exact
        noInputAND_forbids_primary_primary_and
          c hno hmLt hmfn hLj hR
    · exact
        ⟨u, hu,
          Or.inr ⟨hR, hLu⟩⟩

/-- Every internal gate in a canonical six-gate circuit has outdegree 1 or 2. -/
private theorem canonical40_internal_gate_degree_one_or_two
    (c : Circuit)
    (hcan : Canonical40 c)
    {u : Nat}
    (huInternal : u + 1 < c.length) :
    gateOutDeg c u = 1 ∨
    gateOutDeg c u = 2 := by
  have hred : GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1

  have hpos :
      0 < gateOutDeg c u :=
    hred.gates_live u huInternal

  have hle :
      gateOutDeg c u ≤ 2 :=
    sixGate_gateOutDeg_le_two
      0 (by omega) c hcan.1
      (by omega)

  omega

/-- A branching internal gate is XOR because `BAActual = 0`. -/
private theorem canonical40_branching_internal_is_xor
    (c : Circuit)
    (hcan : Canonical40 c)
    {u : Nat}
    (hu : u < c.length)
    (hdeg : gateOutDeg c u = 2) :
    ∃ bias : Bool,
      (c.getD u GATE_DEFAULT).fn =
        GateFn.xorLike bias := by
  have hBA :
      BAActual c = 0 :=
    (canonical40_actual_zero_slack
      c hcan).1

  cases hfn :
      (c.getD u GATE_DEFAULT).fn with
  | xorLike bias =>
      exact ⟨bias, rfl⟩
  | andLike a b cc =>
      have hlt :
          gateOutDeg c u < 2 :=
        BAActual_zero_forbids_branching_and
          c hBA hu hfn
      omega

/--
STEP 5 structural reduction.

For the direct AND `M` of a mixed primary input, the other operand is an
earlier gate `U`.  It is either branching (outdegree two, hence XOR) or
private (outdegree one), leaving only the private-source deletion gap.
-/
theorem canonical40_mixed_other_operand_split
    (c : Circuit)
    (hcan : Canonical40 c)
    (hno : NoInputAND c)
    {i m : Nat}
    (_hi : i < 4)
    (hm : IsDirectAndConsumerAt c i m) :
    ∃ u : Nat,
      u < m ∧
      (((c.getD m GATE_DEFAULT).lhs = Wire.inp i ∧
        (c.getD m GATE_DEFAULT).rhs = Wire.gate u) ∨
       ((c.getD m GATE_DEFAULT).rhs = Wire.inp i ∧
        (c.getD m GATE_DEFAULT).lhs = Wire.gate u)) ∧
      ((gateOutDeg c u = 2 ∧
        ∃ bias : Bool,
          (c.getD u GATE_DEFAULT).fn =
            GateFn.xorLike bias) ∨
       gateOutDeg c u = 1) := by
  obtain ⟨u, hum, hshape⟩ :=
    directAnd_other_operand_is_gate
      c hcan hno hm

  have hmLt : m < c.length := hm.1

  have huInternal :
      u + 1 < c.length := by omega

  have huLt : u < c.length := by omega

  rcases
      canonical40_internal_gate_degree_one_or_two
        c hcan huInternal with hu1 | hu2
  · exact
      ⟨u, hum, hshape,
        Or.inr hu1⟩
  · obtain ⟨bias, hfn⟩ :=
      canonical40_branching_internal_is_xor
        c hcan huLt hu2
    exact
      ⟨u, hum, hshape,
        Or.inl ⟨hu2, bias, hfn⟩⟩

end L4Parity
