import KnuthConjecture.Small.L4SixGateActualSlack
import KnuthConjecture.Small.MOD40FormulaObstructionDraft

set_option autoImplicit false
namespace L4FormulaFanoutOneObstruction
open L4ActualGraphCounts
open L4Canonical
open L4FormulaUnrollBridge

private theorem canonical40_input_degree_sum_eq_seven
    (c : Circuit)
    (hcan : L4Canonical.Canonical40 c)
    (hred : GraphReduced 4 c)
    (hgate :
      ∀ k, k + 1 < c.length → gateOutDeg c k = 1) :
    inpOutDeg c 0 + inpOutDeg c 1 +
      inpOutDeg c 2 + inpOutDeg c 3 = 7 := by
  have hlen : c.length = 6 := hcan.1.2.2
  have hwf : WFFrom 0 c := hcan.1.1
  have hsum : (activeDegrees 4 c).sum = 2 * c.length := by
    calc
      (activeDegrees 4 c).sum =
          ((sourceWires 4 c).map (wireOutDeg c)).sum :=
        (source_degree_sum_eq_active_degree_sum 4 c).symm
      _ = ((List.range c.length).map
            (sourceReadCount 4 c)).sum :=
        source_degree_sum_eq_read_count_sum 4 c
      _ = 2 * c.length :=
        read_count_sum_eq_two_mul_length 4 c hred
  have hsum12 : (activeDegrees 4 c).sum = 12 := by omega
  have hg0 : gateOutDeg c 0 = 1 := hgate 0 (by omega)
  have hg1 : gateOutDeg c 1 = 1 := hgate 1 (by omega)
  have hg2 : gateOutDeg c 2 = 1 := hgate 2 (by omega)
  have hg3 : gateOutDeg c 3 = 1 := hgate 3 (by omega)
  have hg4 : gateOutDeg c 4 = 1 := hgate 4 (by omega)
  have hg5 : gateOutDeg c 5 = 0 := by
    simpa [hlen] using gateOutDeg_last_eq_zero c hwf
  have hinputs :
      inputDegrees 4 c =
        [inpOutDeg c 0, inpOutDeg c 1,
         inpOutDeg c 2, inpOutDeg c 3] := by rfl
  have hgates :
      gateDegrees c =
        [gateOutDeg c 0, gateOutDeg c 1, gateOutDeg c 2,
         gateOutDeg c 3, gateOutDeg c 4, gateOutDeg c 5] := by
    unfold gateDegrees
    rw [hlen]
    rfl
  rw [show activeDegrees 4 c =
      inputDegrees 4 c ++ gateDegrees c from rfl,
    hinputs, hgates] at hsum12
  simp only [List.sum_append, List.sum_cons, List.sum_nil] at hsum12
  omega

/-- Every canonical six-gate MOD-3 circuit has a branching internal XOR. -/
theorem canonical40_has_branching_xor
    (c : Circuit)
    (hcan : L4Canonical.Canonical40 c) :
    ∃ k : Nat, ∃ a : Bool,
      k + 1 < c.length ∧
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a ∧
      gateOutDeg c k = 2 := by
  have hwf : WFFrom 0 c := hcan.1.1
  have hlen : c.length = 6 := hcan.1.2.2
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hzero :=
    L4SixGateActualSlack.canonical40_actual_zero_slack c hcan
  apply Classical.byContradiction
  intro hno
  have hgate :
      ∀ k, k + 1 < c.length → gateOutDeg c k = 1 := by
    intro k hk
    have hpos : 0 < gateOutDeg c k :=
      hred.gates_live k hk
    have hle : gateOutDeg c k ≤ 2 :=
      L4SixGateActualSlack.gateOutDeg_le_two_of_QActual_zero
        4 c hzero.2.1 (by omega)
    cases hfn : (c.getD k GATE_DEFAULT).fn with
    | xorLike a =>
        have hne : gateOutDeg c k ≠ 2 := by
          intro heq
          exact hno ⟨k, a, hk, hfn, heq⟩
        omega
    | andLike a b cc =>
        have hlt : gateOutDeg c k < 2 :=
          L4SixGateActualSlack.BAActual_zero_forbids_branching_and
            c hzero.1 (by omega) hfn
        omega
  obtain ⟨F, hFsem, hFleaf⟩ :=
    L4FormulaUnrollBridge.formula_of_six_gate_fanout_one
      c hwf hred hlen hgate
  have size : F.leafSize = 7 := by
    rw [MOD40FormulaObstructionDraft.leafSize_eq_four_counts]
    simp only [hFleaf]
    exact canonical40_input_degree_sum_eq_seven c hcan hred hgate
  have hsem :
      ∀ x : Fin 4 → Bool,
        BFormula.eval F x = MOD 3 0 4 (lift4 x) := by
    intro x
    calc
      BFormula.eval F x = circuitOutput c (lift4 x) := hFsem x
      _ = MOD 3 0 4 (lift4 x) := hcan.1.2.1 (lift4 x)
  exact MOD40FormulaObstructionDraft.MOD40_seven_leaf_formula_impossible
    F (Nat.le_of_eq size) hsem

end L4FormulaFanoutOneObstruction
