import KnuthConjecture.Small.L4FormulaFanoutOneObstruction
import KnuthConjecture.Small.L4R4PrimaryExtraction

set_option autoImplicit false
namespace L4R4PrimaryExtractionPartial
open L4Canonical
open L4Parity
open L4R4PrimaryTree
open L4ActualGraphCounts
open L4GraphReducedMinimal

/-- Counting forces at least two distinct primary inputs to have out-degree one. -/
theorem canonical40_has_two_degree_one_inputs
    (c : Circuit) (hcan : L4Canonical.Canonical40 c) :
    ∃ i j : Nat,
      i < 4 ∧ j < 4 ∧ i ≠ j ∧
      inpOutDeg c i = 1 ∧ inpOutDeg c j = 1 := by
  have hlen : c.length = 6 := hcan.1.2.2
  have hwf : WFFrom 0 c := hcan.1.1
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨k, a, hk, hfn, hk2⟩ :=
    L4FormulaFanoutOneObstruction.canonical40_has_branching_xor c hcan
  have hi0 : 0 < inpOutDeg c 0 := hred.inputs_live 0 (by omega)
  have hi1 : 0 < inpOutDeg c 1 := hred.inputs_live 1 (by omega)
  have hi2 : 0 < inpOutDeg c 2 := hred.inputs_live 2 (by omega)
  have hi3 : 0 < inpOutDeg c 3 := hred.inputs_live 3 (by omega)
  have hu0 : inpOutDeg c 0 ≤ 2 :=
    L4SixGateActualSlack.canonical40_inputOutDeg_le_two c hcan (by omega)
  have hu1 : inpOutDeg c 1 ≤ 2 :=
    L4SixGateActualSlack.canonical40_inputOutDeg_le_two c hcan (by omega)
  have hu2 : inpOutDeg c 2 ≤ 2 :=
    L4SixGateActualSlack.canonical40_inputOutDeg_le_two c hcan (by omega)
  have hu3 : inpOutDeg c 3 ≤ 2 :=
    L4SixGateActualSlack.canonical40_inputOutDeg_le_two c hcan (by omega)
  have hg0 : 0 < gateOutDeg c 0 := hred.gates_live 0 (by omega)
  have hg1 : 0 < gateOutDeg c 1 := hred.gates_live 1 (by omega)
  have hg2 : 0 < gateOutDeg c 2 := hred.gates_live 2 (by omega)
  have hg3 : 0 < gateOutDeg c 3 := hred.gates_live 3 (by omega)
  have hg4 : 0 < gateOutDeg c 4 := hred.gates_live 4 (by omega)
  have hg5 : gateOutDeg c 5 = 0 := by
    simpa [hlen] using gateOutDeg_last_eq_zero c hwf
  have htot : (activeDegrees 4 c).sum = 12 := by
    calc
      (activeDegrees 4 c).sum =
          ((sourceWires 4 c).map (wireOutDeg c)).sum :=
        (source_degree_sum_eq_active_degree_sum 4 c).symm
      _ = ((List.range c.length).map (sourceReadCount 4 c)).sum :=
        source_degree_sum_eq_read_count_sum 4 c
      _ = 2 * c.length := read_count_sum_eq_two_mul_length 4 c hred
      _ = 12 := by omega
  have hinputs : inputDegrees 4 c =
      [inpOutDeg c 0, inpOutDeg c 1,
       inpOutDeg c 2, inpOutDeg c 3] := by rfl
  have hgates : gateDegrees c =
      [gateOutDeg c 0, gateOutDeg c 1, gateOutDeg c 2,
       gateOutDeg c 3, gateOutDeg c 4, gateOutDeg c 5] := by
    unfold gateDegrees
    rw [hlen]
    rfl
  rw [show activeDegrees 4 c =
      inputDegrees 4 c ++ gateDegrees c from rfl,
    hinputs, hgates] at htot
  simp only [List.sum_append, List.sum_cons, List.sum_nil] at htot
  have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have hisum :
      inpOutDeg c 0 + inpOutDeg c 1 +
        inpOutDeg c 2 + inpOutDeg c 3 ≤ 6 := by
    rcases hkcases with h | h | h | h | h
    · subst k; omega
    · subst k; omega
    · subst k; omega
    · subst k; omega
    · subst k; omega
  have hpair :
      (inpOutDeg c 0 = 1 ∧ inpOutDeg c 1 = 1) ∨
      (inpOutDeg c 0 = 1 ∧ inpOutDeg c 2 = 1) ∨
      (inpOutDeg c 0 = 1 ∧ inpOutDeg c 3 = 1) ∨
      (inpOutDeg c 1 = 1 ∧ inpOutDeg c 2 = 1) ∨
      (inpOutDeg c 1 = 1 ∧ inpOutDeg c 3 = 1) ∨
      (inpOutDeg c 2 = 1 ∧ inpOutDeg c 3 = 1) := by omega
  rcases hpair with h | h | h | h | h | h
  · exact ⟨0, 1, by omega, by omega, by omega, h.1, h.2⟩
  · exact ⟨0, 2, by omega, by omega, by omega, h.1, h.2⟩
  · exact ⟨0, 3, by omega, by omega, by omega, h.1, h.2⟩
  · exact ⟨1, 2, by omega, by omega, by omega, h.1, h.2⟩
  · exact ⟨1, 3, by omega, by omega, by omega, h.1, h.2⟩
  · exact ⟨2, 3, by omega, by omega, by omega, h.1, h.2⟩

end L4R4PrimaryExtractionPartial
