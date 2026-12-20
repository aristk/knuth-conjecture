import KnuthConjecture.Small.L4R4PrimaryExtractionPartial

set_option autoImplicit false
namespace L4R4PrimaryTreeExistencePartial
open L4Canonical
open L4Parity
open L4R4PrimaryTree
open L4ActualGraphCounts
open L4FormulaUnrollBridge

/-- Choose the earliest internal branching XOR. Every earlier XOR is
    private, independently of any assumptions about AND gates. -/
theorem canonical40_has_first_branching_xor
    (c : Circuit)
    (hcan : L4Canonical.Canonical40 c) :
    ∃ root : Nat, ∃ bias : Bool,
      root + 1 < c.length ∧
      (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias ∧
      gateOutDeg c root = 2 ∧
      (∀ k : Nat, ∀ a : Bool, k < root →
        (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
        gateOutDeg c k = 1) := by
  obtain ⟨w, a, hw, hfnw, hdegw⟩ :=
    L4FormulaFanoutOneObstruction.canonical40_has_branching_xor c hcan
  let P : Nat → Prop := fun k =>
    k + 1 < c.length ∧
      ∃ b : Bool,
        (c.getD k GATE_DEFAULT).fn = GateFn.xorLike b ∧
        gateOutDeg c k = 2
  obtain ⟨root, hP, hminimal⟩ :=
    L4Canonical.exists_min_of_witness P w
      ⟨hw, ⟨a, hfnw, hdegw⟩⟩
  obtain ⟨hroot, bias, hfnroot, hdegroot⟩ := hP
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hzero :=
    L4SixGateActualSlack.canonical40_actual_zero_slack c hcan
  refine ⟨root, bias, hroot, hfnroot, hdegroot, ?_⟩
  intro k b hk hfn
  have hkInternal : k + 1 < c.length := by omega
  have hpos : 0 < gateOutDeg c k :=
    hred.gates_live k hkInternal
  have hle : gateOutDeg c k ≤ 2 :=
    L4SixGateActualSlack.gateOutDeg_le_two_of_QActual_zero
      4 c hzero.2.1 (by omega)
  have hne : gateOutDeg c k ≠ 2 := by
    intro heq
    have hroot_le_k : root ≤ k :=
      hminimal k ⟨hkInternal, ⟨b, hfn, heq⟩⟩
    omega
  omega

end L4R4PrimaryTreeExistencePartial
