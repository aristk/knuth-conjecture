import KnuthConjecture.Small.L4R1Complete

set_option autoImplicit false
namespace L4SixGateActualSlack
open L4ActualGraphCounts
open L4GraphReducedMinimal
open L4MODGraphProfile
open L4Canonical

def SixGateMOD3_4
    (r : Nat) (c : Circuit) : Prop :=
  WFFrom 0 c ∧
  (∀ x : Nat → Bool,
    circuitOutput c x = MOD 3 r 4 x) ∧
  c.length = 6

theorem lengthMinimalFor_of_sixGateMOD3_4
    (r : Nat)
    (hr : r < 3)
    (c : Circuit)
    (h : SixGateMOD3_4 r c) :
    LengthMinimalFor (MOD 3 r 4) c := by
  refine
    { wf := h.1
      computes := h.2.1
      minimal := ?_ }
  intro d hwfD hcompD
  have h6 :
      6 ≤ d.length :=
    L4R1Complete.MOD3_4_gate_lower_bound
      r hr d hwfD hcompD
  rw [h.2.2]
  exact h6

theorem graphReduced_of_sixGateMOD3_4
    (r : Nat)
    (hr : r < 3)
    (c : Circuit)
    (h : SixGateMOD3_4 r c) :
    GraphReduced 4 c := by
  exact
    graphReduced_of_lengthMinimal_MOD3_4
      r hr c
      (lengthMinimalFor_of_sixGateMOD3_4
        r hr c h)

theorem sixGate_actual_identity
    (r : Nat)
    (hr : r < 3)
    (c : Circuit)
    (h : SixGateMOD3_4 r c) :
    c.length =
      6 +
        BAActual c +
        QActual 4 c +
        L4Parity.q c := by
  let hmin :
      LengthMinimalFor (MOD 3 r 4) c :=
    lengthMinimalFor_of_sixGateMOD3_4
      r hr c h
  have hred :
      GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4
      r hr c h
  have hR1 :
      d1N 4 c ≤ L4Parity.BX c + 1 := by
    have hq :=
      L4R1Complete.r1_degree_one_branching_MOD3_4
        r hr c hmin
    simpa [d1N, L4Parity.d1] using hq
  have hid :=
    actual_g4_edge_identity
      4 c (by omega) h.1 hred hR1
  simpa [qN_eq_four] using hid

theorem sixGate_actual_zero_slack
    (r : Nat)
    (hr : r < 3)
    (c : Circuit)
    (h : SixGateMOD3_4 r c) :
    BAActual c = 0 ∧
    QActual 4 c = 0 ∧
    L4Parity.q c = 0 := by
  have hid :=
    sixGate_actual_identity r hr c h
  rw [h.2.2] at hid
  omega

theorem excessSum_zero_member_le_two
    (ds : List Nat)
    (hzero : excessSum ds = 0)
    {d : Nat}
    (hd : d ∈ ds) :
    d ≤ 2 := by
  induction ds with
  | nil =>
      simp at hd
  | cons a rest ih =>
      have hz :
          a - 2 + excessSum rest = 0 := by
        simpa [excessSum] using hzero
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · omega
      · have hrest : excessSum rest = 0 := by omega
        exact ih hrest hd

theorem input_degree_mem_activeDegrees
    (n : Nat) (c : Circuit)
    {i : Nat}
    (hi : i < n) :
    inpOutDeg c i ∈ activeDegrees n c := by
  exact List.mem_append_left _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem gate_degree_mem_activeDegrees
    (n : Nat) (c : Circuit)
    {p : Nat}
    (hp : p < c.length) :
    gateOutDeg c p ∈ activeDegrees n c := by
  exact List.mem_append_right _
    (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)

theorem inputOutDeg_le_two_of_QActual_zero
    (n : Nat) (c : Circuit)
    (hQ : QActual n c = 0)
    {i : Nat}
    (hi : i < n) :
    inpOutDeg c i ≤ 2 := by
  unfold QActual at hQ
  exact
    excessSum_zero_member_le_two
      (activeDegrees n c)
      hQ
      (input_degree_mem_activeDegrees
        n c hi)

theorem gateOutDeg_le_two_of_QActual_zero
    (n : Nat) (c : Circuit)
    (hQ : QActual n c = 0)
    {p : Nat}
    (hp : p < c.length) :
    gateOutDeg c p ≤ 2 := by
  unfold QActual at hQ
  exact
    excessSum_zero_member_le_two
      (activeDegrees n c)
      hQ
      (gate_degree_mem_activeDegrees
        n c hp)

theorem sixGate_inputOutDeg_le_two
    (r : Nat)
    (hr : r < 3)
    (c : Circuit)
    (h : SixGateMOD3_4 r c)
    {i : Nat}
    (hi : i < 4) :
    inpOutDeg c i ≤ 2 := by
  have hQ :
      QActual 4 c = 0 :=
    (sixGate_actual_zero_slack
      r hr c h).2.1
  exact
    inputOutDeg_le_two_of_QActual_zero
      4 c hQ hi

theorem sixGate_gateOutDeg_le_two
    (r : Nat)
    (hr : r < 3)
    (c : Circuit)
    (h : SixGateMOD3_4 r c)
    {p : Nat}
    (hp : p < c.length) :
    gateOutDeg c p ≤ 2 := by
  have hQ :
      QActual 4 c = 0 :=
    (sixGate_actual_zero_slack
      r hr c h).2.1
  exact
    gateOutDeg_le_two_of_QActual_zero
      4 c hQ hp

theorem BAActual_zero_forbids_branching_and
    (c : Circuit)
    (hBA : BAActual c = 0)
    {p : Nat}
    (hp : p < c.length)
    {a b cc : Bool}
    (hfn :
      (c.getD p GATE_DEFAULT).fn =
        GateFn.andLike a b cc) :
    gateOutDeg c p < 2 := by
  apply Classical.byContradiction
  intro hnot
  have hdeg :
      2 ≤ gateOutDeg c p := by omega
  have hmem :
      p ∈
        (List.range c.length).filter
          (fun k =>
            isAndGateB
                (c.getD k GATE_DEFAULT) &&
              decide (2 ≤ gateOutDeg c k)) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hp, ?_⟩
    have h1 : isAndGateB (c.getD p GATE_DEFAULT) = true := by
      unfold isAndGateB
      rw [hfn]
    rw [h1, Bool.true_and, decide_eq_true_eq]
    exact hdeg
  have hpos :
      0 <
        ((List.range c.length).filter
          (fun k =>
            isAndGateB
                (c.getD k GATE_DEFAULT) &&
              decide
                (2 ≤ gateOutDeg c k))).length :=
    List.length_pos_of_mem hmem
  unfold BAActual at hBA
  omega

theorem sixGate_internal_and_outDeg_eq_one
    (r : Nat)
    (hr : r < 3)
    (c : Circuit)
    (h : SixGateMOD3_4 r c)
    {p : Nat}
    (hpInternal : p + 1 < c.length)
    {a b cc : Bool}
    (hfn :
      (c.getD p GATE_DEFAULT).fn =
        GateFn.andLike a b cc) :
    gateOutDeg c p = 1 := by
  have hred :
      GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4
      r hr c h
  have hpos :
      0 < gateOutDeg c p :=
    hred.gates_live p hpInternal
  have hBA :
      BAActual c = 0 :=
    (sixGate_actual_zero_slack
      r hr c h).1
  have hlt :
      gateOutDeg c p < 2 :=
    BAActual_zero_forbids_branching_and
      c hBA
      (by omega)
      hfn
  omega

theorem canonical40_actual_zero_slack
    (c : Circuit)
    (hcan : Canonical40 c) :
    BAActual c = 0 ∧
    QActual 4 c = 0 ∧
    L4Parity.q c = 0 := by
  exact
    sixGate_actual_zero_slack
      0 (by omega) c hcan.1

theorem canonical40_inputOutDeg_le_two
    (c : Circuit)
    (hcan : Canonical40 c)
    {i : Nat}
    (hi : i < 4) :
    inpOutDeg c i ≤ 2 := by
  exact
    sixGate_inputOutDeg_le_two
      0 (by omega) c hcan.1 hi

theorem canonical40_internal_and_outDeg_eq_one
    (c : Circuit)
    (hcan : Canonical40 c)
    {p : Nat}
    (hpInternal : p + 1 < c.length)
    {a b cc : Bool}
    (hfn :
      (c.getD p GATE_DEFAULT).fn =
        GateFn.andLike a b cc) :
    gateOutDeg c p = 1 := by
  exact
    sixGate_internal_and_outDeg_eq_one
      0 (by omega) c hcan.1
      hpInternal hfn

theorem gateReadsInputB_eq_refsInpB
    (gd : GateDef) (i : Nat) :
    L4Parity.gateReadsInputB gd i =
      refsInpB gd i := by
  unfold L4Parity.gateReadsInputB
    L4Parity.wireIsInputB refsInpB
  cases gd.lhs <;>
    cases gd.rhs <;>
    first | rfl | (rw [Bool.eq_iff_iff]; simp [beq_iff_eq])

theorem refsGateB_true_iff_reads
    (gd : GateDef) (p : Nat) :
    refsGateB gd p = true ↔
      gd.lhs = Wire.gate p ∨
      gd.rhs = Wire.gate p := by
  simp [refsGateB]

theorem exists_unique_gate_consumer_of_outDeg_one
    (c : Circuit)
    {p : Nat}
    (hdeg : gateOutDeg c p = 1) :
    ∃ q : Nat,
      q < c.length ∧
      ((c.getD q GATE_DEFAULT).lhs =
          Wire.gate p ∨
       (c.getD q GATE_DEFAULT).rhs =
          Wire.gate p) ∧
      ∀ s : Nat,
        s < c.length →
        ((c.getD s GATE_DEFAULT).lhs =
            Wire.gate p ∨
         (c.getD s GATE_DEFAULT).rhs =
            Wire.gate p) →
        s = q := by
  have hlen :
      (R1Star.consumersOfGate c p).length = 1 := by
    simpa [R1Star.consumersOfGate, gateOutDeg] using hdeg
  have hpos :
      0 < (R1Star.consumersOfGate c p).length := by omega
  obtain ⟨q, hqmem⟩ :=
    List.exists_mem_of_length_pos hpos
  have hq :=
    (R1Star.mem_consumersOfGate_iff c p q).1 hqmem
  have hqread :
      (c.getD q GATE_DEFAULT).lhs =
          Wire.gate p ∨
        (c.getD q GATE_DEFAULT).rhs =
          Wire.gate p :=
    (refsGateB_true_iff_reads
      (c.getD q GATE_DEFAULT) p).1 hq.2
  refine ⟨q, hq.1, hqread, ?_⟩
  intro s hs hsread
  exact
    R1Star.gate_reader_unique_of_outDeg_one
      c p s q hdeg
      hs hq.1 hsread hqread

theorem canonical40_internal_and_has_unique_consumer
    (c : Circuit)
    (hcan : Canonical40 c)
    {p : Nat}
    (hpInternal : p + 1 < c.length)
    {a b cc : Bool}
    (hfn :
      (c.getD p GATE_DEFAULT).fn =
        GateFn.andLike a b cc) :
    ∃ q : Nat,
      q < c.length ∧
      ((c.getD q GATE_DEFAULT).lhs =
          Wire.gate p ∨
       (c.getD q GATE_DEFAULT).rhs =
          Wire.gate p) ∧
      ∀ s : Nat,
        s < c.length →
        ((c.getD s GATE_DEFAULT).lhs =
            Wire.gate p ∨
         (c.getD s GATE_DEFAULT).rhs =
            Wire.gate p) →
        s = q := by
  exact
    exists_unique_gate_consumer_of_outDeg_one
      c
      (canonical40_internal_and_outDeg_eq_one
        c hcan hpInternal hfn)

theorem exists_gate_consumer_of_outDeg_pos
    (c : Circuit)
    {p : Nat}
    (hpos : 0 < gateOutDeg c p) :
    ∃ q : Nat,
      q < c.length ∧
      ((c.getD q GATE_DEFAULT).lhs =
          Wire.gate p ∨
       (c.getD q GATE_DEFAULT).rhs =
          Wire.gate p) := by
  unfold gateOutDeg at hpos
  obtain ⟨q, hqmem⟩ :=
    List.exists_mem_of_length_pos hpos
  have hq :
      q < c.length ∧
      refsGateB
          (c.getD q GATE_DEFAULT) p = true := by
    simpa using hqmem
  exact
    ⟨q, hq.1,
      (refsGateB_true_iff_reads
        (c.getD q GATE_DEFAULT) p).1 hq.2⟩

end L4SixGateActualSlack
