import KnuthConjecture.Small.L4R4DeletePrivateWave
import KnuthConjecture.Small.L4R4MixedOtherOperand
import KnuthConjecture.Small.L4R4PrivateSourceDead
import KnuthConjecture.Small.L4R4TwoInputGate

set_option autoImplicit false
namespace L4Parity
open L4Canonical
open L4R3Antichain
open L4R3CascadeLength
open L4R3RestrictionBridge
open L4R3TrueBlockedOutput
open L4SixGateActualSlack
open L4R3ReplaceGateAt
open L4R3TerminalOutputComplete
open L4R1Extraction
open R1Star

private theorem privateXorPath_has_first_input_reader
    (c : Circuit) (hwf : WFFrom 0 c)
    {i : Nat} {w : Wire}
    (path : PrivateXorPath c i w) :
    w = Wire.inp i ∨
      ∃ q bias,
        q < c.length ∧
        (c.getD q GATE_DEFAULT).fn = GateFn.xorLike bias ∧
        ((c.getD q GATE_DEFAULT).lhs = Wire.inp i ∨
         (c.getD q GATE_DEFAULT).rhs = Wire.inp i) := by
  induction path with
  | input => exact Or.inl rfl
  | @gate_l q bias hfn hprivate hpath ih =>
      rcases ih with hbase | ⟨r, rbias, hr, hrf, hread⟩
      · have hq : q < c.length :=
          L4R4TwoInputGate.lt_of_gateOutDeg_pos
            c hwf q (by omega)
        exact Or.inr ⟨q, bias, hq, hfn, Or.inl hbase⟩
      · exact Or.inr ⟨r, rbias, hr, hrf, hread⟩
  | @gate_r q bias hfn hprivate hpath ih =>
      rcases ih with hbase | ⟨r, rbias, hr, hrf, hread⟩
      · have hq : q < c.length :=
          L4R4TwoInputGate.lt_of_gateOutDeg_pos
            c hwf q (by omega)
        exact Or.inr ⟨q, bias, hq, hfn, Or.inr hbase⟩
      · exact Or.inr ⟨r, rbias, hr, hrf, hread⟩

private theorem no_good_branch_of_degree_one_direct_and
    (c : Circuit) (hcan : Canonical40 c)
    {i m : Nat}
    (hdi : inpOutDeg c i = 1)
    (hm : IsDirectAndConsumerAt c i m) :
    ¬ HasGoodBranch c i := by
  intro hgood
  rcases hgood with ⟨p, bias, P, hp, hfnP, _hbranch⟩
  obtain hbase | ⟨q, qbias, hq, hfnQ, hreadQ⟩ :=
    privateXorPath_has_first_input_reader
      c hcan.1.1 P.carrier_path
  · have hreadP :
        (c.getD p GATE_DEFAULT).lhs = Wire.inp i ∨
        (c.getD p GATE_DEFAULT).rhs = Wire.inp i := by
      rcases P.carrier_operand with hL | hR
      · exact Or.inl (hL.trans hbase)
      · exact Or.inr (hR.trans hbase)
    have hqEq : p = m := by
      rcases hm with ⟨hmLt, _a, _b, _cc, _hmfn, hreadM⟩
      exact inp_reader_unique_of_outDeg_one
        c i p m hdi hp hmLt hreadP hreadM
    subst p
    rcases hm with ⟨_, a, b, cc, hmfn, _⟩
    rw [hmfn] at hfnP
    cases hfnP
  · have hqEq : q = m := by
      rcases hm with ⟨hmLt, _a, _b, _cc, _hmfn, hreadM⟩
      exact inp_reader_unique_of_outDeg_one
        c i q m hdi hq hmLt hreadQ hreadM
    subst q
    rcases hm with ⟨_, a, b, cc, hmfn, _⟩
    rw [hmfn] at hfnQ
    cases hfnQ

private theorem inputHasNonlinearConsumerB_exists_direct
    {c : Circuit} {i : Nat}
    (h : inputHasNonlinearConsumerB c i = true) :
    ∃ m : Nat, IsDirectAndConsumerAt c i m := by
  unfold inputHasNonlinearConsumerB at h
  rw [List.any_eq_true] at h
  obtain ⟨m, hmMem, hmHit⟩ := h
  have hm : m < c.length := by simpa using hmMem
  rw [Bool.and_eq_true] at hmHit
  have hmHit' :
      isAndGateB (c.getD m GATE_DEFAULT) = true ∧
      gateReadsInputB (c.getD m GATE_DEFAULT) i = true := by
    simpa only [List.getD_eq_getElem?_getD] using hmHit
  cases hfn : (c.getD m GATE_DEFAULT).fn with
  | xorLike bias =>
      have hnot : isAndGateB (c.getD m GATE_DEFAULT) = false := by
        unfold isAndGateB
        rw [hfn]
      rw [hnot] at hmHit'
      cases hmHit'.1
  | andLike a b cc =>
      have hread :
          gateReadsInputB (c.getD m GATE_DEFAULT) i = true :=
        hmHit'.2
      have href : refsInpB (c.getD m GATE_DEFAULT) i = true := by
        rw [← L4SixGateActualSlack.gateReadsInputB_eq_refsInpB]
        exact hread
      have hside :
          (c.getD m GATE_DEFAULT).lhs = Wire.inp i ∨
          (c.getD m GATE_DEFAULT).rhs = Wire.inp i := by
        simpa [refsInpB] using href
      exact ⟨m, ⟨hm, a, b, cc, hfn, hside⟩⟩

private theorem canonical40_two_degree_one_direct_and_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {i j : Nat}
    (hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (hdi : inpOutDeg c i = 1) (hdj : inpOutDeg c j = 1)
    (hpi : inputHasNonlinearConsumerB c i = true)
    (hpj : inputHasNonlinearConsumerB c j = true) :
    False := by
  obtain ⟨mi, hmi⟩ := inputHasNonlinearConsumerB_exists_direct hpi
  obtain ⟨mj, hmj⟩ := inputHasNonlinearConsumerB_exists_direct hpj
  have hnotGoodI : ¬ HasGoodBranch c i :=
    no_good_branch_of_degree_one_direct_and c hcan hdi hmi
  have hnotGoodJ : ¬ HasGoodBranch c j :=
    no_good_branch_of_degree_one_direct_and c hcan hdj hmj
  have hmin : L4GraphReducedMinimal.LengthMinimalFor (MOD 3 0 4) c :=
    L4SixGateActualSlack.lengthMinimalFor_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  rcases L4R1Extraction.degree_one_good_or_bad
      0 (by omega) c hmin hi hdi with hgoodI | hbadI
  · exact hnotGoodI hgoodI
  · rcases hbadI with ⟨Bi⟩
    rcases L4R1Extraction.degree_one_good_or_bad
        0 (by omega) c hmin hj hdj with hgoodJ | hbadJ
    · exact hnotGoodJ hgoodJ
    · rcases hbadJ with ⟨Bj⟩
      exact hij
        (L4R1Counting.bad_inputs_eq_MOD3_4
          0 (by omega) c hmin hi hj Bi Bj)

private theorem filter_not_length_sum
    {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length +
      (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hpx : p x <;> simp [hpx] <;> omega

private theorem p_le_two_of_two_inputs_no_direct_and
    (c : Circuit) {i j : Nat}
    (hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (hpi : inputHasNonlinearConsumerB c i = false)
    (hpj : inputHasNonlinearConsumerB c j = false) :
    p c ≤ 2 := by
  let xs := List.range 4
  have hiFalse : i ∈ xs.filter
      (fun k => !(inputHasNonlinearConsumerB c k)) := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hi, by simp [hpi]⟩
  have hjFalse : j ∈ xs.filter
      (fun k => !(inputHasNonlinearConsumerB c k)) := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hj, by simp [hpj]⟩
  have hfalse :
      2 ≤ (xs.filter
        (fun k => !(inputHasNonlinearConsumerB c k))).length :=
    L4R1Counting.list_length_ge_two_of_mem_ne hiFalse hjFalse hij
  have hpart :=
    filter_not_length_sum (inputHasNonlinearConsumerB c) xs
  have hlenXs : xs.length = 4 := by simp [xs]
  have htrue :
      (xs.filter (inputHasNonlinearConsumerB c)).length ≤ 2 := by
    omega
  simpa [L4Parity.p, xs] using htrue

private theorem degree_one_triple_of_d1_eq_three
    (c : Circuit) (hd1 : d1 c = 3) :
    ∃ i j k : Nat,
      i < 4 ∧ j < 4 ∧ k < 4 ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      inpOutDeg c i = 1 ∧
      inpOutDeg c j = 1 ∧
      inpOutDeg c k = 1 := by
  rw [L4R1Complete.d1_flag_formula] at hd1
  by_cases h0 : inpOutDeg c 0 = 1 <;>
    by_cases h1 : inpOutDeg c 1 = 1 <;>
    by_cases h2 : inpOutDeg c 2 = 1 <;>
    by_cases h3 : inpOutDeg c 3 = 1
  all_goals
    first
    | exact ⟨0, 1, 2, by omega, by omega, by omega,
        by omega, by omega, by omega, h0, h1, h2⟩
    | exact ⟨0, 1, 3, by omega, by omega, by omega,
        by omega, by omega, by omega, h0, h1, h3⟩
    | exact ⟨0, 2, 3, by omega, by omega, by omega,
        by omega, by omega, by omega, h0, h2, h3⟩
    | exact ⟨1, 2, 3, by omega, by omega, by omega,
        by omega, by omega, by omega, h1, h2, h3⟩
    | simp [h0, h1, h2, h3] at hd1

private theorem no_two_direct_and_among_three_degree_one
    (c : Circuit) (hcan : Canonical40 c)
    {i j k : Nat}
    (hi : i < 4) (hj : j < 4) (hk : k < 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdi : inpOutDeg c i = 1)
    (hdj : inpOutDeg c j = 1)
    (hdk : inpOutDeg c k = 1) :
    ¬ (inputHasNonlinearConsumerB c i = true ∧
       inputHasNonlinearConsumerB c j = true) ∧
    ¬ (inputHasNonlinearConsumerB c i = true ∧
       inputHasNonlinearConsumerB c k = true) ∧
    ¬ (inputHasNonlinearConsumerB c j = true ∧
       inputHasNonlinearConsumerB c k = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact canonical40_two_degree_one_direct_and_impossible
      c hcan hi hj hij hdi hdj h.1 h.2
  · intro h
    exact canonical40_two_degree_one_direct_and_impossible
      c hcan hi hk hik hdi hdk h.1 h.2
  · intro h
    exact canonical40_two_degree_one_direct_and_impossible
      c hcan hj hk hjk hdj hdk h.1 h.2

private theorem noRefTo_dropCircuit4
    (i u : Nat) (c : Circuit)
    (hno : noRefTo u c) :
    noRefTo u (dropCircuit4 i c) := by
  have hwire : ∀ w : Wire,
      w ≠ Wire.gate u → dropWire4 i w ≠ Wire.gate u := by
    intro w hw
    cases w <;> simp_all [dropWire4]
  induction c with
  | nil => trivial
  | cons gd rest ih =>
      rcases hno with ⟨hl, hr, htail⟩
      change dropWire4 i gd.lhs ≠ Wire.gate u ∧
        dropWire4 i gd.rhs ≠ Wire.gate u ∧
        noRefTo u (dropCircuit4 i rest)
      exact ⟨hwire gd.lhs hl, hwire gd.rhs hr, ih htail⟩

private theorem DegenAllX_of_run_eq
    {c d : Circuit}
    (hrun : ∀ x : Nat → Bool,
      runCircuitAux x [] d = runCircuitAux x [] c)
    {p : Nat} (hdeg : DegenAllX c p) :
    DegenAllX d p := by
  rcases hdeg with ⟨b, hb⟩ | ⟨z, s, hz, hne, hval⟩
  · exact Or.inl ⟨b, fun x => by rw [hrun x]; exact hb x⟩
  · refine Or.inr ⟨z, s, hz, hne, ?_⟩
    intro x
    rw [hrun x]
    exact hval x

private theorem directAnd_consumer_unique
    (c : Circuit) (hcan : Canonical40 c)
    {i m n : Nat} (hi : i < 4)
    (hm : IsDirectAndConsumerAt c i m)
    (hn : IsDirectAndConsumerAt c i n) :
    m = n := by
  let readers :=
    (List.range c.length).filter
      (fun k => isAndGateB (c.getD k GATE_DEFAULT) &&
        gateReadsInputB (c.getD k GATE_DEFAULT) i)
  have hcount : readers.length ≤ 1 := by
    have h := canonical40_R3PrimaryAndUnique40 c hcan i hi
    simpa [readers, directAndConsumerCount] using h
  have hmem (k : Nat) (hk : IsDirectAndConsumerAt c i k) :
      k ∈ readers := by
    rcases hk with ⟨hkl, a, b, cc, hfn, hread⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hkl, ?_⟩
    unfold isAndGateB gateReadsInputB wireIsInputB
    rw [hfn]
    rcases hread with h | h
    · rw [h]
      simp
    · rw [h]
      simp
  have hmemM := hmem m hm
  have hmemN := hmem n hn
  have hpos : 0 < readers.length := List.length_pos_of_mem hmemM
  exact R1Star.mem_unique_of_length_one readers (by omega) hmemM hmemN

/-- A mixed direct AND cannot have a private internal source. The
    `u = 0` case is the local XOR/AND contraction; for `u > 0` the
    prepared fixed circuit feeds the private-predecessor deletion wave. -/
theorem canonical40_private_mixed_other_source_impossible
    (c : Circuit)
    (hcan : Canonical40 c)
    {i j u m t : Nat}
    {s : Bool}
    (hi : i < 4)
    (h0sem :
      ∀ x : Nat → Bool,
        L4R3ReplaceGateAt.computedWireFrom x [] c (.gate 0) =
          evalGate (.xorLike s) (x i) (x j))
    (hdegU : gateOutDeg c u = 1)
    (hum : u < m)
    (hshape :
      ((c.getD m GATE_DEFAULT).lhs = .inp i ∧
        (c.getD m GATE_DEFAULT).rhs = .gate u) ∨
       ((c.getD m GATE_DEFAULT).rhs = .inp i ∧
        (c.getD m GATE_DEFAULT).lhs = .gate u))
    (hblock : BlockedDirectAndAt c i m false)
    (hmt : m < t)
    (ht : t < c.length)
    (htRead : ReadsGateAt c t m)
    (hdeg0 : DegenAllX (fixInput i false c) 0) :
    False := by
  have hm : m < c.length := hblock.1
  have hmRead : ReadsGateAt c m u := by
    unfold ReadsGateAt
    rcases hshape with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  by_cases hu0 : u = 0
  · subst u
    rcases hblock with ⟨_, a, b, cc, hfn, _⟩
    have hshapeCollision :
        ((c.getD m GATE_DEFAULT).lhs = .inp i ∧
          (c.getD m GATE_DEFAULT).rhs = .gate 0) ∨
        ((c.getD m GATE_DEFAULT).lhs = .gate 0 ∧
          (c.getD m GATE_DEFAULT).rhs = .inp i) := by
      rcases hshape with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.2, h.1⟩
    exact canonical40_gate0_private_collision_impossible
      c hcan hm hdegU h0sem hfn hshapeCollision
  · have huPos : 0 < u := by omega
    obtain ⟨out, d, hwfD, hrun, hlenD, hnorefD,
        hreadD, hconstD⟩ :=
      canonical40_private_other_source_prepared
        c hcan hdegU hmRead hblock ht hmt htRead
    let fixed := fixInput i false c
    let d3 := dropCircuit4 i d
    have houtD : ∀ x : Nat → Bool,
        circuitOutput d x = circuitOutput fixed x := by
      intro x
      unfold circuitOutput
      exact hrun x ▸ rfl
    have hcompD3 : ∀ x : Nat → Bool,
        circuitOutput d3 x = MOD 3 0 3 x := by
      intro x
      have houtDrop := dropCircuit4_preserves_output_eq i houtD x
      calc
        circuitOutput d3 x =
            circuitOutput (dropCircuit4 i fixed) x := houtDrop
        _ = MOD 3 0 3 x := by
          simpa [fixed, restrictCircuit4] using
            restrictCircuit4_false_computes_r0
              c hcan.1.2.1 hi x
    have hwfD3 : WFFrom 0 d3 := by
      simpa [d3] using WFFrom_dropCircuit4 0 i d hwfD
    have hlenD3 : d3.length = 6 := by
      simpa [d3, dropCircuit4_length] using hlenD.trans hcan.1.2.2
    have hnorefD3 : noRefTo u d3 := by
      simpa [d3] using noRefTo_dropCircuit4 i u d hnorefD
    have hdeg0D : DegenAllX d 0 :=
      DegenAllX_of_run_eq (by simpa [fixed] using hrun) hdeg0
    have hdeg0D3 : DegenAllX d3 0 := by
      simpa [d3] using DegenAllX_dropCircuit4 i hdeg0D
    have hconstD3 : ∀ x : Nat → Bool,
        (runCircuitAux x [] d3).getD m false = out := by
      intro x
      simpa [d3, runCircuitAux_dropCircuit4] using
        hconstD (fun k => x (dropMap4 i k))
    have hreadD3 : ReadsGateAt d3 t m := by
      simpa [d3] using dropCircuit4_preserves_gate_read
        i (by simpa [hlenD] using ht : t < d.length) hreadD
    exact r0_delete_private_predecessor_wave_impossible
      d3 hwfD3 hcompD3 hlenD3 huPos hum hmt
      (by simpa [hlenD3, hcan.1.2.2] using ht)
      hnorefD3 hdeg0D3 hconstD3 hreadD3

private theorem gate0_mixed_has_branching_source
    (c : Circuit) (hcan : Canonical40 c) (hno : NoInputAND c)
    {i j : Nat} {s : Bool}
    (hi : i < 4)
    (h0fn : (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike s)
    (h0read :
      (c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∨
      (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i)
    (h0sem : ∀ x : Nat → Bool,
      computedWireFrom x [] c (.gate 0) =
        evalGate (.xorLike s) (x i) (x j))
    (hhas : inputHasNonlinearConsumerB c i = true) :
    ∃ u m t : Nat, ∃ bias : Bool,
      u < m ∧ 0 < m ∧ m < t ∧ t < c.length ∧
      (((c.getD m GATE_DEFAULT).lhs = Wire.inp i ∧
        (c.getD m GATE_DEFAULT).rhs = Wire.gate u) ∨
       ((c.getD m GATE_DEFAULT).rhs = Wire.inp i ∧
        (c.getD m GATE_DEFAULT).lhs = Wire.gate u)) ∧
      BlockedDirectAndAt c i m false ∧
      ReadsGateAt c t m ∧
      (∀ s : Nat,
        s < c.length →
        ReadsGateAt c s m →
        s = t) ∧
      gateOutDeg c u = 2 ∧
      (c.getD u GATE_DEFAULT).fn = GateFn.xorLike bias := by
  obtain ⟨m, t, a, b, cc, hmPos, hmInternal, ht, hmt,
      hmfn, hmread, _hdegI, htRead, _htUnique⟩ :=
    canonical40_gate0_mixed_input_chain
      c hcan hi h0fn h0read hhas
  obtain ⟨m', t', _hmPos', _hmt', _hmInternal', _ht',
      hblock, hreadMT, hunique,
      ⟨_bout, _houtM, hdeg0, _hdegM, _hdegT, _hterminal⟩⟩ :=
    canonical40_gate0_mixed_block_is_false
      c hcan hi h0fn h0read hhas
  have hmDirect : IsDirectAndConsumerAt c i m :=
    ⟨by omega, a, b, cc, hmfn, hmread⟩
  have hm' : IsDirectAndConsumerAt c i m' :=
    BlockedDirectAndAt.isDirect hblock
  have hmEq : m' = m :=
    directAnd_consumer_unique c hcan hi hm' hmDirect
  subst m'
  have htEq : t' = t := by
    exact (hunique t (by omega) htRead).symm
  subst t'
  obtain ⟨u, hum, hshape, huSplit⟩ :=
    canonical40_mixed_other_operand_split
      c hcan hno hi ⟨by omega, a, b, cc, hmfn, hmread⟩
  rcases huSplit with ⟨hu2, ⟨bias, hUxor⟩⟩ | hu1
  · exact ⟨u, m, t, bias, hum, hmPos, hmt, ht, hshape,
      hblock, hreadMT, hunique, hu2, hUxor⟩
  · exact False.elim <| canonical40_private_mixed_other_source_impossible
      c hcan (i := i) (j := j) (u := u) (m := m) (t := t) (s := s)
      hi h0sem hu1 hum hshape hblock hmt ht hreadMT hdeg0

/-- If `p >= 3`, gate 0 has a mixed input whose AND source is a
    branching XOR. -/
theorem canonical40_p_ge_three_forces_gate0_mixed_branching_xor
    (c : Circuit) (hcan : Canonical40 c) (hno : NoInputAND c)
    (hp3 : 3 ≤ p c) :
    ∃ i j u m t : Nat, ∃ s bias : Bool,
      i < 4 ∧ j < 4 ∧ i ≠ j ∧
      (((c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∧
        (c.getD 0 GATE_DEFAULT).rhs = Wire.inp j) ∨
       ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp j ∧
        (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i)) ∧
      (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike s ∧
      inputHasNonlinearConsumerB c i = true ∧
      u < m ∧ 0 < m ∧ m < t ∧ t < c.length ∧
      (((c.getD m GATE_DEFAULT).lhs = Wire.inp i ∧
        (c.getD m GATE_DEFAULT).rhs = Wire.gate u) ∨
       ((c.getD m GATE_DEFAULT).rhs = Wire.inp i ∧
        (c.getD m GATE_DEFAULT).lhs = Wire.gate u)) ∧
      BlockedDirectAndAt c i m false ∧
      ReadsGateAt c t m ∧
      (∀ q : Nat,
        q < c.length →
        ReadsGateAt c q m →
        q = t) ∧
      gateOutDeg c u = 2 ∧
      (c.getD u GATE_DEFAULT).fn = GateFn.xorLike bias := by
  obtain ⟨i, j, s, hi, hj, hij, h0L, h0R, h0fn, hhas⟩ :=
    canonical40_p_ge_three_gate0_mixed c hcan hno hp3
  have h0lt : 0 < c.length := by
    rw [hcan.1.2.2]
    omega
  have h0sem : ∀ x : Nat → Bool,
      computedWireFrom x [] c (.gate 0) =
        evalGate (.xorLike s) (x i) (x j) := by
    intro x
    have heval := computedWireFrom_gate_eval c hcan.1.1 x h0lt
    rw [h0fn, h0L, h0R] at heval
    simpa [computedWireFrom, getWire] using heval
  rcases hhas with hhasI | hhasJ
  · obtain ⟨u, m, t, bias, hum, hmPos, hmt, ht,
        hshape, hblock, hreadMT, hunique, hu2, hUxor⟩ :=
      gate0_mixed_has_branching_source
        c hcan hno hi h0fn (Or.inl h0L) h0sem hhasI
    exact ⟨i, j, u, m, t, s, bias,
      hi, hj, hij, Or.inl ⟨h0L, h0R⟩, h0fn, hhasI,
      hum, hmPos, hmt, ht, hshape,
      hblock, hreadMT, hunique, hu2, hUxor⟩
  · have h0sem' : ∀ x : Nat → Bool,
        computedWireFrom x [] c (.gate 0) =
          evalGate (.xorLike s) (x j) (x i) := by
      intro x
      rw [h0sem x]
      simp only [evalGate,Bool.xor_comm (x i) (x j)]
    obtain ⟨u, m, t, bias, hum, hmPos, hmt, ht,
        hshape, hblock, hreadMT, hunique, hu2, hUxor⟩ :=
      gate0_mixed_has_branching_source
        c hcan hno hj h0fn (Or.inr h0R) h0sem' hhasJ
    exact ⟨j, i, u, m, t, s, bias,
      hj, hi, hij.symm, Or.inr ⟨h0L, h0R⟩, h0fn, hhasJ,
      hum, hmPos, hmt, ht, hshape,
      hblock, hreadMT, hunique, hu2, hUxor⟩

private theorem degree_one_pair_of_d1_eq_two
    (c : Circuit) (hd1 : d1 c = 2) :
    ∃ i j : Nat,
      i < 4 ∧ j < 4 ∧ i ≠ j ∧
      inpOutDeg c i = 1 ∧ inpOutDeg c j = 1 := by
  rw [L4R1Complete.d1_flag_formula] at hd1
  by_cases h0 : inpOutDeg c 0 = 1
  · by_cases h1 : inpOutDeg c 1 = 1
    · exact ⟨0, 1, by omega, by omega, by omega, h0, h1⟩
    · by_cases h2 : inpOutDeg c 2 = 1
      · exact ⟨0, 2, by omega, by omega, by omega, h0, h2⟩
      · have h3 : inpOutDeg c 3 = 1 := by
          apply Classical.byContradiction
          intro h3
          simp [h0, h1, h2, h3] at hd1
        exact ⟨0, 3, by omega, by omega, by omega, h0, h3⟩
  · by_cases h1 : inpOutDeg c 1 = 1
    · by_cases h2 : inpOutDeg c 2 = 1
      · exact ⟨1, 2, by omega, by omega, by omega, h1, h2⟩
      · have h3 : inpOutDeg c 3 = 1 := by
          apply Classical.byContradiction
          intro h3
          simp [h0, h1, h2, h3] at hd1
        exact ⟨1, 3, by omega, by omega, by omega, h1, h3⟩
    · have h2 : inpOutDeg c 2 = 1 := by
        apply Classical.byContradiction
        intro h2
        have h3 : inpOutDeg c 3 = 1 := by
          apply Classical.byContradiction
          intro h3
          simp [h0, h1, h2, h3] at hd1
        simp [h0, h1, h2, h3] at hd1
      have h3 : inpOutDeg c 3 = 1 := by
        apply Classical.byContradiction
        intro h3
        simp [h0, h1, h2, h3] at hd1
      exact ⟨2, 3, by omega, by omega, by omega, h2, h3⟩

private theorem p_le_three_of_one_input_no_direct_and
    (c : Circuit) {i : Nat} (hi : i < 4)
    (hpi : inputHasNonlinearConsumerB c i = false) :
    p c ≤ 3 := by
  let xs := List.range 4
  have hiFalse : i ∈ xs.filter
      (fun k => !(inputHasNonlinearConsumerB c k)) := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hi, by simp [hpi]⟩
  have hfalse : 1 ≤
      (xs.filter
        (fun k => !(inputHasNonlinearConsumerB c k))).length :=
    List.length_pos_of_mem hiFalse
  have hpart := filter_not_length_sum
    (inputHasNonlinearConsumerB c) xs
  have hlenXs : xs.length = 4 := by simp [xs]
  have htrue :
      (xs.filter (inputHasNonlinearConsumerB c)).length ≤ 3 := by
    omega
  simpa [L4Parity.p, xs] using htrue

/-- If `p >= 3`, the already-certified zero-slack and R1 facts force the
    exact profile `d1 = 2`, `BX = 1`. The remaining obstruction is
    therefore the topology of two mixed inputs, not a numerical slack case. -/
theorem canonical40_p_ge_three_exact_profile
    (c : Circuit) (hcan : Canonical40 c) (hno : NoInputAND c)
    (hp3 : 3 ≤ p c) :
    d1 c = 2 ∧ BX c = 1 ∧ p c = 3 := by
  obtain ⟨i, j, u, m, t, s, bias,
      hi, hj, hij, _h0shape, h0fn, hhas,
      hum, _hmPos, _hmt, _ht, _hshape,
      _hblock, _hread, _huniq, huDeg, hUfn⟩ :=
    canonical40_p_ge_three_forces_gate0_mixed_branching_xor
      c hcan hno hp3

  have hBXpos : 1 ≤ BX c := by
    have huLt : u < c.length := by omega
    have hmem : u ∈ L4R1Counting.bxPositions c := by
      unfold L4R1Counting.bxPositions
      have hUfn' : ((c[u]?).getD GATE_DEFAULT).fn =
          GateFn.xorLike bias := by
        simpa only [List.getD_eq_getElem?_getD] using hUfn
      have hxor : isXorGateB ((c[u]?).getD GATE_DEFAULT) = true := by
        simp [isXorGateB, hUfn']
      have hdeg' : decide (2 ≤ gateOutDeg c u) = true := by
        simp [huDeg]
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr huLt, by simp [hxor, hdeg']⟩
    rw [← L4R1Counting.bxPositions_length c]
    exact L4R1Counting.list_length_ge_one_of_mem hmem

  have hd1le3 : d1 c ≤ 3 :=
    L4R4TwoInputGate.canonical40_d1_le_three c hcan

  have hd1ne3 : d1 c ≠ 3 := by
    intro hd1three
    obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd,
        hda, hdb, hdd⟩ :=
      degree_one_triple_of_d1_eq_three c hd1three
    have hnotPair :=
      no_two_direct_and_among_three_degree_one
        c hcan ha hb hd hab had hbd hda hdb hdd
    have hpLe2 : p c ≤ 2 := by
      by_cases hpa : inputHasNonlinearConsumerB c a = true
      · have hpb : inputHasNonlinearConsumerB c b = false := by
          cases hb' : inputHasNonlinearConsumerB c b <;> simp_all
        have hpd : inputHasNonlinearConsumerB c d = false := by
          cases hd' : inputHasNonlinearConsumerB c d <;> simp_all
        exact p_le_two_of_two_inputs_no_direct_and
          c hb hd hbd hpb hpd
      · have hpa' : inputHasNonlinearConsumerB c a = false := by
          cases ha' : inputHasNonlinearConsumerB c a <;> simp_all
        by_cases hpb : inputHasNonlinearConsumerB c b = true
        · have hpd : inputHasNonlinearConsumerB c d = false := by
            cases hd' : inputHasNonlinearConsumerB c d <;> simp_all
          exact p_le_two_of_two_inputs_no_direct_and
            c ha hd had hpa' hpd
        · have hpb' : inputHasNonlinearConsumerB c b = false := by
            cases hb' : inputHasNonlinearConsumerB c b <;> simp_all
          exact p_le_two_of_two_inputs_no_direct_and
            c ha hb hab hpa' hpb'
    omega

  have hd1le2 : d1 c ≤ 2 := by omega
  have hEq : d1 c = BX c + 1 :=
    L4R4ThreeLeafDegreeOneBound.canonical40_d1_eq_BX_add_one
      c hcan
  have hd1eq2 : d1 c = 2 := by omega
  have hBXeq1 : BX c = 1 := by omega
  obtain ⟨a, b, ha, hb, hab, hda, hdb⟩ :=
    degree_one_pair_of_d1_eq_two c hd1eq2
  have hnotBoth :=
    canonical40_two_degree_one_direct_and_impossible
      c hcan ha hb hab hda hdb
  have hpLe3 : p c ≤ 3 := by
    by_cases hpa : inputHasNonlinearConsumerB c a = true
    · have hpb : inputHasNonlinearConsumerB c b = false := by
        cases hb' : inputHasNonlinearConsumerB c b <;> simp_all
      exact p_le_three_of_one_input_no_direct_and c hb hpb
    · have hpa' : inputHasNonlinearConsumerB c a = false := by
        cases ha' : inputHasNonlinearConsumerB c a <;> simp_all
      exact p_le_three_of_one_input_no_direct_and c ha hpa'
  have hpeq3 : p c = 3 := by omega
  exact ⟨hd1eq2, hBXeq1, hpeq3⟩

/-- With `p = 3` and exactly two degree-one primary inputs, at most one
    of those degree-one inputs can have a direct AND consumer.  Hence one
    such input is forced by `p >= 3`. -/
theorem canonical40_p_ge_three_has_degree_one_mixed
    (c : Circuit) (hcan : Canonical40 c) (hno : NoInputAND c)
    (hp3 : 3 ≤ p c) :
    ∃ i : Nat,
      i < 4 ∧
      inpOutDeg c i = 1 ∧
      inputHasNonlinearConsumerB c i = true ∧
      ∃ m : Nat, IsDirectAndConsumerAt c i m := by
  have ⟨hd1, _hBX, hp⟩ :=
    canonical40_p_ge_three_exact_profile c hcan hno hp3
  obtain ⟨i, j, hi, hj, hij, hdi, hdj⟩ :=
    degree_one_pair_of_d1_eq_two c hd1
  have hnotBoth :=
    canonical40_two_degree_one_direct_and_impossible
      c hcan hi hj hij hdi hdj
  by_cases hpi : inputHasNonlinearConsumerB c i = true
  · obtain ⟨m, hm⟩ :=
      inputHasNonlinearConsumerB_exists_direct hpi
    exact ⟨i, hi, hdi, hpi, m, hm⟩
  · have hpiFalse : inputHasNonlinearConsumerB c i = false := by
      cases h : inputHasNonlinearConsumerB c i <;> simp_all
    by_cases hpj : inputHasNonlinearConsumerB c j = true
    · obtain ⟨m, hm⟩ :=
        inputHasNonlinearConsumerB_exists_direct hpj
      exact ⟨j, hj, hdj, hpj, m, hm⟩
    · have hpjFalse : inputHasNonlinearConsumerB c j = false := by
        cases h : inputHasNonlinearConsumerB c j <;> simp_all
      have hpLe2 : p c ≤ 2 :=
        p_le_two_of_two_inputs_no_direct_and
          c hi hj hij hpiFalse hpjFalse
      omega

private theorem privateXorPath_eq_input_of_unique_direct_and
    (c : Circuit) (hcan : Canonical40 c)
    {i m : Nat} {w : Wire}
    (hdi : inpOutDeg c i = 1)
    (hm : IsDirectAndConsumerAt c i m)
    (P : PrivateXorPath c i w) :
    w = Wire.inp i := by
  rcases hm with ⟨hmLt, a, b, cc, hmfn, hmread⟩
  induction P with
  | input => rfl
  | @gate_l q bias hfn hprivate hsub ih =>
      have hq : q < c.length :=
        L4R4TwoInputGate.lt_of_gateOutDeg_pos
          c hcan.1.1 q (by rw [hprivate]; omega)
      have hqm : q = m :=
        inp_reader_unique_of_outDeg_one
          c i q m hdi hq hmLt (Or.inl ih) hmread
      rw [hqm] at hfn
      rw [hmfn] at hfn
      cases hfn
  | @gate_r q bias hfn hprivate hsub ih =>
      have hq : q < c.length :=
        L4R4TwoInputGate.lt_of_gateOutDeg_pos
          c hcan.1.1 q (by rw [hprivate]; omega)
      have hqm : q = m :=
        inp_reader_unique_of_outDeg_one
          c i q m hdi hq hmLt (Or.inr ih) hmread
      rw [hqm] at hfn
      rw [hmfn] at hfn
      cases hfn

private theorem badWitness_first_eq_unique_direct_and
    (c : Circuit) (hcan : Canonical40 c)
    {i m : Nat}
    (hdi : inpOutDeg c i = 1)
    (hm : IsDirectAndConsumerAt c i m)
    (B : BadWitness c i) :
    B.first = m := by
  have hcarrier : B.prefixPath.carrier = Wire.inp i :=
    privateXorPath_eq_input_of_unique_direct_and
      c hcan hdi hm B.prefixPath.carrier_path
  rcases hm with ⟨hmLt, a, b, cc, hmfn, hmread⟩
  have hreadFirst :
      (c.getD B.first GATE_DEFAULT).lhs = Wire.inp i ∨
      (c.getD B.first GATE_DEFAULT).rhs = Wire.inp i := by
    rcases B.prefixPath.carrier_operand with hL | hR
    · exact Or.inl (hL.trans hcarrier)
    · exact Or.inr (hR.trans hcarrier)
  exact inp_reader_unique_of_outDeg_one
    c i B.first m hdi B.first_lt hmLt hreadFirst hmread

/-- The degree-one mixed input forced by `p >= 3` is R1-bad, and its
    unique direct AND consumer is exactly the first nonlinear gate in the
    bad-input witness. -/
theorem canonical40_p_ge_three_degree_one_bad_input
    (c : Circuit) (hcan : Canonical40 c) (hno : NoInputAND c)
    (hp3 : 3 ≤ p c) :
    ∃ i m : Nat, ∃ B : BadWitness c i,
      i < 4 ∧
      inpOutDeg c i = 1 ∧
      inputHasNonlinearConsumerB c i = true ∧
      IsDirectAndConsumerAt c i m ∧
      B.first = m := by
  obtain ⟨i, hi, hdi, hpi, m, hm⟩ :=
    canonical40_p_ge_three_has_degree_one_mixed
      c hcan hno hp3
  have hnoGood : ¬ HasGoodBranch c i :=
    no_good_branch_of_degree_one_direct_and
      c hcan hdi hm
  have hmin :
      L4GraphReducedMinimal.LengthMinimalFor (MOD 3 0 4) c :=
    lengthMinimalFor_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hcase :=
    L4R1Extraction.degree_one_good_or_bad
      0 (by omega) c hmin hi hdi
  rcases hcase with hgood | hbad
  · exact False.elim (hnoGood hgood)
  · let B : BadWitness c i := Classical.choice hbad
    exact ⟨i, m, B, hi, hdi, hpi, hm,
      badWitness_first_eq_unique_direct_and
        c hcan hdi hm B⟩

/-- The exact unresolved topology singled out by the p>=3 reduction.
    No type assumption is made about `t`; it may be the output gate. -/
def BranchingGate0Mixed (c : Circuit) : Prop :=
  ∃ i m t u : Nat, ∃ s b : Bool,
    i < 4 ∧
    (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike s ∧
    ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∨
     (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i) ∧
    0 < m ∧
    m < t ∧
    t < c.length ∧
    BlockedDirectAndAt c i m false ∧
    ReadsGateAt c t m ∧
    (∀ q : Nat,
      q < c.length →
      ReadsGateAt c q m →
      q = t) ∧
    u < m ∧
    (((c.getD m GATE_DEFAULT).lhs = Wire.inp i ∧
      (c.getD m GATE_DEFAULT).rhs = Wire.gate u) ∨
     ((c.getD m GATE_DEFAULT).rhs = Wire.inp i ∧
      (c.getD m GATE_DEFAULT).lhs = Wire.gate u)) ∧
    gateOutDeg c u = 2 ∧
    (c.getD u GATE_DEFAULT).fn = GateFn.xorLike b

/-- At p>=3, the gate-0 mixed input has a false-blocked AND and a
    branching XOR as its other operand. This is the two-sided structure
    needed for the remaining consumer analysis. -/
theorem canonical40_p_ge_three_branching_gate0_mixed
    (c : Circuit) (hcan : Canonical40 c) (hno : NoInputAND c)
    (hp3 : 3 ≤ p c) :
    BranchingGate0Mixed c := by
  obtain ⟨i, j, u, m, t, s, bias,
      hi, _hj, _hij, h0shape, h0fn, hhas,
      hum, hmPos, hmt, ht, hshape,
      hblock, hread, huniq, hUdeg, hUfn⟩ :=
    canonical40_p_ge_three_forces_gate0_mixed_branching_xor
      c hcan hno hp3
  have h0read :
      (c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∨
      (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i := by
    rcases h0shape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  exact ⟨i, m, t, u, s, bias,
    hi, h0fn, h0read, hmPos, hmt, ht,
    hblock, hread, huniq, hum, hshape, hUdeg, hUfn⟩

/-- Combine the branching-source reduction with the independently forced
    degree-one mixed input; the latter is represented by its R1 bad witness. -/
theorem canonical40_p_ge_three_dual_frontier
    (c : Circuit) (hcan : Canonical40 c) (hno : NoInputAND c)
    (hp3 : 3 ≤ p c) :
    BranchingGate0Mixed c ∧
      (∃ k m : Nat, ∃ B : BadWitness c k,
        k < 4 ∧
        inpOutDeg c k = 1 ∧
        inputHasNonlinearConsumerB c k = true ∧
        IsDirectAndConsumerAt c k m ∧
        B.first = m) := by
  exact ⟨canonical40_p_ge_three_branching_gate0_mixed
      c hcan hno hp3,
    canonical40_p_ge_three_degree_one_bad_input
      c hcan hno hp3⟩

private theorem degree_one_other_of_d1_eq_two
    (c : Circuit)
    (hd1 : d1 c = 2)
    {k : Nat}
    (hk : k < 4)
    (hdk : inpOutDeg c k = 1) :
    ∃ j : Nat,
      j < 4 ∧ j ≠ k ∧ inpOutDeg c j = 1 := by
  obtain ⟨a, b, ha, hb, hab, hda, hdb⟩ :=
    degree_one_pair_of_d1_eq_two c hd1
  by_cases hka : k = a
  · subst k
    exact ⟨b, hb, Ne.symm hab, hdb⟩
  · by_cases hkb : k = b
    · subst k
      exact ⟨a, ha, hab, hda⟩
    · let ones :=
        (List.range 4).filter
          (fun q => decide (inpOutDeg c q = 1))
      have haMem : a ∈ ones := by
        apply List.mem_filter.mpr
        exact ⟨List.mem_range.mpr ha, by simp [hda]⟩
      have hbMem : b ∈ ones := by
        apply List.mem_filter.mpr
        exact ⟨List.mem_range.mpr hb, by simp [hdb]⟩
      have hkMem : k ∈ ones := by
        apply List.mem_filter.mpr
        exact ⟨List.mem_range.mpr hk, by simp [hdk]⟩
      have hthree : 3 ≤ ones.length :=
        L4R1Counting.list_length_ge_three_of_mem_pairwise
          haMem hbMem hkMem hab
          (by
            intro h
            exact hka h.symm)
          (by
            intro h
            exact hkb h.symm)
      have hlen : ones.length = d1 c := by
        rfl
      rw [hlen, hd1] at hthree
      omega

/-- In the p>=3 frontier, the other degree-one input has a private XOR
    path into the unique branching XOR source U of the gate-0 mixed AND.
    The mixed degree-one input itself is R1-bad and its first nonlinear
    gate is its unique direct AND consumer. -/
theorem canonical40_p_ge_three_good_input_enters_gate0_source
    (c : Circuit) (hcan : Canonical40 c) (hno : NoInputAND c)
    (hp3 : 3 ≤ p c) :
    ∃ i m t u k n j : Nat, ∃ s b : Bool,
      ∃ B : BadWitness c k,
        Nonempty (PrivateXorInto c j u) ∧
        i < 4 ∧
        (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike s ∧
        ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∨
         (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i) ∧
        0 < m ∧ m < t ∧ t < c.length ∧
        BlockedDirectAndAt c i m false ∧
        ReadsGateAt c t m ∧
        (∀ q : Nat,
          q < c.length →
          ReadsGateAt c q m →
          q = t) ∧
        u < m ∧
        (((c.getD m GATE_DEFAULT).lhs = Wire.inp i ∧
          (c.getD m GATE_DEFAULT).rhs = Wire.gate u) ∨
         ((c.getD m GATE_DEFAULT).rhs = Wire.inp i ∧
          (c.getD m GATE_DEFAULT).lhs = Wire.gate u)) ∧
        gateOutDeg c u = 2 ∧
        (c.getD u GATE_DEFAULT).fn = GateFn.xorLike b ∧
        k < 4 ∧ n < c.length ∧
        inpOutDeg c k = 1 ∧
        inputHasNonlinearConsumerB c k = true ∧
        IsDirectAndConsumerAt c k n ∧
        B.first = n ∧
        j < 4 ∧ j ≠ k ∧
        inpOutDeg c j = 1 := by
  obtain ⟨hbranch, hbad⟩ :=
    canonical40_p_ge_three_dual_frontier
      c hcan hno hp3
  rcases hbranch with
    ⟨i, m, t, u, s, b,
      hi, h0fn, h0read, hmPos, hmt, ht,
      hblock, hread, huniq, hum, hshape, hUdeg, hUfn⟩
  obtain ⟨k, n, B,
      hk, hdk, hpk, hdirect, hfirst⟩ := hbad
  have hd1eq2 : d1 c = 2 :=
    (canonical40_p_ge_three_exact_profile
      c hcan hno hp3).1
  obtain ⟨j, hj, hjk, hdj⟩ :=
    degree_one_other_of_d1_eq_two
      c hd1eq2 hk hdk
  have hmin :
      L4GraphReducedMinimal.LengthMinimalFor
        (MOD 3 0 4) c :=
    lengthMinimalFor_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hgoodOr :=
    L4R1Counting.two_degree_one_have_good
      0 (by omega) c hmin
      hk hj (by omega) hdk hdj
  have hnoGood : ¬ HasGoodBranch c k :=
    no_good_branch_of_degree_one_direct_and
      c hcan hdk hdirect
  have hgoodJ : HasGoodBranch c j := by
    rcases hgoodOr with hgoodK | hgoodJ
    · exact False.elim (hnoGood hgoodK)
    · exact hgoodJ
  obtain ⟨v, bias, Pv, hv, hfnV, hdegV⟩ := hgoodJ
  have hvMem : v ∈ L4R1Counting.bxPositions c :=
    L4R1Counting.good_branch_mem_bxPositions
      c bias Pv hv hfnV hdegV
  have hu : u < c.length := by omega
  have huMem : u ∈ L4R1Counting.bxPositions c := by
    unfold L4R1Counting.bxPositions
    have hUfn' :
        ((c[u]?).getD GATE_DEFAULT).fn =
          GateFn.xorLike b := by
      simpa only [List.getD_eq_getElem?_getD] using hUfn
    have hxor :
        isXorGateB ((c[u]?).getD GATE_DEFAULT) = true := by
      simp [isXorGateB, hUfn']
    have hdeg :
        decide (2 ≤ gateOutDeg c u) = true := by
      simp [hUdeg]
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hu, by simp [hxor, hdeg]⟩
  have hBXeq1 : BX c = 1 :=
    (canonical40_p_ge_three_exact_profile
      c hcan hno hp3).2.1
  have hlenBX :
      (L4R1Counting.bxPositions c).length = 1 := by
    rw [L4R1Counting.bxPositions_length]
    exact hBXeq1
  have hvu : v = u :=
    R1Star.mem_unique_of_length_one
      (L4R1Counting.bxPositions c)
      hlenBX hvMem huMem
  subst v
  exact ⟨i, m, t, u, k, n, j, s, b, B, ⟨Pv⟩,
    hi, h0fn, h0read, hmPos, hmt, ht,
    hblock, hread, huniq, hum, hshape, hUdeg, hUfn,
    hk, hdirect.1, hdk, hpk, hdirect, hfirst,
    hj, hjk, hdj⟩

end L4Parity
