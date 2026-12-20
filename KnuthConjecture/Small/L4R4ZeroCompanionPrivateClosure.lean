import KnuthConjecture.Small.L4R4ZeroCompanionPrivateANDProgress36
import KnuthConjecture.Small.L4R4ZeroCompanionRootSourceProgress31

set_option autoImplicit false
namespace L4R4SecondReaderAND
open L4Canonical
open L4Parity
open R1Star
open CircuitTwoBadBridge

/-- Output position forces the retained source to be the penultimate gate:
    every internal gate must be live, and the only gate after four is five. -/
theorem zero_companion_private_output_g_four
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (houtput : F.q + 1 = c.length) : F.g = 4 := by
  have hlen : c.length = 6 := hcan.1.2.2
  have hqFive : F.q = 5 := by omega
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hreadFour :
      (c.getD 5 GATE_DEFAULT).lhs = .gate 4 ∨
      (c.getD 5 GATE_DEFAULT).rhs = .gate 4 :=
    live_gate_four_is_read_by_five c hcan.1.1 hlen
      (hred.gates_live 4 (by omega))
  rw [← hqFive] at hreadFour
  rcases F.q_shape with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rcases hreadFour with hleft | hright
    · have hbad : Wire.inp F.v = Wire.gate 4 := hl.symm.trans hleft
      cases hbad
    · exact Wire.gate.inj (hr.symm.trans hright)
  · rcases hreadFour with hleft | hright
    · exact Wire.gate.inj (hl.symm.trans hleft)
    · have hbad : Wire.inp F.v = Wire.gate 4 := hr.symm.trans hright
      cases hbad

/-- A fixed value of k and v=0 still permit a two-bit MOD change:
    flip the two other distinct primary inputs u,w together. -/
private theorem private_output_mod_pair_witness
    {c : Circuit} (F : R4ZeroCompanionSourceFrontier40 c) (t : Bool) :
    let x : Nat → Bool := fun z => if z = F.k then t else false
    let y : Nat → Bool := fun z =>
      if z = F.k then t else if z = F.u ∨ z = F.w then true else false
    x F.k = t ∧ y F.k = t ∧
    x F.v = false ∧ y F.v = false ∧
    MOD 3 0 4 x ≠ MOD 3 0 4 y := by
  let x : Nat → Bool := fun z => if z = F.k then t else false
  let y : Nat → Bool := fun z =>
    if z = F.k then t else if z = F.u ∨ z = F.w then true else false
  change x F.k = t ∧ y F.k = t ∧
    x F.v = false ∧ y F.v = false ∧
    MOD 3 0 4 x ≠ MOD 3 0 4 y
  have hkw : F.k ≠ F.w := by
    rcases F.w_other with ⟨_, hw⟩ | ⟨_, hw⟩
    · simpa [hw] using F.k_ne_j
    · simpa [hw] using F.k_ne_i
  have huw : F.u ≠ F.w := by
    rcases F.w_other with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · rw [hu, hw]; exact F.ij_ne
    · rw [hu, hw]; exact F.ij_ne.symm
  have hxk : x F.k = t := by simp [x]
  have hyk : y F.k = t := by simp [y]
  have hxu : x F.u = false := by simp [x, F.k_ne_u.symm]
  have hxw : x F.w = false := by simp [x, hkw.symm]
  have hxv : x F.v = false := by simp [x, F.v_ne_k]
  have hyu : y F.u = true := by simp [y, F.k_ne_u.symm]
  have hyw : y F.w = true := by simp [y, hkw.symm]
  have hyv : y F.v = false := by
    simp [y, F.v_ne_k, F.v_ne_u, F.v_ne_w]
  have hcountX : popcountBelow 4 x = bitCountCut t := by
    rw [popcountBelow4_eq_named_cut x
      F.k_lt F.u_lt F.w_lt F.v_lt
      F.k_ne_u hkw F.v_ne_k.symm huw F.v_ne_u.symm F.v_ne_w.symm]
    simp [hxk, hxu, hxw, hxv, bitCountCut]
  have hcountY : popcountBelow 4 y = bitCountCut t + 2 := by
    rw [popcountBelow4_eq_named_cut y
      F.k_lt F.u_lt F.w_lt F.v_lt
      F.k_ne_u hkw F.v_ne_k.symm huw F.v_ne_u.symm F.v_ne_w.symm]
    simp [hyk, hyu, hyw, hyv, bitCountCut]
  refine ⟨hxk, hyk, hxv, hyv, ?_⟩
  cases t <;> simp [MOD, hcountX, hcountY, bitCountCut]

/-- The top AND cannot directly read k when the output XOR/AND reader
    has the genuine operands (v,gate 4).  On its blocking cofactor its
    value is constant, and the final gate sees only that constant and v,
    contradicting the previous two-other-input MOD witness. -/
theorem zero_companion_private_output_four_reads_k_impossible
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (houtput : F.q + 1 = c.length)
    (hgFour : F.g = 4)
    {a b cc : Bool}
    (hfourFn : (c.getD 4 GATE_DEFAULT).fn = .andLike a b cc)
    (hfourK : (c.getD 4 GATE_DEFAULT).lhs = .inp F.k ∨
      (c.getD 4 GATE_DEFAULT).rhs = .inp F.k) : False := by
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hlen : c.length = 6 := hcan.1.2.2
  have hfourLt : 4 < c.length := by omega
  have hlast : c.length - 1 = F.q := by omega
  have hpos : 0 < c.length := by omega
  rcases hfourK with hleft | hright
  · let x : Nat → Bool := fun z => if z = F.k then a else false
    let y : Nat → Bool := fun z =>
      if z = F.k then a else if z = F.u ∨ z = F.w then true else false
    obtain ⟨hxk, hyk, hxv, hyv, hmod⟩ :=
      private_output_mod_pair_witness F a
    have hinputKx : R1Star.computedWire c x (.inp F.k) = a := by
      simp [R1Star.computedWire, getWire, x]
    have hinputKy : R1Star.computedWire c y (.inp F.k) = a := by
      simp [R1Star.computedWire, getWire, y]
    have hfourX : gateValue c x 4 = cc := by
      rw [CircuitTwoBadBridge.gateValue_eval c hwf x hfourLt,
        hfourFn, hleft]
      rw [hinputKx]
      exact L4Parity.andLike_blocked_left a b cc _
    have hfourY : gateValue c y 4 = cc := by
      rw [CircuitTwoBadBridge.gateValue_eval c hwf y hfourLt,
        hfourFn, hleft]
      rw [hinputKy]
      exact L4Parity.andLike_blocked_left a b cc _
    have hxyv :
        R1Star.computedWire c x (.inp F.v) =
          R1Star.computedWire c y (.inp F.v) := by
      simpa only [R1Star.computedWire, getWire] using hxv.trans hyv.symm
    have hqSame : gateValue c x F.q = gateValue c y F.q := by
      rw [CircuitTwoBadBridge.gateValue_eval c hwf x F.q_lt,
        CircuitTwoBadBridge.gateValue_eval c hwf y F.q_lt]
      rcases F.q_shape with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · rw [hl, hr, hgFour]
        simp only [R1Star.computedWire_gate, hfourX, hfourY]
        rw [hxyv]
      · rw [hl, hr, hgFour]
        simp only [R1Star.computedWire_gate, hfourX, hfourY]
        rw [hxyv]
    apply hmod
    calc
      MOD 3 0 4 x = circuitOutput c x := (hcan.1.2.1 x).symm
      _ = gateValue c x F.q := by
        rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c x hpos,
          hlast]
      _ = gateValue c y F.q := hqSame
      _ = circuitOutput c y := by
        rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c y hpos,
          hlast]
      _ = MOD 3 0 4 y := hcan.1.2.1 y
  · let x : Nat → Bool := fun z => if z = F.k then b else false
    let y : Nat → Bool := fun z =>
      if z = F.k then b else if z = F.u ∨ z = F.w then true else false
    obtain ⟨hxk, hyk, hxv, hyv, hmod⟩ :=
      private_output_mod_pair_witness F b
    have hinputKx : R1Star.computedWire c x (.inp F.k) = b := by
      simp [R1Star.computedWire, getWire, x]
    have hinputKy : R1Star.computedWire c y (.inp F.k) = b := by
      simp [R1Star.computedWire, getWire, y]
    have hfourX : gateValue c x 4 = cc := by
      rw [CircuitTwoBadBridge.gateValue_eval c hwf x hfourLt,
        hfourFn, hright]
      rw [hinputKx]
      exact L4Parity.andLike_blocked_right a b cc _
    have hfourY : gateValue c y 4 = cc := by
      rw [CircuitTwoBadBridge.gateValue_eval c hwf y hfourLt,
        hfourFn, hright]
      rw [hinputKy]
      exact L4Parity.andLike_blocked_right a b cc _
    have hxyv :
        R1Star.computedWire c x (.inp F.v) =
          R1Star.computedWire c y (.inp F.v) := by
      simpa only [R1Star.computedWire, getWire] using hxv.trans hyv.symm
    have hqSame : gateValue c x F.q = gateValue c y F.q := by
      rw [CircuitTwoBadBridge.gateValue_eval c hwf x F.q_lt,
        CircuitTwoBadBridge.gateValue_eval c hwf y F.q_lt]
      rcases F.q_shape with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · rw [hl, hr, hgFour]
        simp only [R1Star.computedWire_gate, hfourX, hfourY]
        rw [hxyv]
      · rw [hl, hr, hgFour]
        simp only [R1Star.computedWire_gate, hfourX, hfourY]
        rw [hxyv]
    apply hmod
    calc
      MOD 3 0 4 x = circuitOutput c x := (hcan.1.2.1 x).symm
      _ = gateValue c x F.q := by
        rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c x hpos,
          hlast]
      _ = gateValue c y F.q := hqSame
      _ = circuitOutput c y := by
        rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c y hpos,
          hlast]
      _ = MOD 3 0 4 y := hcan.1.2.1 y

/-- The output-reader subcase is impossible. If q=5 then g=4. The saved
    bad input k cannot enter gate four directly by its blocked cofactor.
    Its first AND therefore occurs at gate three, with blocker at gate two.
    Gate two can only AND together the two retained raw-pair XOR signals;
    simultaneous complementation of u,v,w preserves this blocker but
    changes its weight-one cofactor to weight two, contradicting MOD40. -/
theorem zero_companion_private_output_impossible
    (c : Circuit) (hcan : Canonical40 c) (_hnoAnd : NoInputAND c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1)
    (houtput : F.q + 1 = c.length) : False := by
  have hlen : c.length = 6 := hcan.1.2.2
  have hqFive : F.q = 5 := by omega
  have hgFour : F.g = 4 :=
    zero_companion_private_output_g_four c hcan F houtput
  have huw : F.u ≠ F.w := by
    rcases F.w_other with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · rw [hu, hw]; exact F.ij_ne
    · rw [hu, hw]; exact F.ij_ne.symm
  have hqXor : ∃ qb : Bool,
      (c.getD F.q GATE_DEFAULT).fn = .xorLike qb := by
    cases hqFn : (c.getD F.q GATE_DEFAULT).fn with
    | xorLike qb => exact ⟨qb, rfl⟩
    | andLike a b cc =>
        exact False.elim
          (canonical40_output_AND_direct_input_impossible
            c hcan houtput F.v_lt F.u_lt F.w_lt
            F.v_ne_u F.v_ne_w huw hqFn F.q_reads_v)
  obtain ⟨qb, hqFn⟩ := hqXor
  obtain ⟨a4, b4, cc4, hfourFn⟩ :
      ∃ a b cc : Bool,
        (c.getD 4 GATE_DEFAULT).fn = .andLike a b cc := by
    rcases zero_companion_xor_source_budget c hcan F hqFn with
      hroot | ⟨a, b, cc, hfn⟩
    · exact False.elim (hpriv.1 hroot)
    · exact ⟨a, b, cc, by simpa only [hgFour] using hfn⟩
  obtain ⟨B⟩ := F.k_bad
  obtain ⟨_, _, _, _, hfirstReadsK⟩ :=
    zero_companion_third_xor_forces_raw_first_and c hcan F B hqFn
  have hfirstNeFour : B.first ≠ 4 := by
    intro heq
    have hfourReadsK :
        (c.getD 4 GATE_DEFAULT).lhs = .inp F.k ∨
        (c.getD 4 GATE_DEFAULT).rhs = .inp F.k := by
      simpa only [heq] using hfirstReadsK
    exact zero_companion_private_output_four_reads_k_impossible
      c hcan F houtput hgFour hfourFn hfourReadsK
  have hrootOne : F.root = 1 :=
    zero_companion_third_xor_forces_root_one c hcan F B hqFn
  obtain ⟨p, hp, hp0, hpRoot, hpQ, hpRead⟩ :=
    zero_companion_k_has_other_actual_reader c F
  have hpFirst : p = B.first :=
    R1Star.inp_reader_unique_of_outDeg_one
      c F.k p B.first F.k_deg hp B.first_lt hpRead hfirstReadsK
  have hfirstNeZero : B.first ≠ 0 := by
    intro h; exact hp0 (hpFirst.trans h)
  have hfirstNeOne : B.first ≠ 1 := by
    intro h
    apply hpRoot
    rw [hpFirst, h, hrootOne]
  have hfirstNeFive : B.first ≠ 5 := by
    intro h
    exact (zero_companion_bad_witness_first_ne_reader c hcan F B)
      (by omega)
  obtain ⟨r, hblocker, hrFirst, _⟩ :=
    bad_witness_blocker_is_earlier_gate c hcan F.k_lt B
  have hbadPair := zero_companion_bad_blocker_avoids_pair_xors c hcan F B
  have hrNeZero : r ≠ 0 := by
    intro h
    apply hbadPair.2
    simpa only [h] using hblocker
  have hrNeOne : r ≠ 1 := by
    intro h
    apply hbadPair.1
    simpa only [h, hrootOne] using hblocker
  have hfirstThree : B.first = 3 := by omega
  have hrTwo : r = 2 := by omega
  have hblockTwo : B.blocker = .gate 2 := by
    simpa only [hrTwo] using hblocker
  obtain ⟨a2, b2, cc2, htwoFn⟩ :=
    zero_companion_bad_blocker_and_of_third_xor
      c hcan F B hblockTwo (by omega : (2 : Nat) ≠ F.q) hqFn
  obtain ⟨s, hsBlock, _, hsCut⟩ :=
    zero_companion_bad_blocker_gate_source_cut c hcan F B
  have hsTwo : s = 2 := Wire.gate.inj (hsBlock.symm.trans hblockTwo)
  rcases hsCut with hsQ | ⟨d, e, hd, he⟩
  · omega
  · have htwoLt : 2 < c.length := by omega
    have hlocal := WFFrom_getD 0 c hcan.1.1 2 htwoLt
    have hdTwo : (c.getD 2 GATE_DEFAULT).lhs = .gate d := by
      simpa only [hsTwo] using hd
    have heTwo : (c.getD 2 GATE_DEFAULT).rhs = .gate e := by
      simpa only [hsTwo] using he
    have hdLt : d < 2 := by
      have hsrc := hlocal.1
      rw [hdTwo] at hsrc
      simpa [wireRefOk] using hsrc
    have heLt : e < 2 := by
      have hsrc := hlocal.2
      rw [heTwo] at hsrc
      simpa [wireRefOk] using hsrc
    have hred : L4ActualGraphCounts.GraphReduced 4 c :=
      L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
        0 (by omega) c hcan.1
    obtain ⟨_, _, hne⟩ :=
      L4FormulaUnrollBridge.graphReduced4_sources_valid_distinct
        c hcan.1.1 hred htwoLt
    have hde : d ≠ e := by
      intro heq
      apply hne
      rw [hdTwo, heTwo, heq]
    have hpair :
        (d = 0 ∧ e = F.root) ∨
        (d = F.root ∧ e = 0) := by omega
    apply zero_companion_bad_blocker_not_pair_xor_AND
      c hcan F B htwoLt hblockTwo htwoFn
    rcases hpair with ⟨hd0, heRoot⟩ | ⟨hdRoot, he0⟩
    · exact Or.inl
        ⟨by simpa [hd0] using hdTwo,
         by simpa [heRoot] using heTwo⟩
    · exact Or.inr
        ⟨by simpa [hdRoot] using hdTwo,
         by simpa [he0] using heTwo⟩

/-- After excluding q=5, the XOR-reader branch has only three literal
    source/reader index pairs.  This is arithmetic on the existing
    frontier indices, not an enumeration of circuits or gate wiring. -/
theorem zero_companion_private_internal_xor_positions
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1)
    (hinternal : F.q + 1 < c.length)
    {qb : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .xorLike qb) :
    F.root = 1 ∧
      ((F.q = 3 ∧ F.g = 2) ∨
       (F.q = 4 ∧ (F.g = 2 ∨ F.g = 3))) := by
  obtain ⟨B⟩ := F.k_bad
  have hrootOne : F.root = 1 :=
    zero_companion_third_xor_forces_root_one c hcan F B hqFn
  have hgNeOne : F.g ≠ 1 := by
    intro h
    apply hpriv.1
    rw [h, hrootOne]
  have hlen : c.length = 6 := hcan.1.2.2
  have hgPos : 0 < F.g := F.g_pos
  have hgBeforeQ : F.g < F.q := F.g_lt_q
  constructor
  · exact hrootOne
  · omega

/-- The private companion reader is genuinely internal. This is the
    currently obtained strict weakening of the requested impossibility. -/
theorem zero_companion_private_source_is_internal
    (c : Circuit) (hcan : Canonical40 c)
    (hnoAnd : NoInputAND c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1) :
    F.q + 1 < c.length := by
  apply Classical.byContradiction
  intro hnot
  have hlast : F.q + 1 = c.length := by
    have hlt : F.q < c.length := F.q_lt
    omega
  exact zero_companion_private_output_impossible
    c hcan hnoAnd F hpriv hlast

/-- In the q=3 third-XOR case the saved bad-input witness must be the
    gate-4 AND, and its independent blocker is exactly the actual q=3.
    In particular the companion's private source is gate 2. -/
theorem zero_companion_private_q_three_bad_path
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1)
    {qb : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .xorLike qb)
    (hqThree : F.q = 3) :
    F.root = 1 ∧ F.g = 2 ∧
      ∃ B : R1Star.BadWitness c F.k,
        B.first = 4 ∧ B.blocker = .gate F.q ∧
        (∃ a b cc : Bool,
          (c.getD 4 GATE_DEFAULT).fn = .andLike a b cc ∧
          ((c.getD 4 GATE_DEFAULT).lhs = .inp F.k ∨
           (c.getD 4 GATE_DEFAULT).rhs = .inp F.k)) := by
  obtain ⟨B⟩ := F.k_bad
  have hrootOne : F.root = 1 :=
    zero_companion_third_xor_forces_root_one c hcan F B hqFn
  have hgTwo : F.g = 2 := by
    have hgNotRoot : F.g ≠ F.root := hpriv.1
    have hgPos : 0 < F.g := F.g_pos
    have hgBefore : F.g < F.q := F.g_lt_q
    omega
  obtain ⟨a4, b4, cc4, hfirstFn, hfirstK⟩ :=
    zero_companion_third_xor_forces_raw_first_and c hcan F B hqFn
  have hfirstNotOutput : B.first + 1 ≠ c.length := by
    intro hout
    exact canonical40_output_AND_direct_input_impossible
      c hcan hout F.k_lt F.u_lt F.v_lt
      F.k_ne_u F.v_ne_k.symm F.v_ne_u.symm
      hfirstFn hfirstK
  obtain ⟨r, hblocker, hrFirst, _⟩ :=
    bad_witness_blocker_is_earlier_gate c hcan F.k_lt B
  have hpair := zero_companion_bad_blocker_avoids_pair_xors c hcan F B
  have hrNeZero : r ≠ 0 := by
    intro hrZero
    apply hpair.2
    simpa only [hrZero] using hblocker
  have hrNeOne : r ≠ 1 := by
    intro hrOne
    apply hpair.1
    simpa only [hrOne, hrootOne] using hblocker
  have hfirstNeThree : B.first ≠ 3 := by
    intro hfirstThree
    exact (zero_companion_bad_witness_first_ne_reader c hcan F B)
      (hfirstThree.trans hqThree.symm)
  have hfirstNeFive : B.first ≠ 5 := by
    intro hfirstFive
    apply hfirstNotOutput
    have hlen : c.length = 6 := hcan.1.2.2
    omega
  have hfirstFour : B.first = 4 := by
    have hfirstLt : B.first < c.length := B.first_lt
    have hlen : c.length = 6 := hcan.1.2.2
    omega
  have hrNeTwo : r ≠ 2 := by
    intro hrTwo
    apply zero_companion_bad_blocker_ne_companion_source c hcan F B
    rw [hblocker, hrTwo, hgTwo]
  have hrThree : r = 3 := by omega
  have hblockQ : B.blocker = .gate F.q := by
    simpa only [hrThree, hqThree] using hblocker
  refine ⟨hrootOne, hgTwo, B, hfirstFour, hblockQ, a4, b4, cc4, ?_, ?_⟩
  · simpa only [hfirstFour] using hfirstFn
  · simpa only [hfirstFour] using hfirstK

/-- The q=3 source (gate 2) has no available primary-input occurrence:
    u,w are exhausted at gates 0,1, v at 0,3, and k at the saved first
    AND (gate 4). Thus GraphReduced/WF force both gate-2 operands to be
    the two earlier, distinct raw-pair XOR outputs. -/
theorem zero_companion_private_q_three_source_pair
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1)
    {qb : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .xorLike qb)
    (hqThree : F.q = 3) :
    ∃ B : R1Star.BadWitness c F.k,
      B.first = 4 ∧ B.blocker = .gate F.q ∧
      ∃ a b cc : Bool,
        (c.getD 2 GATE_DEFAULT).fn = .andLike a b cc ∧
        (((c.getD 2 GATE_DEFAULT).lhs = .gate 0 ∧
           (c.getD 2 GATE_DEFAULT).rhs = .gate F.root) ∨
         ((c.getD 2 GATE_DEFAULT).lhs = .gate F.root ∧
           (c.getD 2 GATE_DEFAULT).rhs = .gate 0)) := by
  obtain ⟨hrootOne, hgTwo, B, hfirstFour, hblockQ,
      a4, b4, cc4, hfirstFn, hfirstK⟩ :=
    zero_companion_private_q_three_bad_path c hcan F hpriv hqFn hqThree
  obtain ⟨a2, b2, cc2, hgFn⟩ :
      ∃ a b cc : Bool,
        (c.getD 2 GATE_DEFAULT).fn = .andLike a b cc := by
    rcases zero_companion_xor_source_budget c hcan F hqFn with
      hroot | ⟨a, b, cc, hfn⟩
    · exact False.elim (hpriv.1 hroot)
    · exact ⟨a, b, cc, by simpa only [hgTwo] using hfn⟩
  have htwoLt : 2 < c.length := by
    have hlen : c.length = 6 := hcan.1.2.2
    omega
  obtain ⟨p, hp, hpRead, hreaders⟩ :=
    zero_companion_primary_reader_cut c F
  have hpFour : p = 4 := by
    have hfirstRead :
        (c.getD B.first GATE_DEFAULT).lhs = .inp F.k ∨
        (c.getD B.first GATE_DEFAULT).rhs = .inp F.k := by
      simpa only [hfirstFour] using hfirstK
    have hpFirst := R1Star.inp_reader_unique_of_outDeg_one
      c F.k p B.first F.k_deg hp B.first_lt hpRead hfirstRead
    omega
  have hkw : F.k ≠ F.w := by
    rcases F.w_other with ⟨_, hw⟩ | ⟨_, hw⟩
    · simpa [hw] using F.k_ne_j
    · simpa [hw] using F.k_ne_i
  have huw : F.u ≠ F.w := by
    rcases F.w_other with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · rw [hu, hw]; exact F.ij_ne
    · rw [hu, hw]; exact F.ij_ne.symm
  have hnoRaw : ∀ t : Nat, t < 4 →
      ((c.getD 2 GATE_DEFAULT).lhs = .inp t ∨
       (c.getD 2 GATE_DEFAULT).rhs = .inp t) → False := by
    intro t ht hread
    have hchoice : t = F.u ∨ t = F.v ∨ t = F.w ∨ t = F.k := by
      have hku := F.k_ne_u
      have hvu := F.v_ne_u
      have hvw := F.v_ne_w
      have hvk := F.v_ne_k
      have hboundU := F.u_lt
      have hboundV := F.v_lt
      have hboundW := F.w_lt
      have hboundK := F.k_lt
      omega
    have hcut := hreaders 2 htwoLt
    rcases hchoice with hu | hv | hw | hk
    · have hreadU :
          (c.getD 2 GATE_DEFAULT).lhs = .inp F.u ∨
          (c.getD 2 GATE_DEFAULT).rhs = .inp F.u := by
        simpa only [hu] using hread
      rcases hcut.1 hreadU with hzero | hroot
      · omega
      · omega
    · have hreadV :
          (c.getD 2 GATE_DEFAULT).lhs = .inp F.v ∨
          (c.getD 2 GATE_DEFAULT).rhs = .inp F.v := by
        simpa only [hv] using hread
      rcases hcut.2.1 hreadV with hzero | hq
      · omega
      · omega
    · have hreadW :
          (c.getD 2 GATE_DEFAULT).lhs = .inp F.w ∨
          (c.getD 2 GATE_DEFAULT).rhs = .inp F.w := by
        simpa only [hw] using hread
      have hbad := hcut.2.2.1 hreadW
      omega
    · have hreadK :
          (c.getD 2 GATE_DEFAULT).lhs = .inp F.k ∨
          (c.getD 2 GATE_DEFAULT).rhs = .inp F.k := by
        simpa only [hk] using hread
      have hbad := hcut.2.2.2 hreadK
      omega
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨hleftValid, hrightValid, hdistinct⟩ :=
    L4FormulaUnrollBridge.graphReduced4_sources_valid_distinct
      c hcan.1.1 hred htwoLt
  obtain ⟨d, hdLt, hdWire⟩ :
      ∃ d : Nat, d < 2 ∧
        (c.getD 2 GATE_DEFAULT).lhs = .gate d := by
    rcases L4R4ConeANDSemanticEscape.source4Before_shape
        2 _ hleftValid with
      ⟨t, ht, hraw⟩ | ⟨d, hd, hgate⟩
    · exact False.elim (hnoRaw t ht (Or.inl hraw))
    · exact ⟨d, hd, hgate⟩
  obtain ⟨e, heLt, heWire⟩ :
      ∃ e : Nat, e < 2 ∧
        (c.getD 2 GATE_DEFAULT).rhs = .gate e := by
    rcases L4R4ConeANDSemanticEscape.source4Before_shape
        2 _ hrightValid with
      ⟨t, ht, hraw⟩ | ⟨e, he, hgate⟩
    · exact False.elim (hnoRaw t ht (Or.inr hraw))
    · exact ⟨e, he, hgate⟩
  have hde : d ≠ e := by
    intro heq
    apply hdistinct
    rw [hdWire, heWire, heq]
  have hpair : (d = 0 ∧ e = 1) ∨ (d = 1 ∧ e = 0) := by omega
  refine ⟨B, hfirstFour, hblockQ, a2, b2, cc2, hgFn, ?_⟩
  rcases hpair with ⟨hd0, he1⟩ | ⟨hd1, he0⟩
  · exact Or.inl ⟨by simpa only [hd0] using hdWire,
      by simpa only [hrootOne, he1] using heWire⟩
  · exact Or.inr ⟨by simpa only [hrootOne, hd1] using hdWire,
      by simpa only [he0] using heWire⟩

/-- Both saved raw-pair XOR gates have fixed outputs when all three
    non-k named inputs are set to the same Boolean value.  Only the two
    named bias parameters are normalized below; no circuits are generated. -/
private theorem zero_companion_uniform_raw_pair_values
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c) (z : Bool) :
    let x : Nat → Bool := fun i => if i = F.k then false else z
    gateValue c x 0 = F.zeroBias ∧
      gateValue c x F.root = F.rootBias := by
  let x : Nat → Bool := fun i => if i = F.k then false else z
  change gateValue c x 0 = F.zeroBias ∧
    gateValue c x F.root = F.rootBias
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hzeroLt : 0 < c.length := by
    have hlen : c.length = 6 := hcan.1.2.2
    omega
  have hrootLt : F.root < c.length :=
    Nat.lt_trans (Nat.lt_succ_self F.root) F.root_lt
  have hxu : x F.u = z := by simp [x, F.k_ne_u.symm]
  have hxv : x F.v = z := by simp [x, F.v_ne_k]
  have hxi : x F.i = z := by simp [x, F.k_ne_i.symm]
  have hxj : x F.j = z := by simp [x, F.k_ne_j.symm]
  constructor
  · rw [CircuitTwoBadBridge.gateValue_eval c hwf x hzeroLt]
    rcases F.zero_shape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [F.zero_fn, hl, hr]
      change evalGate (.xorLike F.zeroBias) (x F.u) (x F.v) =
        F.zeroBias
      rw [hxu, hxv]
      cases z <;> cases F.zeroBias <;> rfl
    · rw [F.zero_fn, hl, hr]
      change evalGate (.xorLike F.zeroBias) (x F.v) (x F.u) =
        F.zeroBias
      rw [hxu, hxv]
      cases z <;> cases F.zeroBias <;> rfl
  · rw [CircuitTwoBadBridge.gateValue_eval c hwf x hrootLt,
      F.root_fn, F.root_l, F.root_r]
    change evalGate (.xorLike F.rootBias) (x F.i) (x F.j) =
      F.rootBias
    rw [hxi, hxj]
    cases z <;> cases F.rootBias <;> rfl

/-- In the forced q=3 shape, the private AND gate 2 is constant on the
    entire uniform-input 0/3 cofactor (k=0, u=v=w=z). The witness t
    is chosen according to the actual orientation of its two wires. -/
private theorem zero_companion_q_three_gate_two_uniform
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    {a b cc : Bool}
    (hfn : (c.getD 2 GATE_DEFAULT).fn = .andLike a b cc)
    (hpair :
      ((c.getD 2 GATE_DEFAULT).lhs = .gate 0 ∧
        (c.getD 2 GATE_DEFAULT).rhs = .gate F.root) ∨
      ((c.getD 2 GATE_DEFAULT).lhs = .gate F.root ∧
        (c.getD 2 GATE_DEFAULT).rhs = .gate 0)) :
    ∃ t : Bool, ∀ z : Bool,
      gateValue c (fun i => if i = F.k then false else z) 2 = t := by
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have htwoLt : 2 < c.length := by
    have hlen : c.length = 6 := hcan.1.2.2
    omega
  rcases hpair with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · refine ⟨evalGate (.andLike a b cc) F.zeroBias F.rootBias, ?_⟩
    intro z
    let x : Nat → Bool := fun i => if i = F.k then false else z
    obtain ⟨hzero, hroot⟩ :=
      zero_companion_uniform_raw_pair_values c hcan F z
    change gateValue c x 2 =
      evalGate (.andLike a b cc) F.zeroBias F.rootBias
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x htwoLt,
      hfn, hl, hr]
    change evalGate (.andLike a b cc)
      (gateValue c x 0) (gateValue c x F.root) =
        evalGate (.andLike a b cc) F.zeroBias F.rootBias
    rw [hzero, hroot]
  · refine ⟨evalGate (.andLike a b cc) F.rootBias F.zeroBias, ?_⟩
    intro z
    let x : Nat → Bool := fun i => if i = F.k then false else z
    obtain ⟨hzero, hroot⟩ :=
      zero_companion_uniform_raw_pair_values c hcan F z
    change gateValue c x 2 =
      evalGate (.andLike a b cc) F.rootBias F.zeroBias
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x htwoLt,
      hfn, hl, hr]
    change evalGate (.andLike a b cc)
      (gateValue c x F.root) (gateValue c x 0) =
        evalGate (.andLike a b cc) F.rootBias F.zeroBias
    rw [hzero, hroot]

/-- The q=3 branch is impossible without enumerating gate functions or
    circuits.  Its blocker q is v XOR a function of the two raw-pair
    parities. At k=0 and uniform u=v=w, those two parities and hence gate
    2 are constant, whereas q changes with the uniform bit. Thus one of
    the two non-singleton cofactors (weight 0 or 3) attains the blocker,
    contradicting the saved BadWitness obstruction. -/
theorem zero_companion_private_q_three_impossible
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1)
    {qb : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .xorLike qb)
    (hqThree : F.q = 3) : False := by
  obtain ⟨B, hfirstFour, hblockQ, a, b, cc, htwoFn, hpair⟩ :=
    zero_companion_private_q_three_source_pair
      c hcan F hpriv hqFn hqThree
  obtain ⟨t, hgateTwo⟩ :=
    zero_companion_q_three_gate_two_uniform c hcan F htwoFn hpair
  let z : Bool := xor (xor B.blockValue t) qb
  let x : Nat → Bool := fun i => if i = F.k then false else z
  have hxk : x F.k = false := by simp [x]
  have hxv : x F.v = z := by simp [x, F.v_ne_k]
  have hkw : F.k ≠ F.w := by
    rcases F.w_other with ⟨_, hw⟩ | ⟨_, hw⟩
    · simpa [hw] using F.k_ne_j
    · simpa [hw] using F.k_ne_i
  have hxu : x F.u = z := by simp [x, F.k_ne_u.symm]
  have hxw : x F.w = z := by simp [x, hkw.symm]
  have hnotOne :
      bitCountCut (x F.u) + bitCountCut (x F.v) +
        bitCountCut (x F.w) ≠ 1 := by
    rw [hxu, hxv, hxw]
    cases z <;> simp [bitCountCut]
  have hrootOne : F.root = 1 :=
    zero_companion_third_xor_forces_root_one c hcan F B hqFn
  have hgTwo : F.g = 2 := by
    have hgPos := F.g_pos
    have hgBefore := F.g_lt_q
    have hgNotRoot := hpriv.1
    omega
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hqBlock : R1Star.computedWire c x (.gate F.q) = B.blockValue := by
    rw [R1Star.computedWire_gate,
      CircuitTwoBadBridge.gateValue_eval c hwf x F.q_lt, hqFn]
    rcases F.q_shape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr, hgTwo]
      change evalGate (.xorLike qb) (x F.v) (gateValue c x 2) =
        B.blockValue
      rw [hxv, hgateTwo z]
      cases hb : B.blockValue <;> cases ht : t <;> cases hqb : qb <;>
        simp [evalGate, z, hb, ht, hqb]
    · rw [hl, hr, hgTwo]
      change evalGate (.xorLike qb) (gateValue c x 2) (x F.v) =
        B.blockValue
      rw [hxv, hgateTwo z]
      cases hb : B.blockValue <;> cases ht : t <;> cases hqb : qb <;>
        simp [evalGate, z, hb, ht, hqb]
  have hnotBlock :=
    zero_companion_bad_blocker_avoids_nonone c hcan F B x hxk hnotOne
  apply hnotBlock
  rw [hblockQ]
  exact hqBlock

/-- For the last possible internal third-XOR reader q=4, the saved
    bad-input AND must be at 3 and its independent blocker at 2. The
    private source is then gate 3; the blocker is the AND of both raw-pair
    parities, which was already excluded by its singleton cofactor. -/
theorem zero_companion_private_q_four_impossible
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1)
    {qb : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .xorLike qb)
    (hqFour : F.q = 4) : False := by
  obtain ⟨B⟩ := F.k_bad
  have hrootOne : F.root = 1 :=
    zero_companion_third_xor_forces_root_one c hcan F B hqFn
  obtain ⟨fa, fb, fc, hfirstFn, hfirstK⟩ :=
    zero_companion_third_xor_forces_raw_first_and c hcan F B hqFn
  have hfirstNotOutput : B.first + 1 ≠ c.length := by
    intro hout
    exact canonical40_output_AND_direct_input_impossible
      c hcan hout F.k_lt F.u_lt F.v_lt
      F.k_ne_u F.v_ne_k.symm F.v_ne_u.symm
      hfirstFn hfirstK
  obtain ⟨r, hblocker, hrFirst, _⟩ :=
    bad_witness_blocker_is_earlier_gate c hcan F.k_lt B
  have hpairAvoid := zero_companion_bad_blocker_avoids_pair_xors c hcan F B
  have hrNeZero : r ≠ 0 := by
    intro hrZero
    apply hpairAvoid.2
    simpa only [hrZero] using hblocker
  have hrNeOne : r ≠ 1 := by
    intro hrOne
    apply hpairAvoid.1
    simpa only [hrOne, hrootOne] using hblocker
  have hfirstNeFour : B.first ≠ 4 := by
    intro heq
    exact (zero_companion_bad_witness_first_ne_reader c hcan F B)
      (heq.trans hqFour.symm)
  have hfirstNeFive : B.first ≠ 5 := by
    intro heq
    apply hfirstNotOutput
    have hlen : c.length = 6 := hcan.1.2.2
    omega
  have hfirstThree : B.first = 3 := by
    have hlen : c.length = 6 := hcan.1.2.2
    have hfirstLt := B.first_lt
    omega
  have hrTwo : r = 2 := by omega
  have hblockTwo : B.blocker = .gate 2 := by
    simpa only [hrTwo] using hblocker
  have hgThree : F.g = 3 := by
    have hsourceNotTwo : F.g ≠ 2 := by
      intro hgTwo
      apply zero_companion_bad_blocker_ne_companion_source c hcan F B
      rw [hblockTwo, hgTwo]
    have hgPos := F.g_pos
    have hgBefore := F.g_lt_q
    have hgNotRoot := hpriv.1
    omega
  obtain ⟨a2, b2, cc2, htwoFn⟩ :=
    zero_companion_bad_blocker_and_of_third_xor
      c hcan F B hblockTwo (by omega : (2 : Nat) ≠ F.q) hqFn
  obtain ⟨s, hsBlock, _, hsCut⟩ :=
    zero_companion_bad_blocker_gate_source_cut c hcan F B
  have hsTwo : s = 2 := Wire.gate.inj (hsBlock.symm.trans hblockTwo)
  rcases hsCut with hsQ | ⟨d, e, hd, he⟩
  · omega
  · have hlen : c.length = 6 := hcan.1.2.2
    have htwoLt : 2 < c.length := by omega
    have hlocal := WFFrom_getD 0 c hcan.1.1 2 htwoLt
    have hdTwo : (c.getD 2 GATE_DEFAULT).lhs = .gate d := by
      simpa only [hsTwo] using hd
    have heTwo : (c.getD 2 GATE_DEFAULT).rhs = .gate e := by
      simpa only [hsTwo] using he
    have hdLt : d < 2 := by
      have hsrc := hlocal.1
      rw [hdTwo] at hsrc
      simpa [wireRefOk] using hsrc
    have heLt : e < 2 := by
      have hsrc := hlocal.2
      rw [heTwo] at hsrc
      simpa [wireRefOk] using hsrc
    have hred : L4ActualGraphCounts.GraphReduced 4 c :=
      L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
        0 (by omega) c hcan.1
    obtain ⟨_, _, hne⟩ :=
      L4FormulaUnrollBridge.graphReduced4_sources_valid_distinct
        c hcan.1.1 hred htwoLt
    have hde : d ≠ e := by
      intro heq
      apply hne
      rw [hdTwo, heTwo, heq]
    have hpair :
        (d = 0 ∧ e = F.root) ∨
        (d = F.root ∧ e = 0) := by omega
    apply zero_companion_bad_blocker_not_pair_xor_AND
      c hcan F B htwoLt hblockTwo htwoFn
    rcases hpair with ⟨hd0, heRoot⟩ | ⟨hdRoot, he0⟩
    · exact Or.inl
        ⟨by simpa [hd0] using hdTwo,
         by simpa [heRoot] using heTwo⟩
    · exact Or.inr
        ⟨by simpa [hdRoot] using hdTwo,
         by simpa [he0] using heTwo⟩

/-- Structural XOR branch closure: q=5 is excluded by the existing
    output theorem, q=3 and q=4 by the two same-certificate arguments.
    No conclusion is drawn about an AND-valued reader q. -/
theorem zero_companion_private_xor_reader_impossible
    (c : Circuit) (hcan : Canonical40 c)
    (hnoAnd : NoInputAND c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1)
    {qb : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .xorLike qb) : False := by
  have hinternal : F.q + 1 < c.length :=
    zero_companion_private_source_is_internal c hcan hnoAnd F hpriv
  obtain ⟨hrootOne, hpositions⟩ :=
    zero_companion_private_internal_xor_positions
      c hcan F hpriv hinternal hqFn
  rcases hpositions with ⟨hqThree, hgTwo⟩ | ⟨hqFour, hgShape⟩
  · exact zero_companion_private_q_three_impossible
      c hcan F hpriv hqFn hqThree
  · exact zero_companion_private_q_four_impossible
      c hcan F hpriv hqFn hqFour

/-- Strict residual restriction on the same saved certificate: its
    actual companion reader is necessarily an internal AND. -/
theorem zero_companion_private_reader_and
    (c : Circuit) (hcan : Canonical40 c)
    (hnoAnd : NoInputAND c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1) :
    F.q + 1 < c.length ∧
      ∃ a b cc : Bool,
        (c.getD F.q GATE_DEFAULT).fn = .andLike a b cc := by
  have hinternal :=
    zero_companion_private_source_is_internal c hcan hnoAnd F hpriv
  refine ⟨hinternal, ?_⟩
  cases hqFn : (c.getD F.q GATE_DEFAULT).fn with
  | andLike a b cc => exact ⟨a, b, cc, rfl⟩
  | xorLike qb =>
      exact False.elim
        (zero_companion_private_xor_reader_impossible
          c hcan hnoAnd F hpriv hqFn)

/-- The private source cannot be the direct predecessor of the AND reader
through gate zero: the saved input/blocker structure would erase a MOD
change on the fixed-v cofactor. -/
theorem zero_companion_private_and_source_avoids_zero
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1)
    {a b cc : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .andLike a b cc) :
    ¬ CircuitTwoBadBridge.gateReads c F.g (.gate 0) := by
  intro hfeed
  exact zero_companion_private_and_zero_feeds_source_impossible
    c hcan F hpriv hfeed hqFn

/-- If the retained private source is gate three and has no syntactic
k-path, its two operands must be gates one and two in some order. -/
theorem zero_companion_private_and_three_pair_sources
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1)
    (hgThree : F.g = 3)
    (hnoK : ¬ R1Star.SynDepends c F.k (.gate F.g))
    {a b cc : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .andLike a b cc) :
    ((c.getD F.g GATE_DEFAULT).lhs = .gate 1 ∧
     (c.getD F.g GATE_DEFAULT).rhs = .gate 2) ∨
    ((c.getD F.g GATE_DEFAULT).lhs = .gate 2 ∧
     (c.getD F.g GATE_DEFAULT).rhs = .gate 1) := by
  have hnoZero : ¬ CircuitTwoBadBridge.gateReads c F.g (.gate 0) :=
    zero_companion_private_and_source_avoids_zero
      c hcan F hpriv hqFn
  have hnoNamed := zero_companion_private_source_no_named_raw_operands
    c F hpriv
  have hnoRaw : ∀ t : Nat, t < 4 →
      ¬ CircuitTwoBadBridge.gateReads c F.g (.inp t) := by
    intro t ht hread
    have hcase : t = F.u ∨ t = F.v ∨ t = F.w ∨ t = F.k := by
      have hu := F.u_lt
      have hv := F.v_lt
      have hw := F.w_lt
      have hk := F.k_lt
      have hvu := F.v_ne_u
      have hvw := F.v_ne_w
      have hvk := F.v_ne_k
      have hku := F.k_ne_u
      have huw : F.u ≠ F.w := by
        rcases F.w_other with ⟨hui, hwj⟩ | ⟨huj, hwi⟩
        · rw [hui, hwj]
          exact F.ij_ne
        · rw [huj, hwi]
          exact F.ij_ne.symm
      have hkw : F.k ≠ F.w := by
        rcases F.w_other with ⟨_, h⟩ | ⟨_, h⟩
        · simpa [h] using F.k_ne_j
        · simpa [h] using F.k_ne_i
      omega
    rcases hcase with hu | hv | hw | hk
    · subst t
      exact hnoNamed.1 hread
    · subst t
      exact hnoNamed.2.1 hread
    · subst t
      exact hnoNamed.2.2 hread
    · subst t
      apply hnoK
      rcases hread with hl | hr
      · apply R1Star.SynDepends.gate_l
        rw [hl]
        exact R1Star.SynDepends.inp
      · apply R1Star.SynDepends.gate_r
        rw [hr]
        exact R1Star.SynDepends.inp
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hgLt : F.g < c.length := Nat.lt_trans F.g_lt_q F.q_lt
  obtain ⟨hleftValid, hrightValid, hdistinct⟩ :=
    L4FormulaUnrollBridge.graphReduced4_sources_valid_distinct
      c hcan.1.1 hred hgLt
  have hsource (z : Wire)
      (hz : CircuitTwoBadBridge.gateReads c F.g z)
      (hvalid : L4FormulaUnrollBridge.Source4Before 3 z) :
      z = .gate 1 ∨ z = .gate 2 := by
    rcases L4R4ConeANDSemanticEscape.source4Before_shape
        3 z hvalid with ⟨t, ht, hraw⟩ | ⟨d, hd, hgate⟩
    · exact False.elim (hnoRaw t ht (by rw [hraw] at hz; exact hz))
    · have hdNotZero : d ≠ 0 := by
        intro hdZero
        apply hnoZero
        rw [hgate, hdZero] at hz
        exact hz
      have hdOneOrTwo : d = 1 ∨ d = 2 := by omega
      rcases hdOneOrTwo with hdOne | hdTwo
      · exact Or.inl (by simpa only [hdOne] using hgate)
      · exact Or.inr (by simpa only [hdTwo] using hgate)
  have hleft : (c.getD F.g GATE_DEFAULT).lhs = .gate 1 ∨
      (c.getD F.g GATE_DEFAULT).lhs = .gate 2 := by
    apply hsource _ (Or.inl rfl)
    simpa only [hgThree] using hleftValid
  have hright : (c.getD F.g GATE_DEFAULT).rhs = .gate 1 ∨
      (c.getD F.g GATE_DEFAULT).rhs = .gate 2 := by
    apply hsource _ (Or.inr rfl)
    simpa only [hgThree] using hrightValid
  rcases hleft with hlOne | hlTwo
  · rcases hright with hrOne | hrTwo
    · exact False.elim (hdistinct (hlOne.trans hrOne.symm))
    · exact Or.inl ⟨hlOne, hrTwo⟩
  · rcases hright with hrOne | hrTwo
    · exact Or.inr ⟨hlTwo, hrOne⟩
    · exact False.elim (hdistinct (hlTwo.trans hrTwo.symm))

/-- In the q=4, g=3 residual profile, gate three's two inputs are gates
one and two. Their dependence on k would then propagate to g, so the saved
BadWitness forces the unique raw k-reader to be the output AND, impossible. -/
theorem zero_companion_private_and_four_impossible
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1)
    (B : R1Star.BadWitness c F.k)
    (hqFour : F.q = 4) (hgThree : F.g = 3)
    (hfirstFive : B.first = 5)
    (hnoK : ¬ R1Star.SynDepends c F.k (.gate F.g))
    {a b cc : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .andLike a b cc) : False := by
  have hpair := zero_companion_private_and_three_pair_sources
    c hcan F hpriv hgThree hnoK hqFn
  have hfeedOne : CircuitTwoBadBridge.gateReads c F.g (.gate 1) := by
    rcases hpair with ⟨hl, _⟩ | ⟨_, hr⟩
    · exact Or.inl hl
    · exact Or.inr hr
  have hfeedTwo : CircuitTwoBadBridge.gateReads c F.g (.gate 2) := by
    rcases hpair with ⟨_, hr⟩ | ⟨hl, _⟩
    · exact Or.inr hr
    · exact Or.inl hl
  have hnoVia (r : Nat)
      (hfeed : CircuitTwoBadBridge.gateReads c F.g (.gate r))
      (hread : CircuitTwoBadBridge.gateReads c r (.inp F.k)) : False := by
    have hdepR : R1Star.SynDepends c F.k (.gate r) := by
      rcases hread with hl | hr
      · apply R1Star.SynDepends.gate_l
        rw [hl]
        exact R1Star.SynDepends.inp
      · apply R1Star.SynDepends.gate_r
        rw [hr]
        exact R1Star.SynDepends.inp
    apply hnoK
    rcases hfeed with hl | hr
    · apply R1Star.SynDepends.gate_l
      rw [hl]
      exact hdepR
    · apply R1Star.SynDepends.gate_r
      rw [hr]
      exact hdepR
  have hnoRawG : ¬ CircuitTwoBadBridge.gateReads c F.g (.inp F.k) := by
    intro hread
    apply hnoK
    rcases hread with hl | hr
    · apply R1Star.SynDepends.gate_l
      rw [hl]
      exact R1Star.SynDepends.inp
    · apply R1Star.SynDepends.gate_r
      rw [hr]
      exact R1Star.SynDepends.inp
  have hnoRawZero : ¬ CircuitTwoBadBridge.gateReads c 0 (.inp F.k) := by
    intro hread
    rcases F.zero_shape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rcases hread with h | h
      · have heq : F.u = F.k := Wire.inp.inj (hl.symm.trans h)
        exact F.k_ne_u heq.symm
      · have heq : F.v = F.k := Wire.inp.inj (hr.symm.trans h)
        exact F.v_ne_k heq
    · rcases hread with h | h
      · have heq : F.v = F.k := Wire.inp.inj (hl.symm.trans h)
        exact F.v_ne_k heq
      · have heq : F.u = F.k := Wire.inp.inj (hr.symm.trans h)
        exact F.k_ne_u heq.symm
  have hnoRawQ : ¬ CircuitTwoBadBridge.gateReads c F.q (.inp F.k) := by
    intro hread
    rcases F.q_shape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rcases hread with h | h
      · have heq : F.v = F.k := Wire.inp.inj (hl.symm.trans h)
        exact F.v_ne_k heq
      · have heq : Wire.gate F.g = Wire.inp F.k := hr.symm.trans h
        cases heq
    · rcases hread with h | h
      · have heq : Wire.gate F.g = Wire.inp F.k := hl.symm.trans h
        cases heq
      · have heq : F.v = F.k := Wire.inp.inj (hr.symm.trans h)
        exact F.v_ne_k heq
  have hnoEarlier (r : Nat) (hr : r < 5) :
      ¬ CircuitTwoBadBridge.gateReads c r (.inp F.k) := by
    intro hread
    have hrCases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hrCases with hr0 | hr1 | hr2 | hr3 | hr4
    · rw [hr0] at hread
      exact hnoRawZero hread
    · rw [hr1] at hread
      exact hnoVia 1 hfeedOne hread
    · rw [hr2] at hread
      exact hnoVia 2 hfeedTwo hread
    · rw [hr3, ← hgThree] at hread
      exact hnoRawG hread
    · rw [hr4, ← hqFour] at hread
      exact hnoRawQ hread
  obtain ⟨p, hpLt, hpRead, _⟩ := zero_companion_primary_reader_cut c F
  have hpFive : p = 5 := by
    apply Classical.byContradiction
    intro hn
    have hlen : c.length = 6 := hcan.1.2.2
    exact hnoEarlier p (by omega) hpRead
  obtain ⟨aa, bb, dd, hfirstFn⟩ := B.first_nonlinear
  have houtput : 5 + 1 = c.length := by
    have hlen : c.length = 6 := hcan.1.2.2
    omega
  have hfnFive : (c.getD 5 GATE_DEFAULT).fn = .andLike aa bb dd := by
    simpa only [hfirstFive] using hfirstFn
  have hreadsFive : (c.getD 5 GATE_DEFAULT).lhs = .inp F.k ∨
      (c.getD 5 GATE_DEFAULT).rhs = .inp F.k := by
    simpa only [hpFive] using hpRead
  exact canonical40_output_AND_direct_input_impossible
    c hcan houtput F.k_lt F.u_lt F.v_lt
    F.k_ne_u F.v_ne_k.symm F.v_ne_u.symm hfnFive hreadsFive

/-- The AND-reader residual has a rigid positional profile.  Its source has
two distinct positive gate inputs, so it starts at index three; the reader
is therefore gate four.  The saved BadWitness blocker is then forced to be
that reader itself, and its first nonlinear gate is the output. -/
theorem zero_companion_private_remaining_and_profile
    (c : Circuit) (hcan : Canonical40 c)
    (hnoAnd : NoInputAND c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1)
    {a b cc : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .andLike a b cc) :
    ∃ B : R1Star.BadWitness c F.k,
      F.q = 4 ∧ F.g = 3 ∧ (F.root = 1 ∨ F.root = 2) ∧
      B.first = 5 ∧ B.blocker = .gate F.q ∧
      ¬ R1Star.SynDepends c F.k (.gate F.g) := by
  obtain ⟨d, e, hdPos, hdLt, hePos, heLt, hde, _, _⟩ :=
    zero_companion_private_and_source_has_two_positive_gate_inputs
      c hcan F hpriv hqFn
  have hgMin : 3 ≤ F.g := by omega
  have hlen : c.length = 6 := hcan.1.2.2
  have hqInternal :=
    (zero_companion_private_reader_and c hcan hnoAnd F hpriv).1
  have hgq : F.g < F.q := F.g_lt_q
  have hqBound : F.q ≤ 4 := by omega
  have hqFour : F.q = 4 := by omega
  have hgThree : F.g = 3 := by omega
  have hrootLt : F.root + 1 < c.length := F.root_lt
  have hrootPos : 0 < F.root := F.root_pos
  have hqNeRoot : F.q ≠ F.root := F.q_ne_root
  have hrootNeThree : F.root ≠ 3 := by
    intro heq
    apply hpriv.1
    omega
  have hrootShape : F.root = 1 ∨ F.root = 2 := by
    have hrootBound : F.root ≤ 4 := by omega
    have hrootNeFour : F.root ≠ 4 := by
      intro heq
      apply F.q_ne_root
      omega
    omega
  obtain ⟨B⟩ := F.k_bad
  obtain ⟨r, hblocker, hrFirst, _⟩ :=
    bad_witness_blocker_is_earlier_gate c hcan F.k_lt B
  have hblockBound :=
    zero_companion_bad_gate_blocker_not_pre_reader c hcan F B hblocker
  have hfirstFive : B.first = 5 := by
    have hfirstLt := B.first_lt
    omega
  have hrFour : r = 4 := by omega
  have hblockerQ : B.blocker = .gate F.q := by
    rw [hfirstFive] at hrFirst
    have : r = F.q := by omega
    simpa [this] using hblocker
  have hnoK := zero_companion_private_and_source_independent_k
    c hcan F hqFn
  exact ⟨B, hqFour, hgThree, hrootShape, hfirstFive,
    hblockerQ, hnoK⟩

/-- The remaining private-source branch is impossible.  The same saved
frontier and BadWitness force gate three to read gates one and two, while
the first nonlinear consumer of k must be the output AND, contradicting
the canonical output restriction. -/
theorem zero_companion_private_source_impossible
    (c : Circuit) (hcan : Canonical40 c)
    (hnoAnd : NoInputAND c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1) : False := by
  obtain ⟨_, a, b, cc, hqFn⟩ :=
    zero_companion_private_reader_and c hcan hnoAnd F hpriv
  obtain ⟨B, hqFour, hgThree, _hrootShape, hfirstFive,
      _hblockerQ, hnoK⟩ :=
    zero_companion_private_remaining_and_profile
      c hcan hnoAnd F hpriv hqFn
  exact zero_companion_private_and_four_impossible
    c hcan F hpriv B hqFour hgThree hfirstFive hnoK hqFn

end L4R4SecondReaderAND
