import KnuthConjecture.Small.L4R4PrimaryExtractionNext
import KnuthConjecture.Small.L4R4ZeroCompanionRootSourceProgress

set_option autoImplicit false
namespace L4R4SecondReaderAND
open L4Canonical
open L4Parity
open R1Star
open CircuitTwoBadBridge

/-- The two chosen inputs agree at k.  Toggling only two OTHER named
primary inputs takes total weight 0 -> 2 or 1 -> 3, so MOD40 changes
for either fixed polarity of k. -/
private theorem mod40_fixed_k_two_other_witness
    {k u v : Nat} (hk : k < 4) (hu : u < 4) (hv : v < 4)
    (hku : k ≠ u) (hkv : k ≠ v) (huv : u ≠ v)
    (t : Bool) :
    let x : Nat → Bool := fun z => if z = k then t else false
    let y : Nat → Bool := fun z =>
      if z = k then t else if z = u ∨ z = v then true else false
    x k = t ∧ y k = t ∧ MOD 3 0 4 x ≠ MOD 3 0 4 y := by
  let x : Nat → Bool := fun z => if z = k then t else false
  let y : Nat → Bool :=
    fun z => if z = k then t else if z = u ∨ z = v then true else false
  change x k = t ∧ y k = t ∧ MOD 3 0 4 x ≠ MOD 3 0 4 y
  constructor
  · simp [x]
  constructor
  · simp [y]
  let w := 6 - (k + u + v)
  have hw : w < 4 ∧ w ≠ k ∧ w ≠ u ∧ w ≠ v := by
    dsimp [w]
    omega
  have hwk : w ≠ k := hw.2.1
  have hwu : w ≠ u := hw.2.2.1
  have hwv : w ≠ v := hw.2.2.2
  have hcountX : popcountBelow 4 x = bitCountCut t := by
    rw [popcountBelow4_eq_named_cut x hk hu hv hw.1
      hku hkv hwk.symm huv hwu.symm hwv.symm]
    simp [x, bitCountCut, hku.symm, hkv.symm, hwk]
  have hcountY : popcountBelow 4 y = bitCountCut t + 2 := by
    rw [popcountBelow4_eq_named_cut y hk hu hv hw.1
      hku hkv hwk.symm huv hwu.symm hwv.symm]
    simp [y, bitCountCut, hku.symm, hkv.symm, hwk, hwu, hwv, huv]
  cases t <;> simp [MOD, hcountX, hcountY, bitCountCut]

/-- No six-gate circuit computing MOD40 can have an output AND whose
one operand is a primary input k. The type of its other operand is
unrestricted. This lemma concerns the actual last gate, not an arbitrary
formal polynomial or a symbolic predecessor. -/
theorem canonical40_output_AND_direct_input_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {p k u v : Nat} {a b cc : Bool}
    (houtput : p + 1 = c.length)
    (hk : k < 4) (hu : u < 4) (hv : v < 4)
    (hku : k ≠ u) (hkv : k ≠ v) (huv : u ≠ v)
    (hfn : (c.getD p GATE_DEFAULT).fn = .andLike a b cc)
    (hreads : (c.getD p GATE_DEFAULT).lhs = .inp k ∨
      (c.getD p GATE_DEFAULT).rhs = .inp k) : False := by
  have hp : p < c.length := by omega
  have hpos : 0 < c.length := by omega
  have hlast : c.length - 1 = p := by omega
  have hwf : WF c := by simpa [WF] using hcan.1.1
  rcases hreads with hleft | hright
  · let x : Nat → Bool := fun z => if z = k then a else false
    let y : Nat → Bool := fun z =>
      if z = k then a else if z = u ∨ z = v then true else false
    have hwitness : x k = a ∧ y k = a ∧
        MOD 3 0 4 x ≠ MOD 3 0 4 y := by
      simpa only [x, y] using
        (mod40_fixed_k_two_other_witness hk hu hv hku hkv huv a)
    obtain ⟨hxk, hyk, hmod⟩ := hwitness
    have houtputX : circuitOutput c x = cc := by
      rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c x hpos,
          hlast, CircuitTwoBadBridge.gateValue_eval c hwf x hp,
          hfn, hleft]
      change evalGate (.andLike a b cc) (x k)
        (R1Star.computedWire c x (c.getD p GATE_DEFAULT).rhs) = cc
      rw [hxk]
      exact L4Parity.andLike_blocked_left a b cc _
    have houtputY : circuitOutput c y = cc := by
      rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c y hpos,
          hlast, CircuitTwoBadBridge.gateValue_eval c hwf y hp,
          hfn, hleft]
      change evalGate (.andLike a b cc) (y k)
        (R1Star.computedWire c y (c.getD p GATE_DEFAULT).rhs) = cc
      rw [hyk]
      exact L4Parity.andLike_blocked_left a b cc _
    exact hmod ((hcan.1.2.1 x).symm.trans
      (houtputX.trans (houtputY.symm.trans (hcan.1.2.1 y))))
  · let x : Nat → Bool := fun z => if z = k then b else false
    let y : Nat → Bool := fun z =>
      if z = k then b else if z = u ∨ z = v then true else false
    have hwitness : x k = b ∧ y k = b ∧
        MOD 3 0 4 x ≠ MOD 3 0 4 y := by
      simpa only [x, y] using
        (mod40_fixed_k_two_other_witness hk hu hv hku hkv huv b)
    obtain ⟨hxk, hyk, hmod⟩ := hwitness
    have houtputX : circuitOutput c x = cc := by
      rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c x hpos,
          hlast, CircuitTwoBadBridge.gateValue_eval c hwf x hp,
          hfn, hright]
      change evalGate (.andLike a b cc)
        (R1Star.computedWire c x (c.getD p GATE_DEFAULT).lhs) (x k) = cc
      rw [hxk]
      exact L4Parity.andLike_blocked_right a b cc _
    have houtputY : circuitOutput c y = cc := by
      rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c y hpos,
          hlast, CircuitTwoBadBridge.gateValue_eval c hwf y hp,
          hfn, hright]
      change evalGate (.andLike a b cc)
        (R1Star.computedWire c y (c.getD p GATE_DEFAULT).lhs) (y k) = cc
      rw [hyk]
      exact L4Parity.andLike_blocked_right a b cc _
    exact hmod ((hcan.1.2.1 x).symm.trans
      (houtputX.trans (houtputY.symm.trans (hcan.1.2.1 y))))

/-- The old r/first index trichotomy reduces to its unique internal case;
this still carries exactly the same F, B, q and r witnesses. -/
theorem zero_companion_root_source_first_four_blocker_three
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hgroot : F.g = F.root) :
    ∃ (B : R1Star.BadWitness c F.k),
      ∃ (qb : Bool), ∃ (r : Nat),
      ∃ (a b cc : Bool), ∃ (d e : Nat),
      F.root = 1 ∧ B.first = 4 ∧ r = 3 ∧
      (c.getD F.q GATE_DEFAULT).fn = .xorLike qb ∧
      B.blocker = .gate r ∧ r ≠ F.q ∧
      (c.getD r GATE_DEFAULT).fn = .andLike a b cc ∧
      (c.getD r GATE_DEFAULT).lhs = .gate d ∧
      (c.getD r GATE_DEFAULT).rhs = .gate e := by
  obtain ⟨B, qb, r, a, b, cc, d, e,
      hrootOne, hqFn, hblocker, hrLarge, hrFirst,
      hfirstLarge, hfirstC, hposition, hrq,
      hrFn, hrL, hrR⟩ :=
    zero_companion_root_source_bad_path_after_gate_two c hcan F hgroot
  obtain ⟨fa, fb, fc, hfirstFn, hfirstK⟩ :=
    zero_companion_third_xor_forces_raw_first_and c hcan F B hqFn
  have hnotLast : B.first + 1 ≠ c.length := by
    intro hlast
    exact canonical40_output_AND_direct_input_impossible
      c hcan hlast F.k_lt F.u_lt F.v_lt
      F.k_ne_u F.v_ne_k.symm F.v_ne_u.symm
      hfirstFn hfirstK
  have hlenSix : c.length = 6 := hcan.1.2.2
  have hfirstFour : B.first = 4 := by omega
  have hrThree : r = 3 := by omega
  exact ⟨B, qb, r, a, b, cc, d, e,
    hrootOne, hfirstFour, hrThree,
    hqFn, hblocker, hrq, hrFn, hrL, hrR⟩

/-- In the unique 2/3/4 positional configuration, gate 3 consumes the
actual companion XOR q=2 and exactly one of the two raw-pair XOR outputs.
The pair (gate 0, retained root) is excluded by the already proved
bad-witness cofactor obstruction. -/
theorem zero_companion_root_source_gate_three_pair_shape
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hgroot : F.g = F.root) :
    ∃ (B : R1Star.BadWitness c F.k), ∃ (a b cc : Bool),
      F.root = 1 ∧ F.q = 2 ∧ B.first = 4 ∧
      B.blocker = .gate 3 ∧
      (c.getD 3 GATE_DEFAULT).fn = .andLike a b cc ∧
      (((c.getD 3 GATE_DEFAULT).lhs = .gate F.q ∧
        (c.getD 3 GATE_DEFAULT).rhs = .gate 0) ∨
       ((c.getD 3 GATE_DEFAULT).lhs = .gate 0 ∧
        (c.getD 3 GATE_DEFAULT).rhs = .gate F.q) ∨
       ((c.getD 3 GATE_DEFAULT).lhs = .gate F.q ∧
        (c.getD 3 GATE_DEFAULT).rhs = .gate F.root) ∨
       ((c.getD 3 GATE_DEFAULT).lhs = .gate F.root ∧
        (c.getD 3 GATE_DEFAULT).rhs = .gate F.q)) := by
  obtain ⟨B, _qb, r, a, b, cc, d, e,
      hrootOne, hfirstFour, hrThree, hqFn,
      hblocker, hrq, hrFn, hrL, hrR⟩ :=
    zero_companion_root_source_first_four_blocker_three c hcan F hgroot
  have hqInternal : F.q + 1 < c.length :=
    L4R4PrimaryExtractionNext.zero_companion_root_source_is_internal
      c hcan F hgroot
  have hqTwo : F.q = 2 := by
    have hqNe0 : F.q ≠ 0 := F.q_ne_zero
    have hqNe1 : F.q ≠ 1 := by
      rw [← hrootOne]
      exact F.q_ne_root
    have hqNe3 : F.q ≠ 3 := by
      intro hq3
      apply hrq
      rw [hrThree, hq3]
    have hqNe4 : F.q ≠ 4 := by
      intro hq4
      exact (zero_companion_bad_witness_first_ne_reader c hcan F B)
        (hfirstFour.trans hq4.symm)
    have hlenSix : c.length = 6 := hcan.1.2.2
    omega
  have hrC : r < c.length := by omega
  have href := WFFrom_getD 0 c hcan.1.1 r hrC
  have hd : d < r := by
    have hs := href.1
    rw [hrL] at hs
    simpa [wireRefOk] using hs
  have he : e < r := by
    have hs := href.2
    rw [hrR] at hs
    simpa [wireRefOk] using hs
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨_, _, hne⟩ :=
    L4FormulaUnrollBridge.graphReduced4_sources_valid_distinct
      c hcan.1.1 hred hrC
  have hde : d ≠ e := by
    intro h
    apply hne
    rw [hrL, hrR, h]
  have hnotZeroRoot :
      ¬ ((d = 0 ∧ e = 1) ∨ (d = 1 ∧ e = 0)) := by
    intro h
    apply zero_companion_bad_blocker_not_pair_xor_AND
      c hcan F B hrC hblocker hrFn
    rcases h with ⟨hd0, he1⟩ | ⟨hd1, he0⟩
    · exact Or.inl ⟨by simpa [hd0] using hrL,
          by simpa [hrootOne, he1] using hrR⟩
    · exact Or.inr ⟨by simpa [hrootOne, hd1] using hrL,
          by simpa [he0] using hrR⟩
  have hpair :
      (d = 0 ∧ e = 2) ∨ (d = 2 ∧ e = 0) ∨
      (d = 1 ∧ e = 2) ∨ (d = 2 ∧ e = 1) := by
    omega
  have hthreeFn :
      (c.getD 3 GATE_DEFAULT).fn = .andLike a b cc := by
    simpa [hrThree] using hrFn
  have hthreeL : (c.getD 3 GATE_DEFAULT).lhs = .gate d := by
    simpa [hrThree] using hrL
  have hthreeR : (c.getD 3 GATE_DEFAULT).rhs = .gate e := by
    simpa [hrThree] using hrR
  refine ⟨B, a, b, cc, hrootOne, hqTwo, hfirstFour, ?_, ?_, ?_⟩
  · simpa [hrThree] using hblocker
  · exact hthreeFn
  · rcases hpair with h02 | h20 | h12 | h21
    · exact Or.inr (Or.inl ⟨by simpa [h02.1] using hthreeL,
        by simpa [hqTwo, h02.2] using hthreeR⟩)
    · exact Or.inl ⟨by simpa [hqTwo, h20.1] using hthreeL,
        by simpa [h20.2] using hthreeR⟩
    · exact Or.inr (Or.inr (Or.inr
        ⟨by simpa [hrootOne, h12.1] using hthreeL,
         by simpa [hqTwo, h12.2] using hthreeR⟩))
    · exact Or.inr (Or.inr (Or.inl
        ⟨by simpa [hqTwo, h21.1] using hthreeL,
         by simpa [hrootOne, h21.2] using hthreeR⟩))

/-- If a last gate combines a fixed-to-cc gate four with an earlier raw
XOR(i,j), it cannot compute MOD40.  The last gate's kind is unrestricted.
The blocking fact is assumed only at the ACTUAL gate four, not at arbitrary
prior histories. -/
private theorem MOD40_output_of_fixed_four_and_raw_xor_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {k i j p : Nat} {t cc bias : Bool}
    (hk : k < 4) (hi : i < 4) (hj : j < 4)
    (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j)
    (hp : p < c.length)
    (hpFn : (c.getD p GATE_DEFAULT).fn = .xorLike bias)
    (hpL : (c.getD p GATE_DEFAULT).lhs = .inp i)
    (hpR : (c.getD p GATE_DEFAULT).rhs = .inp j)
    (hfix : ∀ x : Nat → Bool, x k = t → gateValue c x 4 = cc)
    (hout :
      ((c.getD 5 GATE_DEFAULT).lhs = .gate 4 ∧
       (c.getD 5 GATE_DEFAULT).rhs = .gate p) ∨
      ((c.getD 5 GATE_DEFAULT).lhs = .gate p ∧
       (c.getD 5 GATE_DEFAULT).rhs = .gate 4)) : False := by
  let x : Nat → Bool := fun z => if z = k then t else false
  let y : Nat → Bool := fun z =>
    if z = k then t else if z = i ∨ z = j then true else false
  have hwitness : x k = t ∧ y k = t ∧ MOD 3 0 4 x ≠ MOD 3 0 4 y := by
    simpa only [x, y] using
      (mod40_fixed_k_two_other_witness hk hi hj hki hkj hij t)
  obtain ⟨hxk, hyk, hmod⟩ := hwitness
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hlen : c.length = 6 := hcan.1.2.2
  have hlast : c.length - 1 = 5 := by omega
  have hfive : 5 < c.length := by omega
  have hpx : gateValue c x p = gateValue c y p := by
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x hp,
        CircuitTwoBadBridge.gateValue_eval c hwf y hp,
        hpFn, hpL, hpR]
    change evalGate (.xorLike bias) (x i) (x j) =
      evalGate (.xorLike bias) (y i) (y j)
    have hxi : x i = false := by simp [x, hki.symm]
    have hxj : x j = false := by simp [x, hkj.symm]
    have hyi : y i = true := by simp [y, hki.symm]
    have hyj : y j = true := by simp [y, hkj.symm, hij.symm]
    rw [hxi, hxj, hyi, hyj]
    cases bias <;> rfl
  have hfourx : gateValue c x 4 = cc := hfix x hxk
  have hfource : gateValue c y 4 = cc := hfix y hyk
  have hlastEq : gateValue c x 5 = gateValue c y 5 := by
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x hfive,
        CircuitTwoBadBridge.gateValue_eval c hwf y hfive]
    rcases hout with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · rw [hL, hR]
      simp only [R1Star.computedWire_gate, hfourx, hfource, hpx]
    · rw [hL, hR]
      simp only [R1Star.computedWire_gate, hfourx, hfource, hpx]
  have houtput : circuitOutput c x = circuitOutput c y := by
    rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c x (by omega),
        CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c y (by omega),
        hlast]
    exact hlastEq
  exact hmod ((hcan.1.2.1 x).symm.trans
    (houtput.trans (hcan.1.2.1 y)))

/-- The concrete remaining output shape is impossible regardless of the
polarities of gate four and the Boolean operation at gate five. The pair
(i,j) can be the actual two raw inputs of gate zero OR the retained root. -/
theorem MOD40_output_gate_four_AND_with_k_and_raw_xor_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {k i j p : Nat} {a b cc bias : Bool}
    (hk : k < 4) (hi : i < 4) (hj : j < 4)
    (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j)
    (hp : p < c.length)
    (hpFn : (c.getD p GATE_DEFAULT).fn = .xorLike bias)
    (hpL : (c.getD p GATE_DEFAULT).lhs = .inp i)
    (hpR : (c.getD p GATE_DEFAULT).rhs = .inp j)
    (hfourFn : (c.getD 4 GATE_DEFAULT).fn = .andLike a b cc)
    (hfourReadsK : (c.getD 4 GATE_DEFAULT).lhs = .inp k ∨
      (c.getD 4 GATE_DEFAULT).rhs = .inp k)
    (hout :
      ((c.getD 5 GATE_DEFAULT).lhs = .gate 4 ∧
       (c.getD 5 GATE_DEFAULT).rhs = .gate p) ∨
      ((c.getD 5 GATE_DEFAULT).lhs = .gate p ∧
       (c.getD 5 GATE_DEFAULT).rhs = .gate 4)) : False := by
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hlen : c.length = 6 := hcan.1.2.2
  have hfour : 4 < c.length := by omega
  rcases hfourReadsK with hleft | hright
  · apply MOD40_output_of_fixed_four_and_raw_xor_impossible
      c hcan hk hi hj hki hkj hij hp hpFn hpL hpR
      (t := a) (cc := cc) (bias := bias)
      (hfix := ?_) hout
    intro x hxk
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x hfour,
        hfourFn, hleft]
    change evalGate (.andLike a b cc) (x k)
      (R1Star.computedWire c x (c.getD 4 GATE_DEFAULT).rhs) = cc
    rw [hxk]
    exact L4Parity.andLike_blocked_left a b cc _
  · apply MOD40_output_of_fixed_four_and_raw_xor_impossible
      c hcan hk hi hj hki hkj hij hp hpFn hpL hpR
      (t := b) (cc := cc) (bias := bias)
      (hfix := ?_) hout
    intro x hxk
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x hfour,
        hfourFn, hright]
    change evalGate (.andLike a b cc)
      (R1Star.computedWire c x (c.getD 4 GATE_DEFAULT).lhs)
      (x k) = cc
    rw [hxk]
    exact L4Parity.andLike_blocked_right a b cc _

/-- For the SAME saved zero-companion certificate, either potential output
shape is impossible.  In particular, no new second-reader or BadWitness
extractor is invoked.  The output shape is deliberately a genuine remaining
premise; its graph-theoretic derivation is not smuggled into this lemma. -/
theorem zero_companion_root_source_output_pair_impossible
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hgroot : F.g = F.root)
    (hout :
      (((c.getD 5 GATE_DEFAULT).lhs = .gate 4 ∧
        (c.getD 5 GATE_DEFAULT).rhs = .gate F.root) ∨
       ((c.getD 5 GATE_DEFAULT).lhs = .gate F.root ∧
        (c.getD 5 GATE_DEFAULT).rhs = .gate 4)) ∨
      (((c.getD 5 GATE_DEFAULT).lhs = .gate 4 ∧
        (c.getD 5 GATE_DEFAULT).rhs = .gate 0) ∨
       ((c.getD 5 GATE_DEFAULT).lhs = .gate 0 ∧
        (c.getD 5 GATE_DEFAULT).rhs = .gate 4))) : False := by
  obtain ⟨B, qb, r, a3, b3, cc3, d, e,
      _hrootOne, hfirstFour, _hrThree, hqFn,
      _hblocker, _hrq, _hrFn, _hrL, _hrR⟩ :=
    zero_companion_root_source_first_four_blocker_three
      c hcan F hgroot
  obtain ⟨a4, b4, cc4, hfirstFn, hfirstReadK⟩ :=
    zero_companion_third_xor_forces_raw_first_and
      c hcan F B hqFn
  have hfourFn : (c.getD 4 GATE_DEFAULT).fn =
      .andLike a4 b4 cc4 := by
    simpa only [hfirstFour] using hfirstFn
  have hfourK : (c.getD 4 GATE_DEFAULT).lhs = .inp F.k ∨
      (c.getD 4 GATE_DEFAULT).rhs = .inp F.k := by
    simpa only [hfirstFour] using hfirstReadK
  have hrootC : F.root < c.length :=
    Nat.lt_trans (Nat.lt_succ_self F.root) F.root_lt
  rcases hout with hrootOut | hzeroOut
  · exact MOD40_output_gate_four_AND_with_k_and_raw_xor_impossible
      c hcan F.k_lt F.i_lt F.j_lt
      F.k_ne_i F.k_ne_j F.ij_ne
      hrootC F.root_fn F.root_l F.root_r
      hfourFn hfourK hrootOut
  · have hzeroC : (0 : Nat) < c.length :=
      Nat.lt_trans F.root_pos hrootC
    rcases F.zero_shape with hzeroUV | hzeroVU
    · exact MOD40_output_gate_four_AND_with_k_and_raw_xor_impossible
        c hcan F.k_lt F.u_lt F.v_lt
        F.k_ne_u F.v_ne_k.symm F.v_ne_u.symm
        hzeroC F.zero_fn hzeroUV.1 hzeroUV.2
        hfourFn hfourK hzeroOut
    · exact MOD40_output_gate_four_AND_with_k_and_raw_xor_impossible
        c hcan F.k_lt F.v_lt F.u_lt
        F.v_ne_k.symm F.k_ne_u F.v_ne_u
        hzeroC F.zero_fn hzeroVU.1 hzeroVU.2
        hfourFn hfourK hzeroOut

end L4R4SecondReaderAND
