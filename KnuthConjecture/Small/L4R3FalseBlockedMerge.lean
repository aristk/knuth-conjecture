import KnuthConjecture.Small.L4R3FalseBlockedCore

set_option autoImplicit false
namespace L4R3FalseBlockedMerge
open L4Canonical
open L4R3Antichain
open L4R3CascadeLength
open L4R3RestrictionBridge
open L4R3TrueBlockedOutput
open L4R3FalseBlockedCore
open L4SixGateActualSlack

private theorem gate_eq_of_wire_gate_eq {q1 q2 : Nat}
    (h : Wire.gate q1 = Wire.gate q2) : q1 = q2 := by
  injection h

private theorem constant_of_two_gate_reads
    (c : Circuit) (hwf : WFFrom 0 c) {q1 q2 r : Nat} (hr : r < c.length)
    (b1 b2 : Bool)
    (hb1 : ∀ x : Nat → Bool, (runCircuitAux x [] c).getD q1 false = b1)
    (hb2 : ∀ x : Nat → Bool, (runCircuitAux x [] c).getD q2 false = b2)
    (hL : (c.get ⟨r, hr⟩).lhs = Wire.gate q1)
    (hR : (c.get ⟨r, hr⟩).rhs = Wire.gate q2) :
    ∃ bR : Bool, ∀ x : Nat → Bool, (runCircuitAux x [] c).getD r false = bR := by
  refine ⟨evalGate (c.get ⟨r, hr⟩).fn b1 b2, ?_⟩
  intro x
  rw [runCircuitAux_getD_self x c hwf r hr]
  rw [hL, hR]
  change
    evalGate
        (c.get ⟨r, hr⟩).fn
        ((runCircuitAux x [] c).getD q1 false)
        ((runCircuitAux x [] c).getD q2 false) =
      _
  rw [hb1 x, hb2 x]

theorem two_constant_reads_gate_constant
    (c : Circuit)
    (hwf : WFFrom 0 c)
    {q1 q2 r : Nat}
    (hr : r < c.length)
    (hq12 : q1 ≠ q2)
    (hb1 :
      ∃ b1 : Bool,
        ∀ x : Nat → Bool,
          (runCircuitAux x [] c).getD
            q1 false = b1)
    (hb2 :
      ∃ b2 : Bool,
        ∀ x : Nat → Bool,
          (runCircuitAux x [] c).getD
            q2 false = b2)
    (hread1 : ReadsGateAt c r q1)
    (hread2 : ReadsGateAt c r q2) :
    ∃ bR : Bool,
      ∀ x : Nat → Bool,
        (runCircuitAux x [] c).getD
          r false = bR := by
  rcases hb1 with ⟨b1, hb1⟩
  rcases hb2 with ⟨b2, hb2⟩
  have hget :
      c.getD r GATE_DEFAULT =
        c.get ⟨r, hr⟩ :=
    L4R3EliminationAdapter.getD_eq_get_of_lt
      c r hr GATE_DEFAULT
  have hread1' :
      (c.get ⟨r, hr⟩).lhs =
          Wire.gate q1 ∨
      (c.get ⟨r, hr⟩).rhs =
          Wire.gate q1 := by
    unfold ReadsGateAt at hread1
    rwa [← hget]
  have hread2' :
      (c.get ⟨r, hr⟩).lhs =
          Wire.gate q2 ∨
      (c.get ⟨r, hr⟩).rhs =
          Wire.gate q2 := by
    unfold ReadsGateAt at hread2
    rwa [← hget]
  rcases hread1' with h1L | h1R
  · rcases hread2' with h2L | h2R
    · exact absurd (gate_eq_of_wire_gate_eq (h1L.symm.trans h2L)) hq12
    · exact constant_of_two_gate_reads c hwf hr b1 b2 hb1 hb2 h1L h2R
  · rcases hread2' with h2L | h2R
    · exact constant_of_two_gate_reads c hwf hr b2 b1 hb2 hb1 h2L h1R
    · exact absurd (gate_eq_of_wire_gate_eq (h1R.symm.trans h2R)) hq12

theorem four_degen_merge_length
    (c : Circuit)
    (hwf : WFFrom 0 c)
    {q1 q2 r s : Nat}
    (_hq1 : q1 < c.length)
    (_hq2 : q2 < c.length)
    (_hr : r < c.length)
    (hs : s < c.length)
    (hq1r : q1 < r)
    (hq2r : q2 < r)
    (hrs : r < s)
    (hq12 : q1 ≠ q2)
    (hq1Int : q1 + 1 < c.length)
    (hq2Int : q2 + 1 < c.length)
    (hrInt : r + 1 < c.length)
    (hsInt : s + 1 < c.length)
    (hdq1 : DegenAllX c q1)
    (hdq2 : DegenAllX c q2)
    (hdr : DegenAllX c r)
    (hds : DegenAllX c s) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x =
          circuitOutput c x) ∧
      d.length + 4 = c.length := by
  obtain
    ⟨c1, hwf1, _hmu1, hrun1,
      hlen1, _hc1⟩ :=
    eliminate_step_allX
      c hwf s hs hds
  have hq1' : q1 < c1.length := by omega
  have hq2' : q2 < c1.length := by omega
  have hr' : r < c1.length := by omega
  have hq1Int' :
      q1 + 1 < c1.length := by omega
  have hq2Int' :
      q2 + 1 < c1.length := by omega
  have hrInt' :
      r + 1 < c1.length := by omega
  have hdq1' :
      DegenAllX c1 q1 :=
    DegenAllX_transport
      c c1 s q1
      (by omega) hrun1 hdq1
  have hdq2' :
      DegenAllX c1 q2 :=
    DegenAllX_transport
      c c1 s q2
      (by omega) hrun1 hdq2
  have hdr' :
      DegenAllX c1 r :=
    DegenAllX_transport
      c c1 s r
      hrs hrun1 hdr
  obtain
    ⟨d, hwfD, houtD, hlenD⟩ :=
    eliminate3_allX_length
      c1 hwf1
      q1 q2 r
      hq1r
      hq1' hq2' hr'
      hq12
      (by omega)
      hq1Int' hq2Int' hrInt'
      hdq1' hdq2' hdr'
  refine ⟨d, hwfD, ?_, by omega⟩
  intro x
  rw [houtD x]
  unfold circuitOutput
  rw [hrun1 x]
  exact
    removeAt_getLastD_eq_of_ne_last
      (runCircuitAux x [] c)
      false s
      (by
        rw [runCircuitAux_length]
        exact hsInt)

theorem false_blocked_common_output_impossible
    (c : Circuit)
    (hcan : Canonical40 c)
    {i q1 q2 r : Nat}
    (hi : i < 4)
    (hq1 :
      BlockedDirectAndAt c i q1 false)
    (hq2 :
      BlockedDirectAndAt c i q2 false)
    (hq12 : q1 ≠ q2)
    (hr : r < c.length)
    (hread1 : ReadsGateAt c r q1)
    (hread2 : ReadsGateAt c r q2)
    (hrOut : r + 1 = c.length) :
    False := by
  let fixed := fixInput i false c
  let s := restrictCircuit4 i false c
  have hwfS :
      WFFrom 0 s :=
    WFFrom_restrictCircuit4
      0 i false c hcan.1.1
  have hlenS :
      s.length = 6 := by
    rw [restrictCircuit4_length,
        hcan.1.2.2]
  have hcompS :
      ∀ x : Nat → Bool,
        circuitOutput s x =
          MOD 3 0 3 x :=
    restrictCircuit4_false_computes_r0
      c hcan.1.2.1 hi
  obtain ⟨b1, hb1Fixed⟩ :=
    blockedDirectAnd_constant_after_fix
      c hcan.1.1 hq1
  obtain ⟨b2, hb2Fixed⟩ :=
    blockedDirectAnd_constant_after_fix
      c hcan.1.1 hq2
  have hb1 :
      ∀ x : Nat → Bool,
        (runCircuitAux x [] s).getD
            q1 false = b1 := by
    unfold s restrictCircuit4
    exact constantGate_dropCircuit4
      i hb1Fixed
  have hb2 :
      ∀ x : Nat → Bool,
        (runCircuitAux x [] s).getD
            q2 false = b2 := by
    unfold s restrictCircuit4
    exact constantGate_dropCircuit4
      i hb2Fixed
  have hread1Fixed :
      ReadsGateAt fixed r q1 :=
    fixInput_preserves_gate_read
      c i false hr hread1
  have hread2Fixed :
      ReadsGateAt fixed r q2 :=
    fixInput_preserves_gate_read
      c i false hr hread2
  have hread1S :
      ReadsGateAt s r q1 := by
    unfold s restrictCircuit4
    exact
      dropCircuit4_preserves_gate_read
        i
        (by
          simpa [fixInput_length] using hr)
        hread1Fixed
  have hread2S :
      ReadsGateAt s r q2 := by
    unfold s restrictCircuit4
    exact
      dropCircuit4_preserves_gate_read
        i
        (by
          simpa [fixInput_length] using hr)
        hread2Fixed
  have hrS : r < s.length := by
    rw [hlenS]
    rw [hcan.1.2.2] at hr
    exact hr
  obtain ⟨bR, hbR⟩ :=
    two_constant_reads_gate_constant
      s hwfS hrS hq12
      ⟨b1, hb1⟩ ⟨b2, hb2⟩
      hread1S hread2S
  have hrOutS :
      r + 1 = s.length := by
    rw [hlenS]
    rw [hcan.1.2.2] at hrOut
    exact hrOut
  have hpos : 0 < s.length := by
    rw [hlenS]
    omega
  obtain ⟨x, hx⟩ :=
    (mod3_3_not_const_nor_proj
      0 (by omega)).1 bR
  apply hx
  calc
    MOD 3 0 3 x =
        circuitOutput s x :=
      (hcompS x).symm
    _ =
        (runCircuitAux x [] s).getD
          r false :=
      circuitOutput_eq_getD_of_last
        s x hpos hrOutS
    _ = bR := hbR x

theorem false_blocked_common_internal_next_internal_impossible
    (c : Circuit)
    (hcan : Canonical40 c)
    {i q1 q2 r sPos : Nat}
    (hi : i < 4)
    (hq1 :
      BlockedDirectAndAt c i q1 false)
    (hq2 :
      BlockedDirectAndAt c i q2 false)
    (hq12 : q1 ≠ q2)
    (hr : r < c.length)
    (hread1 : ReadsGateAt c r q1)
    (hread2 : ReadsGateAt c r q2)
    (_hrInt : r + 1 < c.length)
    (hs : sPos < c.length)
    (hreadS : ReadsGateAt c sPos r)
    (hsInt : sPos + 1 < c.length) :
    False := by
  have hq1Direct :=
    BlockedDirectAndAt.isDirect hq1
  have hq2Direct :=
    BlockedDirectAndAt.isDirect hq2
  have hq1Int :=
    canonical40_direct_and_not_output
      c hcan hi hq1Direct
  have hq2Int :=
    canonical40_direct_and_not_output
      c hcan hi hq2Direct
  have hwfC : WF c := by
    simpa [WF] using hcan.1.1
  have hq1r :
      q1 < r :=
    CircuitTwoBadBridge.lt_of_gateReads_gate
      c hwfC hr hread1
  have hq2r :
      q2 < r :=
    CircuitTwoBadBridge.lt_of_gateReads_gate
      c hwfC hr hread2
  have hrs :
      r < sPos :=
    CircuitTwoBadBridge.lt_of_gateReads_gate
      c hwfC hs hreadS
  let fixed := fixInput i false c
  let t := restrictCircuit4 i false c
  have hwfT :
      WFFrom 0 t :=
    WFFrom_restrictCircuit4
      0 i false c hcan.1.1
  have hlenT :
      t.length = 6 := by
    rw [restrictCircuit4_length,
        hcan.1.2.2]
  have hcompT :
      ∀ x : Nat → Bool,
        circuitOutput t x =
          MOD 3 0 3 x :=
    restrictCircuit4_false_computes_r0
      c hcan.1.2.1 hi
  obtain ⟨b1, hb1Fixed⟩ :=
    blockedDirectAnd_constant_after_fix
      c hcan.1.1 hq1
  obtain ⟨b2, hb2Fixed⟩ :=
    blockedDirectAnd_constant_after_fix
      c hcan.1.1 hq2
  have hb1 :
      ∀ x : Nat → Bool,
        (runCircuitAux x [] t).getD
            q1 false = b1 := by
    unfold t restrictCircuit4
    exact constantGate_dropCircuit4
      i hb1Fixed
  have hb2 :
      ∀ x : Nat → Bool,
        (runCircuitAux x [] t).getD
            q2 false = b2 := by
    unfold t restrictCircuit4
    exact constantGate_dropCircuit4
      i hb2Fixed
  have hread1T :
      ReadsGateAt t r q1 := by
    unfold t restrictCircuit4
    exact
      dropCircuit4_preserves_gate_read
        i
        (by
          simpa [fixInput_length] using hr)
        (fixInput_preserves_gate_read
          c i false hr hread1)
  have hread2T :
      ReadsGateAt t r q2 := by
    unfold t restrictCircuit4
    exact
      dropCircuit4_preserves_gate_read
        i
        (by
          simpa [fixInput_length] using hr)
        (fixInput_preserves_gate_read
          c i false hr hread2)
  have hreadST :
      ReadsGateAt t sPos r := by
    unfold t restrictCircuit4
    exact
      dropCircuit4_preserves_gate_read
        i
        (by
          simpa [fixInput_length] using hs)
        (fixInput_preserves_gate_read
          c i false hs hreadS)
  have hrT : r < t.length := by
    rw [hlenT]
    rw [hcan.1.2.2] at hr
    exact hr
  have hsT : sPos < t.length := by
    rw [hlenT]
    rw [hcan.1.2.2] at hs
    exact hs
  obtain ⟨bR, hbR⟩ :=
    two_constant_reads_gate_constant
      t hwfT hrT hq12
      ⟨b1, hb1⟩ ⟨b2, hb2⟩
      hread1T hread2T
  have hgetS :
      t.getD sPos GATE_DEFAULT =
        t.get ⟨sPos, hsT⟩ :=
    L4R3EliminationAdapter.getD_eq_get_of_lt
      t sPos hsT GATE_DEFAULT
  have hrefS :
      (t.get ⟨sPos, hsT⟩).lhs =
          Wire.gate r ∨
      (t.get ⟨sPos, hsT⟩).rhs =
          Wire.gate r := by
    unfold ReadsGateAt at hreadST
    rwa [← hgetS]
  have hdq1 :
      DegenAllX t q1 :=
    Or.inl ⟨b1, hb1⟩
  have hdq2 :
      DegenAllX t q2 :=
    Or.inl ⟨b2, hb2⟩
  have hdr :
      DegenAllX t r :=
    Or.inl ⟨bR, hbR⟩
  have hds :
      DegenAllX t sPos :=
    cascade_degenAllX
      t hwfT r bR hbR
      sPos hsT hrefS
  obtain
    ⟨d, hwfD, houtD, hlenD⟩ :=
    four_degen_merge_length
      t hwfT
      (q1 := q1) (q2 := q2)
      (r := r) (s := sPos)
      (by rw [hlenT]; omega)
      (by rw [hlenT]; omega)
      hrT hsT
      hq1r hq2r hrs hq12
      (by rw [hlenT]; omega)
      (by rw [hlenT]; omega)
      (by rw [hlenT]; omega)
      (by
        have htc : t.length = c.length :=
          restrictCircuit4_length i false c
        omega)
      hdq1 hdq2 hdr hds
  have hcompD :
      ∀ x : Nat → Bool,
        circuitOutput d x =
          MOD 3 0 3 x := by
    intro x
    rw [houtD x]
    exact hcompT x
  exact
    lower_r0_contra_of_len_le_two
      hwfD hcompD
      (by omega)

end L4R3FalseBlockedMerge
