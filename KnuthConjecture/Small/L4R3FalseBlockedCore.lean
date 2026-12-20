import KnuthConjecture.Small.L4R3TrueBlockedOutput

set_option autoImplicit false
namespace L4R3FalseBlockedCore
open L4Canonical
open L4R3Antichain
open L4R3CascadeLength
open L4R3RestrictionBridge
open L4R3TrueBlockedOutput
open L4SixGateActualSlack

theorem directAnd_has_block
    {c : Circuit} {i p : Nat}
    (h : IsDirectAndConsumerAt c i p) :
    ∃ block : Bool,
      BlockedDirectAndAt c i p block := by
  rcases h with
    ⟨hp, a, b, cc, hfn, hside⟩
  rcases hside with hleft | hright
  · exact
      ⟨a,
        ⟨hp, a, b, cc, hfn,
          Or.inl ⟨hleft, rfl⟩⟩⟩
  · exact
      ⟨b,
        ⟨hp, a, b, cc, hfn,
          Or.inr ⟨hright, rfl⟩⟩⟩

theorem canonical40_direct_block_is_false
    (c : Circuit)
    (hcan : Canonical40 c)
    {i p q : Nat}
    (hi : i < 4)
    (hp : IsDirectAndConsumerAt c i p)
    (hq : IsDirectAndConsumerAt c i q)
    (hpq : p ≠ q)
    (block : Bool)
    (hblock :
      BlockedDirectAndAt c i p block) :
    block = false := by
  cases hb : block with
  | false =>
      rfl
  | true =>
      exfalso
      rcases hp with
        ⟨hpLt, a, b, cc, hfn, hside⟩
      have hblockTrue :
          BlockedDirectAndAt c i p true := by
        simpa [hb] using hblock
      exact
        canonical40_no_true_blocked_pair
          c hcan hi hblockTrue hq hpq hfn

theorem canonical40_two_direct_false_blocked
    (c : Circuit)
    (hcan : Canonical40 c)
    {i p q : Nat}
    (hi : i < 4)
    (hp : IsDirectAndConsumerAt c i p)
    (hq : IsDirectAndConsumerAt c i q)
    (hpq : p ≠ q) :
    BlockedDirectAndAt c i p false ∧
    BlockedDirectAndAt c i q false := by
  obtain ⟨bp, hbp⟩ :=
    directAnd_has_block hp
  obtain ⟨bq, hbq⟩ :=
    directAnd_has_block hq
  have hbpFalse :
      bp = false :=
    canonical40_direct_block_is_false
      c hcan hi hp hq hpq bp hbp
  have hbqFalse :
      bq = false :=
    canonical40_direct_block_is_false
      c hcan hi hq hp hpq.symm bq hbq
  subst bp
  subst bq
  exact ⟨hbp, hbq⟩

/-- Shared body of `four_degen_two_cascades_length`'s two symmetric cases:
    eliminate the LATER of the two cascade-tail positions (`rB`) first,
    transport the three remaining degeneracies, then eliminate the rest. -/
private theorem four_degen_two_cascades_length_of_lt
    (c : Circuit) (hwf : WFFrom 0 c)
    (qA qB rA rB : Nat)
    (hqArA : qA < rA) (hqBrB : qB < rB)
    (hqAqB : qA ≠ qB) (_hqArB : qA ≠ rB) (hqBrA : qB ≠ rA)
    (hrArB : rA < rB)
    (hqAInt : qA + 1 < c.length) (hqBInt : qB + 1 < c.length)
    (hrAInt : rA + 1 < c.length) (hrBInt : rB + 1 < c.length)
    (_hrA : rA < c.length) (hrB : rB < c.length)
    (hdqA : DegenAllX c qA) (hdqB : DegenAllX c qB)
    (hdrA : DegenAllX c rA) (_hdrB : DegenAllX c rB) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool, circuitOutput d x = circuitOutput c x) ∧
      d.length + 4 = c.length := by
  obtain ⟨c1, hwf1, _hmu1, hrun1, hlen1, _hc1⟩ :=
    eliminate_step_allX c hwf rB hrB _hdrB
  have hqA' : qA < c1.length := by omega
  have hqB' : qB < c1.length := by omega
  have hrA' : rA < c1.length := by omega
  have hqAInt' : qA + 1 < c1.length := by omega
  have hqBInt' : qB + 1 < c1.length := by omega
  have hrAInt' : rA + 1 < c1.length := by omega
  have hdqA' : DegenAllX c1 qA :=
    DegenAllX_transport c c1 rB qA (by omega) hrun1 hdqA
  have hdqB' : DegenAllX c1 qB :=
    DegenAllX_transport c c1 rB qB (by omega) hrun1 hdqB
  have hdrA' : DegenAllX c1 rA :=
    DegenAllX_transport c c1 rB rA hrArB hrun1 hdrA
  obtain ⟨d, hwfD, houtD, hlenD⟩ :=
    eliminate3_allX_length c1 hwf1 qA qB rA hqArA hqA' hqB' hrA'
      hqAqB hqBrA hqAInt' hqBInt' hrAInt' hdqA' hdqB' hdrA'
  refine ⟨d, hwfD, ?_, by omega⟩
  intro x
  rw [houtD x]
  unfold circuitOutput
  rw [hrun1 x]
  exact removeAt_getLastD_eq_of_ne_last (runCircuitAux x [] c) false rB
    (by rw [runCircuitAux_length]; exact hrBInt)

theorem four_degen_two_cascades_length
    (c : Circuit)
    (hwf : WFFrom 0 c)
    {q1 q2 r1 r2 : Nat}
    (_hq1 : q1 < c.length)
    (_hq2 : q2 < c.length)
    (hr1 : r1 < c.length)
    (hr2 : r2 < c.length)
    (hq1r1 : q1 < r1)
    (hq2r2 : q2 < r2)
    (hq12 : q1 ≠ q2)
    (hq1r2 : q1 ≠ r2)
    (hq2r1 : q2 ≠ r1)
    (hr12 : r1 ≠ r2)
    (hq1Int : q1 + 1 < c.length)
    (hq2Int : q2 + 1 < c.length)
    (hr1Int : r1 + 1 < c.length)
    (hr2Int : r2 + 1 < c.length)
    (hdq1 : DegenAllX c q1)
    (hdq2 : DegenAllX c q2)
    (hdr1 : DegenAllX c r1)
    (hdr2 : DegenAllX c r2) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x =
          circuitOutput c x) ∧
      d.length + 4 = c.length := by
  rcases Nat.lt_or_gt_of_ne hr12 with hr1r2 | hr2r1
  · exact four_degen_two_cascades_length_of_lt c hwf q1 q2 r1 r2
      hq1r1 hq2r2 hq12 hq1r2 hq2r1 hr1r2
      hq1Int hq2Int hr1Int hr2Int hr1 hr2 hdq1 hdq2 hdr1 hdr2
  · exact four_degen_two_cascades_length_of_lt c hwf q2 q1 r2 r1
      hq2r2 hq1r1 hq12.symm hq2r1 hq1r2 hr2r1
      hq2Int hq1Int hr2Int hr1Int hr2 hr1 hdq2 hdq1 hdr2 hdr1

theorem lower_r0_contra_of_len_le_two
    {c : Circuit}
    (hwf : WFFrom 0 c)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          MOD 3 0 3 x)
    (hlen : c.length ≤ 2) :
    False := by
  have h3 := L3StructuralLower.lower_r0_wf hwf hcomp
  omega

theorem false_blocked_distinct_internal_consumers_impossible
    (c : Circuit)
    (hcan : Canonical40 c)
    {i q1 q2 r1 r2 : Nat}
    (hi : i < 4)
    (hq1 :
      BlockedDirectAndAt c i q1 false)
    (hq2 :
      BlockedDirectAndAt c i q2 false)
    (hq12 : q1 ≠ q2)
    (hr1 : r1 < c.length)
    (hr2 : r2 < c.length)
    (hr12 : r1 ≠ r2)
    (hread1 : ReadsGateAt c r1 q1)
    (hread2 : ReadsGateAt c r2 q2)
    (hr1Int : r1 + 1 < c.length)
    (hr2Int : r2 + 1 < c.length) :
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
  have hq1r1 :
      q1 < r1 :=
    CircuitTwoBadBridge.lt_of_gateReads_gate
      c
      (by
        simpa [WF] using hcan.1.1)
      hr1 hread1
  have hq2r2 :
      q2 < r2 :=
    CircuitTwoBadBridge.lt_of_gateReads_gate
      c
      (by
        simpa [WF] using hcan.1.1)
      hr2 hread2
  have hq1r2 : q1 ≠ r2 := by
    intro heq
    subst r2
    exact
      (canonical40_direct_and_antichain
        c hcan hq2Direct hq1Direct)
        hread2
  have hq2r1 : q2 ≠ r1 := by
    intro heq
    subst r1
    exact
      (canonical40_direct_and_antichain
        c hcan hq1Direct hq2Direct)
        hread1
  let fixed := fixInput i false c
  let s := restrictCircuit4 i false c
  have hwfFixed :
      WFFrom 0 fixed :=
    WFFrom_fixInput
      0 i false c hcan.1.1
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
    exact
      constantGate_dropCircuit4
        i hb1Fixed
  have hb2 :
      ∀ x : Nat → Bool,
        (runCircuitAux x [] s).getD
            q2 false = b2 := by
    unfold s restrictCircuit4
    exact
      constantGate_dropCircuit4
        i hb2Fixed
  have hread1Fixed :
      ReadsGateAt fixed r1 q1 :=
    fixInput_preserves_gate_read
      c i false hr1 hread1
  have hread2Fixed :
      ReadsGateAt fixed r2 q2 :=
    fixInput_preserves_gate_read
      c i false hr2 hread2
  have hread1S :
      ReadsGateAt s r1 q1 := by
    unfold s restrictCircuit4
    exact
      dropCircuit4_preserves_gate_read
        i
        (by
          simpa [fixInput_length]
            using hr1)
        hread1Fixed
  have hread2S :
      ReadsGateAt s r2 q2 := by
    unfold s restrictCircuit4
    exact
      dropCircuit4_preserves_gate_read
        i
        (by
          simpa [fixInput_length]
            using hr2)
        hread2Fixed
  have hr1S : r1 < s.length := by
    rw [hlenS]
    rw [hcan.1.2.2] at hr1
    exact hr1
  have hr2S : r2 < s.length := by
    rw [hlenS]
    rw [hcan.1.2.2] at hr2
    exact hr2
  have hgetR1 :
      s.getD r1 GATE_DEFAULT =
        s.get ⟨r1, hr1S⟩ :=
    L4R3EliminationAdapter.getD_eq_get_of_lt
      s r1 hr1S GATE_DEFAULT
  have hgetR2 :
      s.getD r2 GATE_DEFAULT =
        s.get ⟨r2, hr2S⟩ :=
    L4R3EliminationAdapter.getD_eq_get_of_lt
      s r2 hr2S GATE_DEFAULT
  have href1 :
      (s.get ⟨r1, hr1S⟩).lhs =
          Wire.gate q1 ∨
      (s.get ⟨r1, hr1S⟩).rhs =
          Wire.gate q1 := by
    unfold ReadsGateAt at hread1S
    rwa [← hgetR1]
  have href2 :
      (s.get ⟨r2, hr2S⟩).lhs =
          Wire.gate q2 ∨
      (s.get ⟨r2, hr2S⟩).rhs =
          Wire.gate q2 := by
    unfold ReadsGateAt at hread2S
    rwa [← hgetR2]
  have hdegQ1 :
      DegenAllX s q1 :=
    Or.inl ⟨b1, hb1⟩
  have hdegQ2 :
      DegenAllX s q2 :=
    Or.inl ⟨b2, hb2⟩
  have hdegR1 :
      DegenAllX s r1 :=
    cascade_degenAllX
      s hwfS q1 b1 hb1
      r1 hr1S href1
  have hdegR2 :
      DegenAllX s r2 :=
    cascade_degenAllX
      s hwfS q2 b2 hb2
      r2 hr2S href2
  obtain
    ⟨d, hwfD, houtD, hlenD⟩ :=
    four_degen_two_cascades_length
      s hwfS
      (q1 := q1) (q2 := q2)
      (r1 := r1) (r2 := r2)
      (by rw [hlenS]; omega)
      (by rw [hlenS]; omega)
      hr1S hr2S
      hq1r1 hq2r2
      hq12 hq1r2 hq2r1 hr12
      (by rw [hlenS]; omega)
      (by rw [hlenS]; omega)
      (by
        have hsc : s.length = c.length :=
          restrictCircuit4_length i false c
        omega)
      (by
        have hsc : s.length = c.length :=
          restrictCircuit4_length i false c
        omega)
      hdegQ1 hdegQ2 hdegR1 hdegR2
  have hcompD :
      ∀ x : Nat → Bool,
        circuitOutput d x =
          MOD 3 0 3 x := by
    intro x
    rw [houtD x]
    exact hcompS x
  exact
    lower_r0_contra_of_len_le_two
      hwfD hcompD
      (by omega)

end L4R3FalseBlockedCore
