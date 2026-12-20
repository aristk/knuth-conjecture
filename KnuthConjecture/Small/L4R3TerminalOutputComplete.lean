import KnuthConjecture.Small.L4R3FalseBlockedTerminal

set_option autoImplicit false
namespace L4R3TerminalOutputComplete
open L4Parity
open L4Canonical
open L4R3Antichain
open L4R3CascadeLength
open L4R3RestrictionBridge
open L4R3OutputBypass
open L4R3TrueBlockedOutput
open L4R3FalseBlockedCore
open L4R3FalseBlockedMerge
open L4R3FalseBlockedTerminal
open L4SixGateActualSlack
open L4R3ReplaceGateAt

theorem mod3_r0_const_false
    (b : Bool)
    (h :
      ∀ x : Nat → Bool,
        MOD 3 0 3 x = b) :
    False := by
  obtain ⟨x, hx⟩ :=
    (mod3_3_not_const_nor_proj
      0 (by omega)).1 b
  exact hx (h x)

theorem mod3_r0_proj_false
    (i : Nat) (s : Bool)
    (h :
      ∀ x : Nat → Bool,
        MOD 3 0 3 x = xor (x i) s) :
    False := by
  obtain ⟨x, hx⟩ :=
    mod3_3_not_proj_any
      0 (by omega) i s
  exact hx (h x)

theorem lower_r0_contra_of_len_le_two_local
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

theorem eliminate3_any_allX_length
    (c : Circuit)
    (hwf : WFFrom 0 c)
    {p q r : Nat}
    (hp : p < c.length)
    (hq : q < c.length)
    (hr : r < c.length)
    (hpq : p ≠ q)
    (hpr : p ≠ r)
    (hqr : q ≠ r)
    (hpInt : p + 1 < c.length)
    (hqInt : q + 1 < c.length)
    (hrInt : r + 1 < c.length)
    (hdp : DegenAllX c p)
    (hdq : DegenAllX c q)
    (hdr : DegenAllX c r) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x =
          circuitOutput c x) ∧
      d.length + 3 = c.length := by
  rcases Nat.lt_or_gt_of_ne hpr with hpr' | hrp'
  · exact
      eliminate3_allX_length
        c hwf
        p q r
        hpr'
        hp hq hr
        hpq hqr
        hpInt hqInt hrInt
        hdp hdq hdr
  · exact
      eliminate3_allX_length
        c hwf
        r q p
        hrp'
        hr hq hp
        hqr.symm hpq.symm
        hrInt hqInt hpInt
        hdr hdq hdp

theorem r0_trunc_three_degens_impossible
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          MOD 3 0 3 x)
    (hlen : c.length = 6)
    {k p q r : Nat}
    (hk : k + 1 < c.length)
    (hp : p + 1 < c.length)
    (hq : q + 1 < c.length)
    (hr : r + 1 < c.length)
    (hpq : p ≠ q)
    (hpr : p ≠ r)
    (hqr : q ≠ r)
    (hkp : k ≠ p)
    (hkq : k ≠ q)
    (hkr : k ≠ r)
    (bias : Bool)
    (hout :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          xor
            (computedWireFrom x [] c
              (.gate k))
            bias)
    (hdp : DegenAllX c p)
    (hdq : DegenAllX c q)
    (hdr : DegenAllX c r) :
    False := by
  let d0 := truncBiasGate c k bias
  have hwf0 :
      WFFrom 0 d0 :=
    WFFrom_truncBiasGate c hwf k bias
  have hcomp0 :
      ∀ x : Nat → Bool,
        circuitOutput d0 x =
          MOD 3 0 3 x := by
    intro x
    unfold d0
    rw [circuitOutput_truncBiasGate
          c x (by omega) bias]
    rw [← hout x]
    exact hcomp x
  have hlen0 :
      d0.length = k + 1 := by
    unfold d0
    exact truncBiasGate_length
      c (by omega) bias
  have hkLower :
      2 ≤ k := by
    have h3 := L3StructuralLower.lower_r0_wf hwf0 hcomp0
    rw [hlen0] at h3
    omega
  have hkUpper :
      k ≤ 4 := by
    rw [hlen] at hk
    omega
  have hkCases :
      k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hkCases with hk2 | hk3 | hk4
  · subst k
    have hsmall :
        p < 2 ∨ q < 2 ∨ r < 2 := by
      rw [hlen] at hp hq hr
      omega
    rcases hsmall with hp2 | hq2 | hr2
    · have hdp0 :
          DegenAllX d0 p := by
        unfold d0
        exact
          DegenAllX_truncBiasGate_lt
            c hp2
            (by
              rw [hlen]
              omega)
            bias hdp
      obtain ⟨d1, hwf1, hout1, hlen1⟩ :=
        eliminate1_allX_length
          d0 hwf0
          (p := p)
          (by rw [hlen0]; omega)
          (by rw [hlen0]; omega)
          hdp0
      have hcomp1 :
          ∀ x,
            circuitOutput d1 x =
              MOD 3 0 3 x := by
        intro x
        rw [hout1 x]
        exact hcomp0 x
      exact
        lower_r0_contra_of_len_le_two_local
          hwf1 hcomp1
          (by omega)
    · have hdq0 :
          DegenAllX d0 q := by
        unfold d0
        exact
          DegenAllX_truncBiasGate_lt
            c hq2
            (by
              rw [hlen]
              omega)
            bias hdq
      obtain ⟨d1, hwf1, hout1, hlen1⟩ :=
        eliminate1_allX_length
          d0 hwf0
          (p := q)
          (by rw [hlen0]; omega)
          (by rw [hlen0]; omega)
          hdq0
      have hcomp1 :
          ∀ x,
            circuitOutput d1 x =
              MOD 3 0 3 x := by
        intro x
        rw [hout1 x]
        exact hcomp0 x
      exact
        lower_r0_contra_of_len_le_two_local
          hwf1 hcomp1
          (by omega)
    · have hdr0 :
          DegenAllX d0 r := by
        unfold d0
        exact
          DegenAllX_truncBiasGate_lt
            c hr2
            (by
              rw [hlen]
              omega)
            bias hdr
      obtain ⟨d1, hwf1, hout1, hlen1⟩ :=
        eliminate1_allX_length
          d0 hwf0
          (p := r)
          (by rw [hlen0]; omega)
          (by rw [hlen0]; omega)
          hdr0
      have hcomp1 :
          ∀ x,
            circuitOutput d1 x =
              MOD 3 0 3 x := by
        intro x
        rw [hout1 x]
        exact hcomp0 x
      exact
        lower_r0_contra_of_len_le_two_local
          hwf1 hcomp1
          (by omega)
  · subst k
    have hpairs :
        (p < 3 ∧ q < 3) ∨
        (p < 3 ∧ r < 3) ∨
        (q < 3 ∧ r < 3) := by
      rw [hlen] at hp hq hr
      omega
    rcases hpairs with hpq3 | hpr3 | hqr3
    · have hdp0 :
          DegenAllX d0 p := by
        unfold d0
        exact
          DegenAllX_truncBiasGate_lt
            c hpq3.1
            (by rw [hlen]; omega)
            bias hdp
      have hdq0 :
          DegenAllX d0 q := by
        unfold d0
        exact
          DegenAllX_truncBiasGate_lt
            c hpq3.2
            (by rw [hlen]; omega)
            bias hdq
      obtain ⟨d1, hwf1, hout1, hlen1⟩ :=
        eliminate2_allX_length
          d0 hwf0
          (p := p) (q := q)
          (by rw [hlen0]; omega)
          (by rw [hlen0]; omega)
          hpq
          (by rw [hlen0]; omega)
          (by rw [hlen0]; omega)
          hdp0 hdq0
      have hcomp1 :
          ∀ x,
            circuitOutput d1 x =
              MOD 3 0 3 x := by
        intro x
        rw [hout1 x]
        exact hcomp0 x
      exact
        lower_r0_contra_of_len_le_two_local
          hwf1 hcomp1
          (by omega)
    · have hdp0 :
          DegenAllX d0 p := by
        unfold d0
        exact
          DegenAllX_truncBiasGate_lt
            c hpr3.1
            (by rw [hlen]; omega)
            bias hdp
      have hdr0 :
          DegenAllX d0 r := by
        unfold d0
        exact
          DegenAllX_truncBiasGate_lt
            c hpr3.2
            (by rw [hlen]; omega)
            bias hdr
      obtain ⟨d1, hwf1, hout1, hlen1⟩ :=
        eliminate2_allX_length
          d0 hwf0
          (p := p) (q := r)
          (by rw [hlen0]; omega)
          (by rw [hlen0]; omega)
          hpr
          (by rw [hlen0]; omega)
          (by rw [hlen0]; omega)
          hdp0 hdr0
      have hcomp1 :
          ∀ x,
            circuitOutput d1 x =
              MOD 3 0 3 x := by
        intro x
        rw [hout1 x]
        exact hcomp0 x
      exact
        lower_r0_contra_of_len_le_two_local
          hwf1 hcomp1
          (by omega)
    · have hdq0 :
          DegenAllX d0 q := by
        unfold d0
        exact
          DegenAllX_truncBiasGate_lt
            c hqr3.1
            (by rw [hlen]; omega)
            bias hdq
      have hdr0 :
          DegenAllX d0 r := by
        unfold d0
        exact
          DegenAllX_truncBiasGate_lt
            c hqr3.2
            (by rw [hlen]; omega)
            bias hdr
      obtain ⟨d1, hwf1, hout1, hlen1⟩ :=
        eliminate2_allX_length
          d0 hwf0
          (p := q) (q := r)
          (by rw [hlen0]; omega)
          (by rw [hlen0]; omega)
          hqr
          (by rw [hlen0]; omega)
          (by rw [hlen0]; omega)
          hdq0 hdr0
      have hcomp1 :
          ∀ x,
            circuitOutput d1 x =
              MOD 3 0 3 x := by
        intro x
        rw [hout1 x]
        exact hcomp0 x
      exact
        lower_r0_contra_of_len_le_two_local
          hwf1 hcomp1
          (by omega)
  · subst k
    have hp4 : p < 4 := by
      rw [hlen] at hp
      omega
    have hq4 : q < 4 := by
      rw [hlen] at hq
      omega
    have hr4 : r < 4 := by
      rw [hlen] at hr
      omega
    have hdp0 :
        DegenAllX d0 p := by
      unfold d0
      exact
        DegenAllX_truncBiasGate_lt
          c hp4
          (by rw [hlen]; omega)
          bias hdp
    have hdq0 :
        DegenAllX d0 q := by
      unfold d0
      exact
        DegenAllX_truncBiasGate_lt
          c hq4
          (by rw [hlen]; omega)
          bias hdq
    have hdr0 :
        DegenAllX d0 r := by
      unfold d0
      exact
        DegenAllX_truncBiasGate_lt
          c hr4
          (by rw [hlen]; omega)
          bias hdr
    obtain ⟨d1, hwf1, hout1, hlen1⟩ :=
      eliminate3_any_allX_length
        d0 hwf0
        (p := p) (q := q) (r := r)
        (by rw [hlen0]; omega)
        (by rw [hlen0]; omega)
        (by rw [hlen0]; omega)
        hpq hpr hqr
        (by rw [hlen0]; omega)
        (by rw [hlen0]; omega)
        (by rw [hlen0]; omega)
        hdp0 hdq0 hdr0
    have hcomp1 :
        ∀ x,
          circuitOutput d1 x =
            MOD 3 0 3 x := by
      intro x
      rw [hout1 x]
      exact hcomp0 x
    exact
      lower_r0_contra_of_len_le_two_local
        hwf1 hcomp1
        (by omega)

theorem r0_trunc_two_degens_below_ceiling_impossible
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          MOD 3 0 3 x)
    (hlen : c.length = 6)
    {k ceiling p q : Nat}
    (hkCeiling : k < ceiling)
    (hCeiling : ceiling < 5)
    (hp : p < 5)
    (hqCeiling : q < ceiling)
    (hpq : p ≠ q)
    (hpCeiling : p ≠ ceiling)
    (hpk : p ≠ k)
    (hqk : q ≠ k)
    (bias : Bool)
    (hout :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          xor
            (computedWireFrom x [] c
              (.gate k))
            bias)
    (hdp : DegenAllX c p)
    (hdq : DegenAllX c q) :
    False := by
  have hk : k < c.length := by
    rw [hlen]
    omega
  let d0 := truncBiasGate c k bias
  have hwf0 :
      WFFrom 0 d0 :=
    WFFrom_truncBiasGate c hwf k bias
  have hcomp0 :
      ∀ x : Nat → Bool,
        circuitOutput d0 x =
          MOD 3 0 3 x := by
    intro x
    unfold d0
    rw [circuitOutput_truncBiasGate
          c x hk bias]
    rw [← hout x]
    exact hcomp x
  have hlen0 :
      d0.length = k + 1 := by
    unfold d0
    exact
      truncBiasGate_length c hk bias
  have hkLower : 2 ≤ k := by
    have h3 := L3StructuralLower.lower_r0_wf hwf0 hcomp0
    rw [hlen0] at h3
    omega
  have hkCases :
      k = 2 ∨ k = 3 := by omega
  rcases hkCases with hk2 | hk3
  · subst k
    have hsmall :
        p < 2 ∨ q < 2 := by omega
    rcases hsmall with hp2 | hq2
    · have hdp0 :
          DegenAllX d0 p := by
        unfold d0
        exact
          DegenAllX_truncBiasGate_lt
            c hp2 hk bias hdp
      obtain ⟨d1, hwf1, hout1, hlen1⟩ :=
        eliminate1_allX_length
          d0 hwf0
          (p := p)
          (by rw [hlen0]; omega)
          (by rw [hlen0]; omega)
          hdp0
      have hcomp1 :
          ∀ x,
            circuitOutput d1 x =
              MOD 3 0 3 x := by
        intro x
        rw [hout1 x]
        exact hcomp0 x
      exact
        lower_r0_contra_of_len_le_two_local
          hwf1 hcomp1
          (by omega)
    · have hdq0 :
          DegenAllX d0 q := by
        unfold d0
        exact
          DegenAllX_truncBiasGate_lt
            c hq2 hk bias hdq
      obtain ⟨d1, hwf1, hout1, hlen1⟩ :=
        eliminate1_allX_length
          d0 hwf0
          (p := q)
          (by rw [hlen0]; omega)
          (by rw [hlen0]; omega)
          hdq0
      have hcomp1 :
          ∀ x,
            circuitOutput d1 x =
              MOD 3 0 3 x := by
        intro x
        rw [hout1 x]
        exact hcomp0 x
      exact
        lower_r0_contra_of_len_le_two_local
          hwf1 hcomp1
          (by omega)
  · subst k
    have hp3 : p < 3 := by omega
    have hq3 : q < 3 := by omega
    have hdp0 :
        DegenAllX d0 p := by
      unfold d0
      exact
        DegenAllX_truncBiasGate_lt
          c hp3 hk bias hdp
    have hdq0 :
        DegenAllX d0 q := by
      unfold d0
      exact
        DegenAllX_truncBiasGate_lt
          c hq3 hk bias hdq
    obtain ⟨d1, hwf1, hout1, hlen1⟩ :=
      eliminate2_allX_length
        d0 hwf0
        (p := p) (q := q)
        (by rw [hlen0]; omega)
        (by rw [hlen0]; omega)
        hpq
        (by rw [hlen0]; omega)
        (by rw [hlen0]; omega)
        hdp0 hdq0
    have hcomp1 :
        ∀ x,
          circuitOutput d1 x =
            MOD 3 0 3 x := by
      intro x
      rw [hout1 x]
      exact hcomp0 x
    exact
      lower_r0_contra_of_len_le_two_local
        hwf1 hcomp1
        (by omega)

theorem r0_output_const_from_gate
    (c : Circuit)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          MOD 3 0 3 x)
    {p : Nat} {b bias : Bool}
    (hb :
      ∀ x : Nat → Bool,
        (runCircuitAux x [] c).getD
          p false = b)
    (hout :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          xor
            (computedWireFrom x [] c
              (.gate p))
            bias) :
    False := by
  apply mod3_r0_const_false
    (xor b bias)
  intro x
  calc
    MOD 3 0 3 x =
        circuitOutput c x :=
      (hcomp x).symm
    _ =
        xor
          (computedWireFrom x [] c
            (.gate p))
          bias :=
      hout x
    _ = xor b bias := by
      simp only [computedWireFrom, getWire, List.nil_append]
      rw [hb x]

theorem false_blocked_split_terminal_impossible
    (c : Circuit)
    (hcan : Canonical40 c)
    {i q1 q2 rOut rInt : Nat}
    (hi : i < 4)
    (hq1 :
      BlockedDirectAndAt c i q1 false)
    (hq2 :
      BlockedDirectAndAt c i q2 false)
    (hq12 : q1 ≠ q2)
    (hrOut : rOut < c.length)
    (hrInt : rInt < c.length)
    (hreadOut : ReadsGateAt c rOut q1)
    (hreadInt : ReadsGateAt c rInt q2)
    (hrOutLast : rOut + 1 = c.length)
    (hrIntInternal : rInt + 1 < c.length) :
    False := by
  have hq1Direct :=
    BlockedDirectAndAt.isDirect hq1
  have hq2Direct :=
    BlockedDirectAndAt.isDirect hq2
  have hq1Internal :=
    canonical40_direct_and_not_output
      c hcan hi hq1Direct
  have hq2Internal :=
    canonical40_direct_and_not_output
      c hcan hi hq2Direct
  have hwfC : WF c := by
    simpa [WF] using hcan.1.1
  have hq2r :
      q2 < rInt :=
    CircuitTwoBadBridge.lt_of_gateReads_gate
      c hwfC hrInt hreadInt
  have hq1NeR :
      q1 ≠ rInt := by
    intro hEq
    subst rInt
    exact
      (canonical40_direct_and_antichain
        c hcan hq2Direct hq1Direct)
        hreadInt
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
    exact
      constantGate_dropCircuit4
        i hb1Fixed
  have hb2 :
      ∀ x : Nat → Bool,
        (runCircuitAux x [] t).getD
            q2 false = b2 := by
    unfold t restrictCircuit4
    exact
      constantGate_dropCircuit4
        i hb2Fixed
  have hreadOutT :
      ReadsGateAt t rOut q1 := by
    unfold t restrictCircuit4
    exact
      dropCircuit4_preserves_gate_read
        i
        (by
          simpa [fixInput_length]
            using hrOut)
        (fixInput_preserves_gate_read
          c i false hrOut hreadOut)
  have hreadIntT :
      ReadsGateAt t rInt q2 := by
    unfold t restrictCircuit4
    exact
      dropCircuit4_preserves_gate_read
        i
        (by
          simpa [fixInput_length]
            using hrInt)
        (fixInput_preserves_gate_read
          c i false hrInt hreadInt)
  have hrOutT : rOut < t.length := by
    simpa [hlenT, hcan.1.2.2] using hrOut
  have hrIntT : rInt < t.length := by
    simpa [hlenT, hcan.1.2.2] using hrInt
  have hrOutLastT :
      rOut + 1 = t.length := by
    simpa [hlenT, hcan.1.2.2] using hrOutLast
  have hrIntInternalT :
      rInt + 1 < t.length := by
    simpa [hlenT, hcan.1.2.2] using hrIntInternal
  have hgetOut :
      t.getD rOut GATE_DEFAULT =
        t.get ⟨rOut, hrOutT⟩ :=
    L4R3EliminationAdapter.getD_eq_get_of_lt
      t rOut hrOutT GATE_DEFAULT
  have hrefOut :
      (t.get ⟨rOut, hrOutT⟩).lhs =
          Wire.gate q1 ∨
      (t.get ⟨rOut, hrOutT⟩).rhs =
          Wire.gate q1 := by
    unfold ReadsGateAt at hreadOutT
    rwa [← hgetOut]
  have hgetInt :
      t.getD rInt GATE_DEFAULT =
        t.get ⟨rInt, hrIntT⟩ :=
    L4R3EliminationAdapter.getD_eq_get_of_lt
      t rInt hrIntT GATE_DEFAULT
  have hrefInt :
      (t.get ⟨rInt, hrIntT⟩).lhs =
          Wire.gate q2 ∨
      (t.get ⟨rInt, hrIntT⟩).rhs =
          Wire.gate q2 := by
    unfold ReadsGateAt at hreadIntT
    rwa [← hgetInt]
  have hdq1 :
      DegenAllX t q1 :=
    Or.inl ⟨b1, hb1⟩
  have hdq2 :
      DegenAllX t q2 :=
    Or.inl ⟨b2, hb2⟩
  have hdrInt :
      DegenAllX t rInt :=
    cascade_degenAllX
      t hwfT q2 b2 hb2
      rInt hrIntT hrefInt
  have hdrOut :
      DegenAllX t rOut :=
    cascade_degenAllX
      t hwfT q1 b1 hb1
      rOut hrOutT hrefOut
  have hposT : 0 < t.length := by
    rw [hlenT]
    omega
  rcases hdrOut with
    ⟨bO, hbO⟩ |
      ⟨zO, sO, hzO, hzneO, hvalO⟩
  · apply mod3_r0_const_false bO
    intro x
    calc
      MOD 3 0 3 x =
          circuitOutput t x :=
        (hcompT x).symm
      _ =
          (runCircuitAux x [] t).getD
            rOut false :=
        circuitOutput_eq_getD_of_last
          t x hposT hrOutLastT
      _ = bO := hbO x
  · cases hzOw : zO with
    | const b =>
        apply
          mod3_r0_const_false
            (xor b sO)
        intro x
        calc
          MOD 3 0 3 x =
              circuitOutput t x :=
            (hcompT x).symm
          _ =
              (runCircuitAux x [] t).getD
                rOut false :=
            circuitOutput_eq_getD_of_last
              t x hposT hrOutLastT
          _ =
              xor
                (getWire x
                  (runCircuitAux x [] t)
                  zO) sO :=
            hvalO x
          _ = xor b sO := by
            simp [hzOw, getWire]
    | inp j =>
        apply mod3_r0_proj_false j sO
        intro x
        calc
          MOD 3 0 3 x =
              circuitOutput t x :=
            (hcompT x).symm
          _ =
              (runCircuitAux x [] t).getD
                rOut false :=
            circuitOutput_eq_getD_of_last
              t x hposT hrOutLastT
          _ =
              xor
                (getWire x
                  (runCircuitAux x [] t)
                  zO) sO :=
            hvalO x
          _ = xor (x j) sO := by
            simp [hzOw, getWire]
    | gate k =>
        have hkLe : k ≤ rOut :=
          hzO k hzOw
        have hkNeOut : k ≠ rOut := by
          intro hk
          apply hzneO
          simp [hzOw, hk]
        have hkOut : k < rOut := by omega
        have hkT : k < t.length := by omega
        have houtK :
            ∀ x,
              circuitOutput t x =
                xor
                  (computedWireFrom
                    x [] t (.gate k)) sO := by
          intro x
          calc
            circuitOutput t x =
                (runCircuitAux x [] t).getD
                  rOut false :=
              circuitOutput_eq_getD_of_last
                t x hposT hrOutLastT
            _ =
                xor
                  (getWire x
                    (runCircuitAux x [] t)
                    zO) sO :=
              hvalO x
            _ =
                xor
                  (computedWireFrom
                    x [] t (.gate k)) sO := by
              simp [hzOw, computedWireFrom,
                getWire]
        by_cases hkq1 : k = q1
        · subst k
          exact
            r0_output_const_from_gate
              t hcompT hb1 houtK
        · by_cases hkq2 : k = q2
          · subst k
            exact
              r0_output_const_from_gate
                t hcompT hb2 houtK
          · by_cases hkR : k = rInt
            · subst k
              rcases hdrInt with
                ⟨bR, hbR⟩ |
                  ⟨zR, sR, hzR, hzneR,
                    hvalR⟩
              · exact
                  r0_output_const_from_gate
                    t hcompT hbR houtK
              · cases hzRw : zR with
                | const b =>
                    apply
                      mod3_r0_const_false
                        (xor (xor b sR) sO)
                    intro x
                    calc
                      MOD 3 0 3 x =
                          circuitOutput t x :=
                        (hcompT x).symm
                      _ =
                          xor
                            (computedWireFrom
                              x [] t
                              (.gate rInt)) sO :=
                        houtK x
                      _ =
                          xor
                            (xor b sR) sO := by
                        simp only [computedWireFrom, getWire, List.nil_append]
                        rw [hvalR x]
                        simp [hzRw, getWire]
                | inp j =>
                    apply
                      mod3_r0_proj_false
                        j (xor sR sO)
                    intro x
                    calc
                      MOD 3 0 3 x =
                          circuitOutput t x :=
                        (hcompT x).symm
                      _ =
                          xor
                            (computedWireFrom
                              x [] t
                              (.gate rInt)) sO :=
                        houtK x
                      _ =
                          xor
                            (xor (x j) sR) sO := by
                        simp only [computedWireFrom, getWire, List.nil_append]
                        rw [hvalR x]
                        simp [hzRw, getWire]
                      _ =
                          xor (x j)
                            (xor sR sO) :=
                        xor_assoc_bool
                          (x j) sR sO
                | gate j =>
                    have hjLe :
                        j ≤ rInt :=
                      hzR j hzRw
                    have hjNeR :
                        j ≠ rInt := by
                      intro hj
                      apply hzneR
                      simp [hzRw, hj]
                    have hjR : j < rInt := by omega
                    by_cases hjq1 : j = q1
                    · subst j
                      apply
                        mod3_r0_const_false
                          (xor
                            (xor b1 sR) sO)
                      intro x
                      calc
                        MOD 3 0 3 x =
                            circuitOutput t x :=
                          (hcompT x).symm
                        _ =
                            xor
                              (computedWireFrom
                                x [] t
                                (.gate rInt)) sO :=
                          houtK x
                        _ =
                            xor
                              (xor
                                (computedWireFrom
                                  x [] t
                                  (.gate q1)) sR)
                              sO := by
                            simp only [computedWireFrom, getWire, List.nil_append]
                            rw [hvalR x]
                            simp [hzRw, getWire]
                        _ =
                            xor
                              (xor b1 sR) sO := by
                            simp only [computedWireFrom, getWire, List.nil_append]
                            rw [hb1 x]
                    · by_cases hjq2 : j = q2
                      · subst j
                        apply
                          mod3_r0_const_false
                            (xor
                              (xor b2 sR) sO)
                        intro x
                        calc
                          MOD 3 0 3 x =
                              circuitOutput t x :=
                            (hcompT x).symm
                          _ =
                              xor
                                (computedWireFrom
                                  x [] t
                                  (.gate rInt)) sO :=
                            houtK x
                          _ =
                              xor
                                (xor
                                  (computedWireFrom
                                    x [] t
                                    (.gate q2)) sR)
                                sO := by
                            simp only [computedWireFrom, getWire, List.nil_append]
                            rw [hvalR x]
                            simp [hzRw, getWire]
                          _ =
                              xor
                                (xor b2 sR) sO := by
                            simp only [computedWireFrom, getWire, List.nil_append]
                            rw [hb2 x]
                      · have houtJ :
                            ∀ x,
                              circuitOutput t x =
                                xor
                                  (computedWireFrom
                                    x [] t
                                    (.gate j))
                                  (xor sR sO) := by
                          intro x
                          calc
                            circuitOutput t x =
                                xor
                                  (computedWireFrom
                                    x [] t
                                    (.gate rInt)) sO :=
                              houtK x
                            _ =
                                xor
                                  (xor
                                    (computedWireFrom
                                      x [] t
                                      (.gate j)) sR)
                                  sO := by
                              simp only [computedWireFrom, getWire, List.nil_append]
                              rw [hvalR x]
                              simp [hzRw, getWire]
                            _ =
                                xor
                                  (computedWireFrom
                                    x [] t
                                    (.gate j))
                                  (xor sR sO) :=
                              xor_assoc_bool
                                (computedWireFrom
                                  x [] t
                                  (.gate j))
                                sR sO
                        exact
                          r0_trunc_two_degens_below_ceiling_impossible
                            t hwfT hcompT hlenT
                            (k := j)
                            (ceiling := rInt)
                            (p := q1) (q := q2)
                            hjR
                            (by
                              have h := hrIntInternal
                              rw [hcan.1.2.2] at h
                              omega)
                            (by
                              have h := hq1Internal
                              rw [hcan.1.2.2] at h
                              omega)
                            (by
                              exact hq2r)
                            hq12 hq1NeR
                            (Ne.symm hjq1) (Ne.symm hjq2)
                            (xor sR sO)
                            houtJ hdq1 hdq2
            · exact
                r0_trunc_three_degens_impossible
                  t hwfT hcompT hlenT
                  (k := k)
                  (p := q1) (q := q2)
                  (r := rInt)
                  (by omega)
                  (by
                    simpa [hlenT, hcan.1.2.2]
                      using hq1Internal)
                  (by
                    simpa [hlenT, hcan.1.2.2]
                      using hq2Internal)
                  hrIntInternalT
                  hq12 hq1NeR
                  (by omega)
                  hkq1 hkq2 hkR
                  sO houtK
                  hdq1 hdq2 hdrInt

theorem false_blocked_merge_terminal_impossible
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
    (hs : sPos < c.length)
    (hread1 : ReadsGateAt c r q1)
    (hread2 : ReadsGateAt c r q2)
    (hrInternal : r + 1 < c.length)
    (hreadS : ReadsGateAt c sPos r)
    (hsOut : sPos + 1 = c.length) :
    False := by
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
    exact
      constantGate_dropCircuit4
        i hb1Fixed
  have hb2 :
      ∀ x : Nat → Bool,
        (runCircuitAux x [] t).getD
            q2 false = b2 := by
    unfold t restrictCircuit4
    exact
      constantGate_dropCircuit4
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
    simpa [hlenT, hcan.1.2.2] using hr
  have hsT : sPos < t.length := by
    simpa [hlenT, hcan.1.2.2] using hs
  have hsOutT :
      sPos + 1 = t.length := by
    simpa [hlenT, hcan.1.2.2] using hsOut
  have hgetR :
      t.getD r GATE_DEFAULT =
        t.get ⟨r, hrT⟩ :=
    L4R3EliminationAdapter.getD_eq_get_of_lt
      t r hrT GATE_DEFAULT
  have href1 :
      (t.get ⟨r, hrT⟩).lhs =
          Wire.gate q1 ∨
      (t.get ⟨r, hrT⟩).rhs =
          Wire.gate q1 := by
    unfold ReadsGateAt at hread1T
    rwa [← hgetR]
  have href2 :
      (t.get ⟨r, hrT⟩).lhs =
          Wire.gate q2 ∨
      (t.get ⟨r, hrT⟩).rhs =
          Wire.gate q2 := by
    unfold ReadsGateAt at hread2T
    rwa [← hgetR]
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
  have hposT : 0 < t.length := by
    rw [hlenT]
    omega
  rcases hds with
    ⟨bS, hbS⟩ |
      ⟨zS, sS, hzS, hzneS, hvalS⟩
  · apply mod3_r0_const_false bS
    intro x
    calc
      MOD 3 0 3 x =
          circuitOutput t x :=
        (hcompT x).symm
      _ =
          (runCircuitAux x [] t).getD
            sPos false :=
        circuitOutput_eq_getD_of_last
          t x hposT hsOutT
      _ = bS := hbS x
  · cases hzSw : zS with
    | const b =>
        apply
          mod3_r0_const_false
            (xor b sS)
        intro x
        calc
          MOD 3 0 3 x =
              circuitOutput t x :=
            (hcompT x).symm
          _ =
              (runCircuitAux x [] t).getD
                sPos false :=
            circuitOutput_eq_getD_of_last
              t x hposT hsOutT
          _ =
              xor
                (getWire x
                  (runCircuitAux x [] t)
                  zS) sS :=
            hvalS x
          _ = xor b sS := by
            simp [hzSw, getWire]
    | inp j =>
        apply mod3_r0_proj_false j sS
        intro x
        calc
          MOD 3 0 3 x =
              circuitOutput t x :=
            (hcompT x).symm
          _ =
              (runCircuitAux x [] t).getD
                sPos false :=
            circuitOutput_eq_getD_of_last
              t x hposT hsOutT
          _ =
              xor
                (getWire x
                  (runCircuitAux x [] t)
                  zS) sS :=
            hvalS x
          _ = xor (x j) sS := by
            simp [hzSw, getWire]
    | gate k =>
        have hkLe : k ≤ sPos :=
          hzS k hzSw
        have hkNeS : k ≠ sPos := by
          intro hk
          apply hzneS
          simp [hzSw, hk]
        have hkS : k < sPos := by omega
        have hkT : k < t.length := by omega
        have houtK :
            ∀ x,
              circuitOutput t x =
                xor
                  (computedWireFrom
                    x [] t (.gate k)) sS := by
          intro x
          calc
            circuitOutput t x =
                (runCircuitAux x [] t).getD
                  sPos false :=
              circuitOutput_eq_getD_of_last
                t x hposT hsOutT
            _ =
                xor
                  (getWire x
                    (runCircuitAux x [] t)
                    zS) sS :=
              hvalS x
            _ =
                xor
                  (computedWireFrom
                    x [] t (.gate k)) sS := by
              simp [hzSw, computedWireFrom,
                getWire]
        by_cases hkq1 : k = q1
        · subst k
          exact
            r0_output_const_from_gate
              t hcompT hb1 houtK
        · by_cases hkq2 : k = q2
          · subst k
            exact
              r0_output_const_from_gate
                t hcompT hb2 houtK
          · by_cases hkr : k = r
            · subst k
              exact
                r0_output_const_from_gate
                  t hcompT hbR houtK
            · exact
                r0_trunc_three_degens_impossible
                  t hwfT hcompT hlenT
                  (k := k)
                  (p := q1) (q := q2)
                  (r := r)
                  (by omega)
                  (by
                    have h :=
                      canonical40_direct_and_not_output
                        c hcan hi
                        (BlockedDirectAndAt.isDirect hq1)
                    simpa [hlenT, hcan.1.2.2]
                      using h)
                  (by
                    have h :=
                      canonical40_direct_and_not_output
                        c hcan hi
                        (BlockedDirectAndAt.isDirect hq2)
                    simpa [hlenT, hcan.1.2.2]
                      using h)
                  (by
                    simpa [hlenT, hcan.1.2.2]
                      using hrInternal)
                  hq12
                  (by omega)
                  (by omega)
                  hkq1 hkq2 hkr
                  sS houtK
                  hdq1 hdq2 hdr

theorem false_blocked_terminal_output_impossible
    (c : Circuit)
    (hcan : Canonical40 c)
    {i q1 q2 : Nat}
    (hi : i < 4)
    (hq1Direct :
      IsDirectAndConsumerAt c i q1)
    (hq2Direct :
      IsDirectAndConsumerAt c i q2)
    (hq12 : q1 ≠ q2) :
    False := by
  obtain ⟨hq1, hq2⟩ :=
    canonical40_two_direct_false_blocked
      c hcan hi
      hq1Direct hq2Direct hq12
  rcases
      canonical40_two_direct_false_terminal_classification
        c hcan hi hq1Direct hq2Direct hq12 with
    hsplit | hmerge
  · rcases hsplit with
      ⟨r1, r2, hr1, hr2, hr12,
        hread1, hread2, hterm⟩
    rcases hterm with
      ⟨hr1Out, hr2Int⟩ |
      ⟨hr2Out, hr1Int⟩
    · exact
        false_blocked_split_terminal_impossible
          c hcan hi hq1 hq2 hq12
          hr1 hr2
          hread1 hread2
          hr1Out hr2Int
    · exact
        false_blocked_split_terminal_impossible
          c hcan hi hq2 hq1 hq12.symm
          hr2 hr1
          hread2 hread1
          hr2Out hr1Int
  · rcases hmerge with
      ⟨r, s, hr, hs,
        hread1, hread2, hrInt,
        hreadS, hsOut⟩
    exact
      false_blocked_merge_terminal_impossible
        c hcan hi hq1 hq2 hq12
        hr hs hread1 hread2
        hrInt hreadS hsOut

def directAndAtB
    (c : Circuit) (i k : Nat) : Bool :=
  isAndGateB (c.getD k GATE_DEFAULT) &&
    gateReadsInputB
      (c.getD k GATE_DEFAULT) i

theorem isAndGateB_true_iff
    (gd : GateDef) :
    isAndGateB gd = true ↔
      ∃ a b cc : Bool,
        gd.fn = GateFn.andLike a b cc := by
  cases hfn : gd.fn with
  | xorLike a =>
      simp [isAndGateB, hfn]
  | andLike a b cc =>
      simp [isAndGateB, hfn]

theorem gateReadsInputB_true_iff
    (gd : GateDef) (i : Nat) :
    gateReadsInputB gd i = true ↔
      gd.lhs = Wire.inp i ∨
      gd.rhs = Wire.inp i := by
  cases hl : gd.lhs <;>
    cases hr : gd.rhs <;>
    simp [gateReadsInputB, wireIsInputB,
      hl, hr]

theorem directAndAtB_true_iff
    (c : Circuit) (i k : Nat)
    (hk : k < c.length) :
    directAndAtB c i k = true ↔
      IsDirectAndConsumerAt c i k := by
  unfold directAndAtB
  constructor
  · intro h
    have hand :
        isAndGateB
            (c.getD k GATE_DEFAULT) = true ∧
          gateReadsInputB
            (c.getD k GATE_DEFAULT) i = true := by
      simpa using h
    obtain ⟨a, b, cc, hfn⟩ :=
      (isAndGateB_true_iff
        (c.getD k GATE_DEFAULT)).1 hand.1
    have hread :=
      (gateReadsInputB_true_iff
        (c.getD k GATE_DEFAULT) i).1 hand.2
    exact ⟨hk, a, b, cc, hfn, hread⟩
  · intro h
    rcases h with
      ⟨_hk, a, b, cc, hfn, hread⟩
    have hand :
        isAndGateB
            (c.getD k GATE_DEFAULT) = true :=
      (isAndGateB_true_iff
        (c.getD k GATE_DEFAULT)).2
        ⟨a, b, cc, hfn⟩
    have hreads :
        gateReadsInputB
            (c.getD k GATE_DEFAULT) i = true :=
      (gateReadsInputB_true_iff
        (c.getD k GATE_DEFAULT) i).2 hread
    rw [hand, hreads]; rfl

theorem exists_two_distinct_filter
    {α : Type}
    [DecidableEq α]
    (xs : List α)
    (pred : α → Bool)
    (hnd : xs.Nodup)
    (hlen :
      2 ≤ (xs.filter pred).length) :
    ∃ a b : α,
      a ∈ xs ∧
      b ∈ xs ∧
      a ≠ b ∧
      pred a = true ∧
      pred b = true := by
  induction xs with
  | nil =>
      simp at hlen
  | cons a rest ih =>
      have hnd' :=
        List.nodup_cons.mp hnd
      rcases hnd' with ⟨hanot, hrestnd⟩
      by_cases ha : pred a = true
      · have hrestPos :
            0 <
              (rest.filter pred).length := by
          simp [ha] at hlen
          omega
        obtain ⟨b, hbFilt⟩ :=
          List.exists_mem_of_length_pos hrestPos
        have hb :=
          List.mem_filter.1 hbFilt
        refine
          ⟨a, b,
            by simp,
            by simp [hb.1],
            ?_, ha, hb.2⟩
        intro hab
        subst b
        exact hanot hb.1
      · have haFalse :
            pred a = false := by
          cases hpa : pred a <;> simp_all
        have hlenRest :
            2 ≤ (rest.filter pred).length := by
          simpa [haFalse] using hlen
        obtain
          ⟨u, v, hu, hv, huv,
            hpu, hpv⟩ :=
          ih hrestnd hlenRest
        exact
          ⟨u, v,
            by simp [hu],
            by simp [hv],
            huv, hpu, hpv⟩

theorem two_direct_consumers_of_count_ge_two
    (c : Circuit)
    {i : Nat}
    (htwo :
      2 ≤ directAndConsumerCount c i) :
    ∃ q1 q2 : Nat,
      q1 ≠ q2 ∧
      IsDirectAndConsumerAt c i q1 ∧
      IsDirectAndConsumerAt c i q2 := by
  unfold directAndConsumerCount at htwo
  obtain
    ⟨q1, q2, hq1Range, hq2Range,
      hne, hq1Pred, hq2Pred⟩ :=
    exists_two_distinct_filter
      (List.range c.length)
      (fun k => directAndAtB c i k)
      List.nodup_range
      (by
        simpa [directAndAtB] using htwo)
  have hq1 :
      q1 < c.length := by
    simpa using hq1Range
  have hq2 :
      q2 < c.length := by
    simpa using hq2Range
  exact
    ⟨q1, q2, hne,
      (directAndAtB_true_iff
        c i q1 hq1).1 hq1Pred,
      (directAndAtB_true_iff
        c i q2 hq2).1 hq2Pred⟩

theorem canonical40_R3PrimaryAndUnique40
    (c : Circuit)
    (hcan : Canonical40 c) :
    R3PrimaryAndUnique40 c := by
  intro i hi
  apply Classical.byContradiction
  intro hnot
  have htwo :
      2 ≤ directAndConsumerCount c i := by omega
  obtain
    ⟨q1, q2, hq12,
      hq1, hq2⟩ :=
    two_direct_consumers_of_count_ge_two
      c htwo
  exact
    false_blocked_terminal_output_impossible
      c hcan hi hq1 hq2 hq12

end L4R3TerminalOutputComplete
