import KnuthConjecture.Small.L4OutputBypassR2Closure
import KnuthConjecture.Small.L4R4Gate0Mixed
import KnuthConjecture.Small.L4R4PrimaryTree

set_option autoImplicit false
namespace L4R4MixedBlocker

end L4R4MixedBlocker
namespace L4Parity
open L4Canonical
open L4R3Antichain
open L4R3CascadeLength
open L4R3RestrictionBridge
open L4R3FalseBlockedCore
open L4SixGateActualSlack
open L4OutputBypassR2Closure
open L4R3TrueBlockedOutput

theorem canonical40_gate0_mixed_block_wave
    (c : Circuit)
    (hcan : Canonical40 c)
    {i : Nat}
    (hi : i < 4)
    {bias : Bool}
    (h0fn :
      (c.getD 0 GATE_DEFAULT).fn =
        GateFn.xorLike bias)
    (h0read :
      (c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∨
      (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i)
    (hhas :
      inputHasNonlinearConsumerB c i = true) :
    ∃ m t : Nat, ∃ block out : Bool,
      0 < m ∧
      m < t ∧
      m + 1 < c.length ∧
      t < c.length ∧
      BlockedDirectAndAt c i m block ∧
      ReadsGateAt c t m ∧
      (∀ s : Nat,
        s < c.length →
        ReadsGateAt c s m →
        s = t) ∧
      (∀ x : Nat → Bool,
        (runCircuitAux x []
          (fixInput i block c)).getD m false =
            out) ∧
      DegenAllX (fixInput i block c) 0 ∧
      DegenAllX (fixInput i block c) m ∧
      DegenAllX (fixInput i block c) t ∧
      (t + 1 = c.length ∨
        ∃ d : Circuit,
          WFFrom 0 d ∧
          (∀ x : Nat → Bool,
            circuitOutput d x =
              circuitOutput
                (fixInput i block c) x) ∧
          d.length = 3) := by

  obtain
    ⟨m, t, a, b, cc,
      hmPos,
      hmInternal,
      htLt,
      hmt,
      hmfn,
      hmread,
      _hdegI,
      htRead,
      htUnique⟩ :=
    canonical40_gate0_mixed_input_chain
      c hcan hi h0fn h0read hhas

  have hmLt : m < c.length := by omega

  have hmDirect :
      IsDirectAndConsumerAt c i m :=
    ⟨hmLt, a, b, cc, hmfn, hmread⟩

  obtain ⟨block, hblock⟩ :=
    directAnd_has_block hmDirect

  let fixed := fixInput i block c

  have hwfFixed : WFFrom 0 fixed := by
    simpa [fixed] using WFFrom_fixInput 0 i block c hcan.1.1

  have hlenFixed : fixed.length = c.length := by
    simp [fixed, fixInput_length]

  have h0Lt : 0 < c.length := by
    rw [hcan.1.2.2]
    omega

  have h0Fixed : 0 < fixed.length := by omega
  have hmFixed : m < fixed.length := by omega
  have htFixed : t < fixed.length := by omega

  have hget0 :
      c.getD 0 GATE_DEFAULT =
        c.get ⟨0, h0Lt⟩ :=
    L4ActualGraphCounts.getD_eq_get_of_lt
      c 0 h0Lt GATE_DEFAULT

  have h0readGet :
      (c.get ⟨0, h0Lt⟩).lhs = Wire.inp i ∨
      (c.get ⟨0, h0Lt⟩).rhs = Wire.inp i := by
    rw [← hget0]
    exact h0read

  have hdeg0 : DegenAllX fixed 0 := by
    simpa [fixed] using
      fixInput_degenAllX i block c hcan.1.1 0 h0Lt h0readGet

  obtain ⟨out, hout⟩ :=
    blockedDirectAnd_constant_after_fix
      c hcan.1.1 hblock

  have hdegM :
      DegenAllX fixed m :=
    Or.inl ⟨out, hout⟩

  have htReadFixed : ReadsGateAt fixed t m := by
    simpa [fixed] using fixInput_preserves_gate_read c i block htLt htRead

  have htReadFixedRaw :
      (fixed.getD t GATE_DEFAULT).lhs = Wire.gate m ∨
      (fixed.getD t GATE_DEFAULT).rhs = Wire.gate m := htReadFixed

  have hgetT :
      fixed.getD t GATE_DEFAULT =
        fixed.get ⟨t, htFixed⟩ :=
    L4ActualGraphCounts.getD_eq_get_of_lt
      fixed t htFixed GATE_DEFAULT

  have htReadGet :
      (fixed.get ⟨t, htFixed⟩).lhs =
          Wire.gate m ∨
      (fixed.get ⟨t, htFixed⟩).rhs =
          Wire.gate m := by
    rw [← hgetT]
    exact htReadFixedRaw

  have hdegT :
      DegenAllX fixed t :=
    cascade_degenAllX
      fixed hwfFixed
      m out hout
      t htFixed htReadGet

  refine
    ⟨m, t, block, out,
      hmPos,
      hmt,
      hmInternal,
      htLt,
      hblock,
      htRead,
      htUnique,
      hout,
      hdeg0,
      hdegM,
      hdegT,
      ?_⟩

  by_cases htOut :
      t + 1 = c.length

  · exact Or.inl htOut

  · right

    have htInternal :
        t + 1 < c.length := by omega

    have h0InternalFixed :
        0 + 1 < fixed.length := by
      rw [hlenFixed, hcan.1.2.2]
      omega

    have hmInternalFixed :
        m + 1 < fixed.length := by
      rw [hlenFixed]
      exact hmInternal

    have htInternalFixed :
        t + 1 < fixed.length := by
      rw [hlenFixed]
      exact htInternal

    have hmNe0 : m ≠ 0 := by omega

    have h0NeT : 0 ≠ t := by omega

    obtain
      ⟨d, hwfD, houtD, hlenD⟩ :=
      elimination_step_cascade_length
        fixed hwfFixed
        m 0 t
        hmFixed
        h0Fixed
        htFixed
        hmNe0
        h0NeT
        hmInternalFixed
        h0InternalFixed
        htInternalFixed
        out
        hout
        hdeg0
        htReadFixedRaw

    have hlenD3 :
        d.length = 3 := by
      rw [hlenFixed, hcan.1.2.2] at hlenD
      omega

    exact
      ⟨d,
        hwfD,
        houtD,
        hlenD3⟩

theorem canonical40_gate0_mixed_block_is_false
    (c : Circuit)
    (hcan : Canonical40 c)
    {i : Nat}
    (hi : i < 4)
    {bias : Bool}
    (h0fn :
      (c.getD 0 GATE_DEFAULT).fn =
        GateFn.xorLike bias)
    (h0read :
      (c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∨
      (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i)
    (hhas :
      inputHasNonlinearConsumerB c i = true) :
    ∃ m t : Nat,
      0 < m ∧
      m < t ∧
      m + 1 < c.length ∧
      t < c.length ∧
      BlockedDirectAndAt c i m false ∧
      ReadsGateAt c t m ∧
      (∀ s : Nat,
        s < c.length →
        ReadsGateAt c s m →
        s = t) ∧
      (∃ bout : Bool,
        (∀ x : Nat → Bool,
          (runCircuitAux x []
            (fixInput i false c)).getD m false =
              bout) ∧
        DegenAllX (fixInput i false c) 0 ∧
        DegenAllX (fixInput i false c) m ∧
        DegenAllX (fixInput i false c) t ∧
        (t + 1 = c.length ∨
          ∃ d : Circuit,
            WFFrom 0 d ∧
            (∀ x : Nat → Bool,
              circuitOutput d x =
                circuitOutput
                  (fixInput i false c) x) ∧
            d.length = 3)) := by

  obtain
    ⟨m, t, block, bout,
      hmPos,
      hmt,
      hmInternal,
      htLt,
      hblock,
      htRead,
      htUnique,
      houtM,
      hdeg0,
      hdegM,
      hdegT,
      hterminal⟩ :=
    canonical40_gate0_mixed_block_wave
      c hcan hi h0fn h0read hhas

  have hmLt : m < c.length := by omega

  have hmNe0 : m ≠ 0 := by omega

  have h0Lt : 0 < c.length := by
    rw [hcan.1.2.2]
    omega

  cases block with
  | false =>
      exact
        ⟨m, t,
          hmPos,
          hmt,
          hmInternal,
          htLt,
          hblock,
          htRead,
          htUnique,
          ⟨bout,
            houtM,
            hdeg0,
            hdegM,
            hdegT,
            hterminal⟩⟩

  | true =>
      exfalso

      let fixed := fixInput i true c

      have hwfFixed : WFFrom 0 fixed := by
        simpa [fixed] using WFFrom_fixInput 0 i true c hcan.1.1

      have hlenFixed : fixed.length = c.length := by
        simp [fixed, fixInput_length]

      have hlen6 : fixed.length = 6 := by
        rw [hlenFixed]
        exact hcan.1.2.2
      have hmFixed : m < fixed.length := by omega
      have htFixed : t < fixed.length := by omega
      have h0Fixed : 0 < fixed.length := by omega
      have hmInternalFixed : m + 1 < fixed.length := by omega

      have h0InternalFixed :
          0 + 1 < fixed.length := by
        rw [hlen6]
        omega

      have hcompDrop :
          ∀ x : Nat → Bool,
            circuitOutput
                (dropCircuit4 i fixed) x =
              MOD 3 2 3 x := by
        intro x
        dsimp [fixed]
        simpa [restrictCircuit4] using
          restrictCircuit4_true_computes_r2
            c hcan.1.2.1 hi x

      rcases hterminal with
        htOutput | hinterior

      · have htOutputFixed :
            t + 1 = fixed.length := by
          rw [hlenFixed]
          exact htOutput

        exact
          length6_r2_output_degenerate_with_two_internal_impossible
            fixed
            hwfFixed
            hlen6
            i
            hcompDrop
            htFixed
            htOutputFixed
            hmInternalFixed
            h0InternalFixed
            hmNe0
            hdegT
            hdegM
            hdeg0

      · obtain
          ⟨d, hwfD, houtD, hlenD⟩ :=
          hinterior

        let d3 := dropCircuit4 i d

        have hwfD3 : WFFrom 0 d3 := by
          simpa [d3] using WFFrom_dropCircuit4 0 i d hwfD

        have houtD3 : ∀ x : Nat → Bool,
            circuitOutput d3 x = circuitOutput (dropCircuit4 i fixed) x := by
          simpa [d3] using dropCircuit4_preserves_output_eq i houtD

        have hcompD3 :
            ∀ x : Nat → Bool,
              circuitOutput d3 x =
                MOD 3 2 3 x := by
          intro x
          rw [houtD3 x]
          exact hcompDrop x

        have hlenD3 : d3.length = 3 := by
          dsimp [d3]
          rw [dropCircuit4_length]
          exact hlenD

        exact
          lower_r2_contra_of_len_le_three
            hwfD3
            hcompD3
            (by omega)

end L4Parity
