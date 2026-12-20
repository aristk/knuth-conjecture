import KnuthConjecture.Small.L4R4DeletePrivateWave
import KnuthConjecture.Small.L4R4PrivateSourceDead
import KnuthConjecture.Small.L4R4TwoLeafPrivateSourceWaveFrontier

set_option autoImplicit false
namespace L4R4PrivateSourceBranch
open L4Canonical
open L4R3CascadeLength
open L4R3RestrictionBridge
open L4R3Antichain
open L4R3ReplaceGateAt
open L4R3TerminalOutputComplete
open L4OutputBypassLong
open L4OutputBypassR2Closure
open L4Parity
open L4R4TwoLeafFirstRootEscape
open R1Star

private theorem readsGateAt_replaceGateAt_of_ne
    (c : Circuit) {p q u : Nat}
    (hp : p < c.length) (hq : q < c.length)
    (hpq : p ≠ q) (gd : GateDef)
    (hread : ReadsGateAt c p u) :
    ReadsGateAt (L4R3ReplaceGateAt.replaceGateAt q gd c) p u := by
  unfold ReadsGateAt at hread ⊢
  rw [L4Parity.replaceGateAt_getD_of_ne c hq hp hpq gd]
  exact hread

private theorem xor_const_input_shape_degenAllX
    (c : Circuit) (hwf : WFFrom 0 c)
    {p v : Nat} (hp : p < c.length)
    (bias fixed : Bool)
    (hshape :
      ((c.get ⟨p, hp⟩).lhs = Wire.const fixed ∧
       (c.get ⟨p, hp⟩).rhs = Wire.inp v) ∨
      ((c.get ⟨p, hp⟩).rhs = Wire.const fixed ∧
       (c.get ⟨p, hp⟩).lhs = Wire.inp v))
    (hfn : (c.get ⟨p, hp⟩).fn = GateFn.xorLike bias) :
    DegenAllX c p := by
  right
  refine ⟨Wire.inp v, xor fixed bias, ?_, by simp, ?_⟩
  · intro k hk
    cases hk
  · intro x
    rw [runCircuitAux_getD_self x c hwf p hp]
    rcases hshape with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · rw [hfn, hl, hr]
      simp only [evalGate, getWire]
      cases fixed <;> cases bias <;> cases hv : x v <;> rfl
    · rw [hfn, hl, hr]
      simp only [evalGate, getWire]
      cases fixed <;> cases bias <;> cases hv : x v <;> rfl

theorem and_second_reader_private_source_branch_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {root i j u s g : Nat} {bias a b cc : Bool}
    (hroot : root + 1 < c.length)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hij : i ≠ j)
    (hleft : (c.getD root GATE_DEFAULT).lhs = Wire.inp i)
    (hright : (c.getD root GATE_DEFAULT).rhs = Wire.inp j)
    (hu : u < 4) (huLeaf : u = i ∨ u = j)
    (hs : s < c.length) (hsNeRoot : s ≠ root)
    (hsFn : (c.getD s GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hsource :
      ((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∧
       (c.getD s GATE_DEFAULT).rhs = Wire.gate g) ∨
      ((c.getD s GATE_DEFAULT).rhs = Wire.inp u ∧
       (c.getD s GATE_DEFAULT).lhs = Wire.gate g))
    (hg : g < s) (hgPrivate : gateOutDeg c g = 1) :
    False := by
  obtain ⟨block, out, q, hblock, hsq, hq, _, _,
    hsReadG, _, hrootNeG, hrootNeS, hrootNeQ,
    _, _, _, hwfFixed, hlenFixed,
    _, _, _, _, _, _, hqReadFixed,
    houtFixed⟩ :=
      L4R4TwoLeafFirstRootEscape.and_second_reader_private_source_wave_frontier
        c hcan hroot hrootDeg hleft hright hu huLeaf
        hs hsNeRoot hsFn hsource hg hgPrivate

  let fixed := fixInput u block c
  let constGate := syntacticConstGate out
  let c1 := replaceGateAt s constGate fixed

  have hfixedS : s < fixed.length := by
    simpa [fixed, fixInput_length] using hs
  have hnoRefC1 : noRefTo g c1 :=
    unique_source_noRef_after_fix_replace
      c u block hgPrivate hs hsReadG
      constGate (by simp [constGate, syntacticConstGate])
      (by simp [constGate, syntacticConstGate])

  have hwfC1 : WFFrom 0 c1 := by
    dsimp [c1]
    apply WFFrom_replaceGateAt 0 fixed hwfFixed s constGate
    all_goals trivial

  have hrunC1 : ∀ x,
      runCircuitAux x [] c1 = runCircuitAux x [] fixed :=
    replace_constant_gate_preserves_run
      fixed hwfFixed hfixedS houtFixed

  have hqFixed : q < fixed.length := by
    simpa [fixed, fixInput_length] using hq
  have hqReadC1 : ReadsGateAt c1 q s := by
    exact readsGateAt_replaceGateAt_of_ne
      fixed hqFixed hfixedS (by omega) constGate hqReadFixed

  have hgC1 : g < c1.length := by
    dsimp [c1]
    rw [replaceGateAt_length]
    omega
  let d4 := deleteGate g c1

  have hwfD4 : WFFrom 0 d4 :=
    WFFrom_deleteGate g c1 hgC1 hwfC1 hnoRefC1
  have hrunD4 : ∀ x,
      runCircuitAux x [] d4 =
        removeAt g (runCircuitAux x [] c1) := by
    intro x
    exact deleteGate_correct g x c1 hgC1 hnoRefC1
  have hlenD4 : d4.length = 5 := by
    dsimp [d4]
    rw [deleteGate_length g c1 hgC1, replaceGateAt_length,
      fixInput_length, hcan.1.2.2]

  have hd4Out : ∀ x, circuitOutput d4 x = circuitOutput fixed x := by
    intro x
    unfold circuitOutput
    rw [hrunD4 x, hrunC1 x]
    exact removeAt_getLastD_eq_of_ne_last
      (runCircuitAux x [] fixed) false g (by
        rw [runCircuitAux_length]
        omega)

  have hconstD4 : ∀ x,
      (runCircuitAux x [] d4).getD (s - 1) false = out := by
    intro x
    rw [hrunD4 x, L4Parity.removeAt_getD_gt
      (runCircuitAux x [] c1) false s g (by omega)]
    rw [hrunC1 x]
    exact houtFixed x

  have hsD4 : s - 1 < d4.length := by
    rw [hlenD4]
    rw [hcan.1.2.2] at hq
    omega
  have hqD4 : q - 1 < d4.length := by
    rw [hlenD4]
    rw [hcan.1.2.2] at hq
    omega
  have hqC1 : q < c1.length := by
    dsimp [c1]
    rw [replaceGateAt_length]
    exact hqFixed
  have hqReadD4 : ReadsGateAt d4 (q - 1) (s - 1) :=
    ReadsGateAt_deleteGate_after c1 hgC1 hqC1 (by omega)
      (by omega) hqReadC1
  have hqReadD4' := hqReadD4
  unfold ReadsGateAt at hqReadD4'
  rw [L4R3EliminationAdapter.getD_eq_get_of_lt
    d4 (q - 1) hqD4 GATE_DEFAULT] at hqReadD4'
  have hdegQD4 : DegenAllX d4 (q - 1) :=
    cascade_degenAllX d4 hwfD4 (s - 1) out hconstD4
      (q - 1) hqD4 hqReadD4'

  have hrootC : root < c.length := by omega
  have hrootFixedC : root < fixed.length := by
    simpa [fixed, fixInput_length] using hrootC
  have hrootFixedDef :
      fixed.getD root GATE_DEFAULT =
        fixInputGate u block (c.getD root GATE_DEFAULT) := by
    rw [L4R3EliminationAdapter.getD_eq_get_of_lt
      fixed root hrootFixedC GATE_DEFAULT]
    rw [L4R3EliminationAdapter.getD_eq_get_of_lt
      c root hrootC GATE_DEFAULT]
    rw [fixInput_get_of_lt c u block hrootC]
  have hrootOrigDef :
      c.getD root GATE_DEFAULT =
        { fn := GateFn.xorLike bias
          lhs := Wire.inp i
          rhs := Wire.inp j } := by
    cases hgd : c.getD root GATE_DEFAULT with
    | mk fn lhs rhs =>
        simp only [hgd] at hrootFn hleft hright
        cases hrootFn
        cases hleft
        cases hright
        rfl
  have hrootFixedShape :
      ((u = i ∧
        (fixed.getD root GATE_DEFAULT).fn = GateFn.xorLike bias ∧
        (fixed.getD root GATE_DEFAULT).lhs = Wire.const block ∧
        (fixed.getD root GATE_DEFAULT).rhs = Wire.inp j) ∨
       (u = j ∧
        (fixed.getD root GATE_DEFAULT).fn = GateFn.xorLike bias ∧
        (fixed.getD root GATE_DEFAULT).lhs = Wire.inp i ∧
        (fixed.getD root GATE_DEFAULT).rhs = Wire.const block)) := by
    rcases huLeaf with hui | huj
    · have hui' : i = u := hui.symm
      have hjNeU : j ≠ u := by
        intro hj
        exact hij (hui'.trans hj.symm)
      left
      refine ⟨hui, ?_⟩
      rw [hrootFixedDef, hrootOrigDef]
      simp [fixInputGate, fixInputWire, hui', hjNeU]
    · have huj' : j = u := huj.symm
      have hiNeU : i ≠ u := by
        intro hi
        exact hij (hi.trans huj'.symm)
      right
      refine ⟨huj, ?_⟩
      rw [hrootFixedDef, hrootOrigDef]
      simp [fixInputGate, fixInputWire, huj', hiNeU]

  have hrootC1Def :
    c1.getD root GATE_DEFAULT = fixed.getD root GATE_DEFAULT := by
    dsimp [c1]
    exact replaceGateAt_getD_of_ne fixed hfixedS
      hrootFixedC
      hrootNeS constGate

  have hrootC1 : root < c1.length := by
    dsimp [c1]
    rw [replaceGateAt_length]
    exact hrootFixedC

  let rootD := if root < g then root else root - 1
  have hrootD4Def :
      d4.getD rootD GATE_DEFAULT =
        shiftGate g (fixed.getD root GATE_DEFAULT) := by
    by_cases hrg : root < g
    · have hget := deleteGate_getD_before c1 hgC1 hrootC1 hrg
      rw [hrootC1Def] at hget
      simpa [d4, rootD, hrg] using hget
    · have hgr : g < root := by omega
      have hget := deleteGate_getD_after c1 hgC1 hrootC1 hgr
      rw [hrootC1Def] at hget
      simpa [d4, rootD, hrg] using hget

  have hrootD4Shape :
      ((u = i ∧
        (d4.getD rootD GATE_DEFAULT).fn = GateFn.xorLike bias ∧
        (d4.getD rootD GATE_DEFAULT).lhs = Wire.const block ∧
        (d4.getD rootD GATE_DEFAULT).rhs = Wire.inp j) ∨
       (u = j ∧
        (d4.getD rootD GATE_DEFAULT).fn = GateFn.xorLike bias ∧
        (d4.getD rootD GATE_DEFAULT).lhs = Wire.inp i ∧
        (d4.getD rootD GATE_DEFAULT).rhs = Wire.const block)) := by
    rw [hrootD4Def]
    rcases hrootFixedShape with hleft | hright
    · left
      rcases hleft with ⟨hui, hfn, hl, hr⟩
      refine ⟨hui, ?_, ?_, ?_⟩
      · simpa [shiftGate] using hfn
      · change shiftDownWire g
          (fixed.getD root GATE_DEFAULT).lhs = Wire.const block
        rw [hl]
        rfl
      · change shiftDownWire g
          (fixed.getD root GATE_DEFAULT).rhs = Wire.inp j
        rw [hr]
        rfl
    · right
      rcases hright with ⟨huj, hfn, hl, hr⟩
      refine ⟨huj, ?_, ?_, ?_⟩
      · simpa [shiftGate] using hfn
      · change shiftDownWire g
          (fixed.getD root GATE_DEFAULT).lhs = Wire.inp i
        rw [hl]
        rfl
      · change shiftDownWire g
          (fixed.getD root GATE_DEFAULT).rhs = Wire.const block
        rw [hr]
        rfl

  have hrootD : rootD + 1 < d4.length := by
    rw [hlenD4]
    rw [hcan.1.2.2] at hroot hq
    by_cases hrg : root < g
    · simp [rootD, hrg]
      omega
    · have hgr : g < root := by omega
      simp [rootD, hrg]
      omega
  have hrootDlt4 : rootD < d4.length := by omega
  have hdegRootD4 : DegenAllX d4 rootD := by
    have hrootD4ShapeFin := hrootD4Shape
    rw [L4R3EliminationAdapter.getD_eq_get_of_lt
      d4 rootD hrootDlt4 GATE_DEFAULT] at hrootD4ShapeFin
    rcases hrootD4ShapeFin with hleft | hright
    · rcases hleft with ⟨_, hfn, hl, hr⟩
      exact xor_const_input_shape_degenAllX d4 hwfD4 hrootDlt4
        (v := j) bias block (Or.inl ⟨hl, hr⟩) hfn
    · rcases hright with ⟨_, hfn, hl, hr⟩
      exact xor_const_input_shape_degenAllX d4 hwfD4 hrootDlt4
        (v := i) bias block (Or.inr ⟨hr, hl⟩) hfn

  let d3 := dropCircuit4 u d4
  have hwfD3 : WFFrom 0 d3 :=
    WFFrom_dropCircuit4 0 u d4 hwfD4
  have hlenD3 : d3.length = 5 := by
    dsimp [d3]
    rw [dropCircuit4_length, hlenD4]
  have hcompD3 :
      ∀ x, circuitOutput d3 x =
        (if block then MOD 3 2 3 x else MOD 3 0 3 x) := by
    intro x
    dsimp [d3]
    rw [circuitOutput_dropCircuit4, hd4Out]
    rw [fixInput_correct_allX]
    rw [hcan.1.2.1]
    cases block with
    | false => exact MOD3_4_drop_false u hu x
    | true => exact MOD3_4_drop_true u hu x

  have hdegRootD3 : DegenAllX d3 rootD :=
    DegenAllX_dropCircuit4 u d4 rootD hdegRootD4
  have hdegSD3 : DegenAllX d3 (s - 1) :=
    DegenAllX_dropCircuit4 u d4 (s - 1) (Or.inl ⟨out, hconstD4⟩)
  have hdegQD3 : DegenAllX d3 (q - 1) :=
    DegenAllX_dropCircuit4 u d4 (q - 1) hdegQD4

  have hrootSDistinct : rootD ≠ s - 1 := by
    by_cases hrg : root < g
    · simp [rootD, hrg]
      omega
    · have hgr : g < root := by omega
      simp [rootD, hrg]
      omega
  have hrootDInternal : rootD + 1 < d3.length := by
    simpa [hlenD3, hlenD4] using hrootD
  have hsDInternal : (s - 1) + 1 < d3.length := by
    rw [hlenD3]
    rw [hcan.1.2.2] at hq
    omega
  have hrootDlt : rootD < d3.length := by
    omega
  have hsDlt : s - 1 < d3.length := by
    simpa [hlenD3, hlenD4] using hsD4
  have hqDlt : q - 1 < d3.length := by
    simpa [hlenD3, hlenD4] using hqD4

  by_cases hqOut : q + 1 = c.length
  · have hqDOut : (q - 1) + 1 = d3.length := by
      rw [hcan.1.2.2] at hqOut
      rw [hlenD3]
      omega
    cases block with
    | false =>
        exact length5_r0_output_two_internal_impossible
          d3 hwfD3 (by simpa using hcompD3) hlenD3
          (hqDlt) hqDOut hrootDInternal hsDInternal
          hrootSDistinct hdegQD3 hdegRootD3 hdegSD3
    | true =>
        have hcompR2 : ∀ x,
            circuitOutput (dropCircuit4 u d4) x = MOD 3 2 3 x := by
          intro x
          simpa [d3] using hcompD3 x
        exact length5_r2_output_degenerate_with_internal_impossible
          d4 hwfD4 hlenD4 u
          hcompR2
          hqD4 (by rw [hcan.1.2.2] at hqOut; rw [hlenD4]; omega)
          (by rw [hlenD4]; omega) (by omega)
          hdegQD4 hdegRootD4
  · have hqDInternal : (q - 1) + 1 < d3.length := by
      rw [hcan.1.2.2] at hqOut
      rw [hlenD3]
      omega
    have hrootDNeQ : rootD ≠ q - 1 := by
      by_cases hrg : root < g
      · simp [rootD, hrg]
        omega
      · have hgr : g < root := by omega
        simp [rootD, hrg]
        omega
    have hqDNeS : q - 1 ≠ s - 1 := by omega
    obtain ⟨e, heWF, heOut, heLen⟩ :=
      eliminate3_any_allX_length d3 hwfD3
        hrootDlt hqDlt (by omega)
        hrootDNeQ hrootSDistinct hqDNeS
        hrootDInternal hqDInternal hsDInternal
        hdegRootD3 hdegQD3 hdegSD3
    have heComp : ∀ x,
        circuitOutput e x =
          (if block then MOD 3 2 3 x else MOD 3 0 3 x) := by
      intro x
      rw [heOut x]
      exact hcompD3 x
    cases block with
    | false =>
        exact lower_r0_contra_of_len_le_two_local
          heWF (by intro x; simpa using heComp x) (by omega)
    | true =>
        have hlow := L3StructuralLower.lower_r2_wf heWF (by intro x; simpa using heComp x)
        omega

end L4R4PrivateSourceBranch
