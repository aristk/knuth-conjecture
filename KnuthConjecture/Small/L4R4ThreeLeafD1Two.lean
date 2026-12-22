import KnuthConjecture.Foundations.BooleanRing
import KnuthConjecture.Small.L4R4ThreeLeafShape
import KnuthConjecture.Small.L4R4ThreeLeafXcountExact

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
namespace L4R4ThreeLeafD1Two
open L4Canonical
open L4Parity
open L4ActualGraphCounts
open L4R4PrimaryTree
open L4R4ThreeLeafXcountExact
open L4R4ThreeLeafShape
open L4FormulaUnrollBridge
open L4R3ReplaceGateAt
open R1Star

/-- Replace every tagged occurrence of gate `root` by one opaque wire
    variable.  Unlike `TaggedUnroll`, this transformation really does stop
    at the selected internal gate.  It is performed *after* the certified
    full unroll, so no new circuit-unrolling relation is required. -/
def cutAtRoot (root : Nat) : TaggedFormula → BFormula Wire
  | .var i => .var (.inp i.1)
  | .gate q fn L R =>
      if q = root then
        .var (.gate root)
      else
        match fn with
        | .xorLike bias =>
            .xorLike bias (cutAtRoot root L) (cutAtRoot root R)
        | .andLike a b cc =>
            .andLike a b cc (cutAtRoot root L) (cutAtRoot root R)

/-- Environment used to evaluate a root-cut formula against an actual
    circuit input.  Primary leaves get their original values and the opaque
    root variable gets the root's actual computed signal. -/
def rootCutEnv
    (c : Circuit) (root : Nat) (x : Fin 4 → Bool) : Wire → Bool
  | .inp i => lift4 x i
  | .const b => b
  | .gate q =>
      if q = root then
        computedWireFrom (lift4 x) [] c (.gate root)
      else false

/-- The post-unroll root cut is semantics preserving when the new opaque
    root variable is interpreted by the actual root signal. -/
theorem cutAtRoot_eval_eq_tagged
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (root : Nat)
    {w : Wire} {T : TaggedFormula}
    (hT : TaggedUnroll c w T) :
    ∀ x : Fin 4 → Bool,
      BFormula.eval (cutAtRoot root T) (rootCutEnv c root x) =
        TaggedFormula.eval T x := by
  induction hT with
  | input i hi =>
      intro x
      simp [cutAtRoot, rootCutEnv, BFormula.eval,
        TaggedFormula.eval, lift4, hi]
  | gate q hq hL hR ihL ihR =>
      intro x
      by_cases hqr : q = root
      · subst q
        have heval :=
          TaggedUnroll.eval_eq_computedWire
            c hwf (TaggedUnroll.gate root hq hL hR) x
        simpa [cutAtRoot, rootCutEnv, BFormula.eval] using heval.symm
      · cases hfn : (c.getD q GATE_DEFAULT).fn with
        | xorLike bias =>
            simp [cutAtRoot, hqr,
              BFormula.eval, TaggedFormula.eval, ihL x, ihR x]
        | andLike a b cc =>
            simp [cutAtRoot, hqr,
              BFormula.eval, TaggedFormula.eval, ihL x, ihR x]

/-- Root cutting the certified full output unroll gives a formula with the
    same circuit-output semantics under `rootCutEnv`. -/
theorem cutAtRoot_output_semantics
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hpos : 0 < c.length)
    (root : Nat)
    {T : TaggedFormula}
    (hT : TaggedUnroll c (.gate (c.length - 1)) T) :
    ∀ x : Fin 4 → Bool,
      BFormula.eval (cutAtRoot root T) (rootCutEnv c root x) =
        circuitOutput c (lift4 x) := by
  intro x
  calc
    BFormula.eval (cutAtRoot root T) (rootCutEnv c root x) =
        TaggedFormula.eval T x :=
      cutAtRoot_eval_eq_tagged c hwf root hT x
    _ = circuitOutput c (lift4 x) :=
      output_unroll_eval_eq_circuitOutput c hwf hpos hT x

/-- Canonicality supplies a certified full output unroll; cutting it at the
    selected primary-tree root therefore yields an actual root-cut formula
    computing `MOD 3 0 4` under `rootCutEnv`.  This is the semantic bridge
    needed by the derivative/cofactor argument; the still-missing part is
    its exact leaf-occurrence profile. -/
theorem canonical40_selected_root_cut_formula
    (c : Circuit)
    (hcan : Canonical40 c)
    (Tsel : SelectedPrimaryParityTree c) :
    ∃ Tfull : TaggedFormula,
      TaggedUnroll c (.gate (c.length - 1)) Tfull ∧
      ∀ x : Fin 4 → Bool,
        BFormula.eval (cutAtRoot Tsel.root Tfull)
            (rootCutEnv c Tsel.root x) =
          MOD 3 0 4 (lift4 x) := by
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hpos : 0 < c.length := by
    rw [hcan.1.2.2]
    omega
  have hlast : c.length - 1 < c.length := by omega
  obtain ⟨Tfull, hTfull⟩ :=
    taggedUnroll_gate_exists c hcan.1.1 hred (c.length - 1) hlast
  refine ⟨Tfull, hTfull, ?_⟩
  intro x
  calc
    BFormula.eval (cutAtRoot Tsel.root Tfull)
        (rootCutEnv c Tsel.root x) =
        circuitOutput c (lift4 x) :=
      cutAtRoot_output_semantics
        c hcan.1.1 hpos Tsel.root hTfull x
    _ = MOD 3 0 4 (lift4 x) := hcan.1.2.1 (lift4 x)

/-- At `d1 = 2`, canonical zero slack forces `BX = 1`; the already
    certified three-leaf `Xcount` bounds leave exactly `Xcount = 2` or
    `Xcount = 3`. -/
theorem canonical40_d1_two_numerical_profile
    (c : Circuit)
    (hcan : Canonical40 c)
    (T : SelectedPrimaryParityTree c)
    (hlen : T.leaves.length = 3)
    (hd1 : d1 c = 2) :
    BX c = 1 ∧ (Xcount c = 2 ∨ Xcount c = 3) := by
  have heq :=
    L4R4ThreeLeafDegreeOneBound.canonical40_d1_eq_BX_add_one c hcan
  obtain ⟨hXlo, hXhi, _hA⟩ :=
    canonical40_three_leaf_Xcount_bounds c hcan T hlen
  constructor
  · omega
  · omega

/-- A selected three-leaf primary tree always has a one-leaf side and a
    two-leaf side.  This helper keeps the selected-tree package intact for
    later leaf-collision/R9 arguments. -/
theorem selected_three_leaf_one_two_split
    (c : Circuit)
    (T : SelectedPrimaryParityTree c)
    (hlen : T.leaves.length = 3) :
    ∃ bias : Bool, ∃ one two : List Nat,
      T.root < c.length ∧
      (c.getD T.root GATE_DEFAULT).fn = GateFn.xorLike bias ∧
      2 ≤ gateOutDeg c T.root ∧
      ((PrimaryParityBranch c (c.getD T.root GATE_DEFAULT).lhs one ∧
        one.length = 1 ∧
        PrimaryParityBranch c (c.getD T.root GATE_DEFAULT).rhs two ∧
        two.length = 2 ∧
        T.leaves = one ++ two) ∨
       (PrimaryParityBranch c (c.getD T.root GATE_DEFAULT).rhs one ∧
        one.length = 1 ∧
        PrimaryParityBranch c (c.getD T.root GATE_DEFAULT).lhs two ∧
        two.length = 2 ∧
        T.leaves = two ++ one)) := by
  cases T with
  | mk root leaves tree =>
      cases tree with
      | root hk bias hfn hbranch hL hR =>
          rename_i left right
          have hLpos := L4R4MinimalConeAND.primary_branch_length_pos hL
          have hRpos := L4R4MinimalConeAND.primary_branch_length_pos hR
          have hsum : left.length + right.length = 3 := by
            simpa only [List.length_append] using hlen
          have hshape :
              (left.length = 1 ∧ right.length = 2) ∨
              (left.length = 2 ∧ right.length = 1) := by omega
          rcases hshape with h12 | h21
          · exact ⟨bias, left, right, hk, hfn, hbranch,
              Or.inl ⟨hL, h12.1, hR, h12.2, rfl⟩⟩
          · exact ⟨bias, right, left, hk, hfn, hbranch,
              Or.inr ⟨hR, h21.2, hL, h21.1, rfl⟩⟩

/-- A one-leaf primary branch is literally one primary-input wire. -/
theorem one_leaf_branch_shape
    {c : Circuit} {w : Wire} {leaves : List Nat}
    (h : PrimaryParityBranch c w leaves)
    (hone : leaves.length = 1) :
    ∃ i : Nat, i < 4 ∧ w = .inp i ∧ leaves = [i] := by
  cases h with
  | leaf i hi =>
      exact ⟨i, hi, rfl, rfl⟩
  | node k hk bias hfn hprivate hL hR =>
      have hposL := L4R4MinimalConeAND.primary_branch_length_pos hL
      have hposR := L4R4MinimalConeAND.primary_branch_length_pos hR
      simp only [List.length_append] at hone
      omega

/-- Concrete normalized shape of a three-leaf selected tree: one bare input
    and one private XOR with two direct, distinct primary-input operands.
    The list orientation records whether the bare input is the root's left
    or right operand; no `Nodup` assumption is made. -/
theorem selected_three_leaf_exact_shape
    (c : Circuit)
    (hcan : Canonical40 c)
    (T : SelectedPrimaryParityTree c)
    (hlen : T.leaves.length = 3) :
    ∃ rootBias childBias : Bool,
    ∃ child r i j : Nat,
      T.root < c.length ∧ child < c.length ∧ child < T.root ∧
      r < 4 ∧ i < 4 ∧ j < 4 ∧ i ≠ j ∧
      (c.getD T.root GATE_DEFAULT).fn = GateFn.xorLike rootBias ∧
      2 ≤ gateOutDeg c T.root ∧
      (c.getD child GATE_DEFAULT).fn = GateFn.xorLike childBias ∧
      gateOutDeg c child = 1 ∧
      (c.getD child GATE_DEFAULT).lhs = .inp i ∧
      (c.getD child GATE_DEFAULT).rhs = .inp j ∧
      (((c.getD T.root GATE_DEFAULT).lhs = .inp r ∧
         (c.getD T.root GATE_DEFAULT).rhs = .gate child ∧
         T.leaves = [r, i, j]) ∨
        ((c.getD T.root GATE_DEFAULT).rhs = .inp r ∧
         (c.getD T.root GATE_DEFAULT).lhs = .gate child ∧
         T.leaves = [i, j, r])) := by
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨rootBias, one, two, hrootC, hrootFn, hrootBranch, hsplit⟩ :=
    selected_three_leaf_one_two_split c T hlen
  rcases hsplit with hLR | hRL
  · obtain ⟨r, hr, hOneWire, hOneList⟩ :=
      one_leaf_branch_shape hLR.1 hLR.2.1
    obtain ⟨child, childBias, i, j,
      hTwoWire, hchildC, hchildFn, hchildDeg,
      hchildL, hchildR, hTwoList⟩ :=
      two_leaf_branch_shape hLR.2.2.1 hLR.2.2.2.1
    have hi : i < 4 :=
      L4R4LeafPaths.PrimaryParityBranch.leaf_lt_of_mem
        hLR.2.2.1 (by simp [hTwoList])
    have hj : j < 4 :=
      L4R4LeafPaths.PrimaryParityBranch.leaf_lt_of_mem
        hLR.2.2.1 (by simp [hTwoList])
    have hij : i ≠ j := by
      obtain ⟨_, _, hne⟩ :=
        graphReduced4_sources_valid_distinct c hcan.1.1 hred hchildC
      intro heq
      subst j
      rw [hchildL, hchildR] at hne
      exact hne rfl
    have hchildRoot : child < T.root := by
      have href := WFFrom_getD_local 0 c hcan.1.1 T.root hrootC
      have h := href.2
      rw [hTwoWire] at h
      simpa [wireRefOk] using h
    refine ⟨rootBias, childBias, child, r, i, j,
      hrootC, hchildC, hchildRoot, hr, hi, hj, hij,
      hrootFn, hrootBranch, hchildFn, hchildDeg,
      hchildL, hchildR, ?_⟩
    left
    refine ⟨hOneWire, ?_, ?_⟩
    · exact hTwoWire
    · simp [hLR.2.2.2.2, hOneList, hTwoList]
  · obtain ⟨r, hr, hOneWire, hOneList⟩ :=
      one_leaf_branch_shape hRL.1 hRL.2.1
    obtain ⟨child, childBias, i, j,
      hTwoWire, hchildC, hchildFn, hchildDeg,
      hchildL, hchildR, hTwoList⟩ :=
      two_leaf_branch_shape hRL.2.2.1 hRL.2.2.2.1
    have hi : i < 4 :=
      L4R4LeafPaths.PrimaryParityBranch.leaf_lt_of_mem
        hRL.2.2.1 (by simp [hTwoList])
    have hj : j < 4 :=
      L4R4LeafPaths.PrimaryParityBranch.leaf_lt_of_mem
        hRL.2.2.1 (by simp [hTwoList])
    have hij : i ≠ j := by
      obtain ⟨_, _, hne⟩ :=
        graphReduced4_sources_valid_distinct c hcan.1.1 hred hchildC
      intro heq
      subst j
      rw [hchildL, hchildR] at hne
      exact hne rfl
    have hchildRoot : child < T.root := by
      have href := WFFrom_getD_local 0 c hcan.1.1 T.root hrootC
      have h := href.1
      rw [hTwoWire] at h
      simpa [wireRefOk] using h
    refine ⟨rootBias, childBias, child, r, i, j,
      hrootC, hchildC, hchildRoot, hr, hi, hj, hij,
      hrootFn, hrootBranch, hchildFn, hchildDeg,
      hchildL, hchildR, ?_⟩
    right
    refine ⟨hOneWire, ?_, ?_⟩
    · exact hTwoWire
    · simp [hRL.2.2.2.2, hOneList, hTwoList]

/-- Gate tags which survive `cutAtRoot`: when the selected root is reached,
    that gate and its complete operand subtree disappear from the gate-tag
    list because the whole subcircuit is represented by one opaque leaf. -/
def cutGateTags (root : Nat) : TaggedFormula → List Nat
  | .var _ => []
  | .gate q _ L R =>
      if q = root then []
      else q :: (cutGateTags root L ++ cutGateTags root R)

/-- Multiplicity of a real gate node which survives the root cut. -/
def cutGateOcc (root : Nat) (T : TaggedFormula) (q : Nat) : Nat :=
  ((cutGateTags root T).filter (fun k => k == q)).length

/-- Number of surviving tagged reader gates which directly read `w`. -/
def cutReaderTagCount
    (c : Circuit) (root : Nat) (T : TaggedFormula) (w : Wire) : Nat :=
  ((cutGateTags root T).filter
    (fun q => refsWireB (c.getD q GATE_DEFAULT) w)).length

private theorem cutGateTags_lt
    (c : Circuit) (root : Nat)
    {w : Wire} {T : TaggedFormula}
    (hT : TaggedUnroll c w T) :
    ∀ q : Nat, q ∈ cutGateTags root T → q < c.length := by
  induction hT with
  | input i hi =>
      intro q hq
      simp [cutGateTags] at hq
  | gate p hp hL hR ihL ihR =>
      intro q hq
      by_cases hpr : p = root
      · simp [cutGateTags, hpr] at hq
      · simp only [cutGateTags, hpr, ite_false,
          List.mem_cons, List.mem_append] at hq
        rcases hq with rfl | hq | hq
        · exact hp
        · exact ihL q hq
        · exact ihR q hq

theorem cutGateOcc_root_eq_zero
    (root : Nat) (T : TaggedFormula) :
    cutGateOcc root T root = 0 := by
  induction T with
  | var i =>
      simp [cutGateOcc, cutGateTags]
  | gate q fn L R ihL ihR =>
      by_cases hqr : q = root
      · simp [cutGateOcc, cutGateTags, hqr]
      · have ihL' :
            ((cutGateTags root L).filter (fun k => k == root)).length = 0 := by
          simpa [cutGateOcc] using ihL
        have ihR' :
            ((cutGateTags root R).filter (fun k => k == root)).length = 0 := by
          simpa [cutGateOcc] using ihR
        simp [cutGateOcc, cutGateTags, hqr,
          List.filter_append, ihL', ihR']

private theorem cutReaderTagCount_gate
    (c : Circuit) (root q : Nat) (fn : GateFn)
    (L R : TaggedFormula) (w : Wire) :
    cutReaderTagCount c root (.gate q fn L R) w =
      if q = root then 0 else
        bitNat (refsWireB (c.getD q GATE_DEFAULT) w) +
          cutReaderTagCount c root L w +
          cutReaderTagCount c root R w := by
  by_cases hqr : q = root
  · simp [cutReaderTagCount, cutGateTags, hqr]
  · simp only [cutReaderTagCount, cutGateTags, hqr, ite_false,
      List.filter_cons, List.filter_append]
    cases h : refsWireB (c.getD q GATE_DEFAULT) w <;>
      simp [bitNat, Nat.add_assoc, h] <;> omega

/-- Raw occurrence equation for the opaque root leaf. -/
private theorem cutAtRoot_root_occurrence_raw
    (c : Circuit) (hwf : WFFrom 0 c)
    (hred : L4ActualGraphCounts.GraphReduced 4 c)
    (root : Nat)
    {w : Wire} {T : TaggedFormula}
    (hT : TaggedUnroll c w T) :
    BFormula.leafCount (cutAtRoot root T) (.gate root) =
      wireIndicator w (.gate root) +
        cutReaderTagCount c root T (.gate root) := by
  induction hT with
  | input i hi =>
      simp [cutAtRoot, BFormula.leafCount, rootCutEnv,
        wireIndicator, cutReaderTagCount, cutGateTags]
  | gate q hq hL hR ihL ihR =>
      by_cases hqr : q = root
      · subst q
        simp [cutAtRoot, BFormula.leafCount, wireIndicator,
          cutReaderTagCount, cutGateTags]
      · obtain ⟨_hLs, _hRs, hne⟩ :=
          graphReduced4_sources_valid_distinct c hwf hred hq
        have hmult :=
          operandMultiplicity_eq_bitNat_refs
            (c.getD q GATE_DEFAULT) hne (.gate root)
        cases hfn : (c.getD q GATE_DEFAULT).fn with
        | xorLike a =>
            simp only [cutAtRoot, hqr, ite_false, hfn,
              BFormula.leafCount]
            rw [ihL, ihR, cutReaderTagCount_gate]
            simp only [hqr, ite_false]
            unfold operandMultiplicity at hmult
            unfold wireIndicator at hmult ⊢
            have hwire : Wire.gate q ≠ Wire.gate root := by
              intro h
              apply hqr
              cases h
              rfl
            simp [bitNat, hqr, hwire] at *
            omega
        | andLike a b cc =>
            simp only [cutAtRoot, hqr, ite_false, hfn,
              BFormula.leafCount]
            rw [ihL, ihR, cutReaderTagCount_gate]
            simp only [hqr, ite_false]
            unfold operandMultiplicity at hmult
            unfold wireIndicator at hmult ⊢
            have hwire : Wire.gate q ≠ Wire.gate root := by
              intro h
              apply hqr
              cases h
              rfl
            simp [bitNat, hqr, hwire] at *
            omega

/-- Raw occurrence equation for a primary input after the root cut. -/
private theorem cutAtRoot_input_occurrence_raw
    (c : Circuit) (hwf : WFFrom 0 c)
    (hred : L4ActualGraphCounts.GraphReduced 4 c)
    (root : Nat)
    {w : Wire} {T : TaggedFormula}
    (hT : TaggedUnroll c w T)
    (i : Fin 4) :
    BFormula.leafCount (cutAtRoot root T) (.inp i.1) =
      wireIndicator w (.inp i.1) +
        cutReaderTagCount c root T (.inp i.1) := by
  induction hT with
  | input j hj =>
      by_cases hji : j = i.1
      · subst j
        have hfin : (⟨i.1, hj⟩ : Fin 4) = i := Fin.ext rfl
        simp [cutAtRoot, BFormula.leafCount, wireIndicator,
          cutReaderTagCount, cutGateTags, hfin]
      · have hwire : (Wire.inp j) ≠ .inp i.1 := by
          intro h
          cases h
          exact hji rfl
        simp [cutAtRoot, BFormula.leafCount, wireIndicator,
          cutReaderTagCount, cutGateTags, hji, hwire]
  | gate q hq hL hR ihL ihR =>
      by_cases hqr : q = root
      · subst q
        simp [cutAtRoot, BFormula.leafCount, wireIndicator,
          cutReaderTagCount, cutGateTags]
      · obtain ⟨_hLs, _hRs, hne⟩ :=
          graphReduced4_sources_valid_distinct c hwf hred hq
        have hmult :=
          operandMultiplicity_eq_bitNat_refs
            (c.getD q GATE_DEFAULT) hne (.inp i.1)
        cases hfn : (c.getD q GATE_DEFAULT).fn with
        | xorLike a =>
            simp only [cutAtRoot, hqr, ite_false, hfn,
              BFormula.leafCount]
            rw [ihL, ihR, cutReaderTagCount_gate]
            simp only [hqr, ite_false]
            unfold operandMultiplicity at hmult
            unfold wireIndicator at hmult ⊢
            simp [bitNat, hqr] at *
            omega
        | andLike a b cc =>
            simp only [cutAtRoot, hqr, ite_false, hfn,
              BFormula.leafCount]
            rw [ihL, ihR, cutReaderTagCount_gate]
            simp only [hqr, ite_false]
            unfold operandMultiplicity at hmult
            unfold wireIndicator at hmult ⊢
            simp [bitNat, hqr] at *
            omega

/-- Raw reader equation for a surviving non-root gate node. -/
private theorem cutGateOcc_raw_of_ne_root
    (c : Circuit) (hwf : WFFrom 0 c)
    (hred : L4ActualGraphCounts.GraphReduced 4 c)
    (root k : Nat) (hkroot : k ≠ root)
    {w : Wire} {T : TaggedFormula}
    (hT : TaggedUnroll c w T) :
    cutGateOcc root T k =
      wireIndicator w (.gate k) +
        cutReaderTagCount c root T (.gate k) := by
  induction hT with
  | input i hi =>
      simp [cutGateOcc, cutGateTags, wireIndicator,
        cutReaderTagCount]
  | gate q hq hL hR ihL ihR =>
      by_cases hqr : q = root
      · subst q
        have hrootk : root ≠ k := fun h => hkroot h.symm
        simp [cutGateOcc, cutGateTags, wireIndicator,
          cutReaderTagCount, hrootk]
      · obtain ⟨_hLs, _hRs, hne⟩ :=
          graphReduced4_sources_valid_distinct c hwf hred hq
        have hmult :=
          operandMultiplicity_eq_bitNat_refs
            (c.getD q GATE_DEFAULT) hne (.gate k)
        rw [cutReaderTagCount_gate c root]
        simp only [hqr, ite_false]
        unfold cutGateOcc cutGateTags
        simp only [hqr, ite_false, List.filter_cons, List.filter_append,
          List.length_append]
        have ihL' := ihL
        have ihR' := ihR
        simp only [cutGateOcc, cutGateTags] at ihL' ihR'
        cases hqk : q == k with
        | false =>
            have hneQK : q ≠ k := by
              intro h
              subst q
              simp at hqk
            simp [hqk, hneQK]
            rw [ihL', ihR']
            unfold operandMultiplicity at hmult
            unfold wireIndicator at hmult ⊢
            simp [hqk, bitNat, hneQK] at *
            omega
        | true =>
            have heqQK : q = k := beq_iff_eq.mp hqk
            simp [hqk, heqQK]
            rw [ihL', ihR']
            unfold operandMultiplicity at hmult
            unfold wireIndicator at hmult ⊢
            simp [hqk, bitNat, heqQK] at *
            omega

private theorem cutReaderTagCount_eq_weighted_cutGateOcc
    (c : Circuit) (root : Nat)
    {w : Wire} {T : TaggedFormula}
    (hT : TaggedUnroll c w T)
    (target : Wire) :
    cutReaderTagCount c root T target =
      ((List.range c.length).map
        (fun q =>
          cutGateOcc root T q *
            bitNat (refsWireB (c.getD q GATE_DEFAULT) target))).sum := by
  have hweight :=
    tag_filter_length_eq_weighted_counts
      (cutGateTags root T) c.length
      (cutGateTags_lt c root hT)
      (fun q => refsWireB (c.getD q GATE_DEFAULT) target)
  unfold cutReaderTagCount
  calc
    ((cutGateTags root T).filter
      (fun q => refsWireB (c.getD q GATE_DEFAULT) target)).length =
        ((List.range c.length).map
          (fun q =>
            ((cutGateTags root T).filter (fun t => t == q)).length *
              bitNat (refsWireB (c.getD q GATE_DEFAULT) target))).sum := hweight
    _ =
        ((List.range c.length).map
          (fun q =>
            cutGateOcc root T q *
              bitNat (refsWireB (c.getD q GATE_DEFAULT) target))).sum := by rfl

private theorem cutReaderTagCount_eq_reader_sum
    (c : Circuit) (root : Nat)
    {w : Wire} {T : TaggedFormula}
    (hT : TaggedUnroll c w T)
    (target : Wire) :
    cutReaderTagCount c root T target =
      ((readersOfWire c target).map (cutGateOcc root T)).sum := by
  rw [cutReaderTagCount_eq_weighted_cutGateOcc c root hT target]
  have hsum :=
    weighted_bit_sum_eq_filter_sum
      (List.range c.length)
      (cutGateOcc root T)
      (fun q => refsWireB (c.getD q GATE_DEFAULT) target)
  simpa [readersOfWire] using hsum

theorem cutAtRoot_root_occurrence_readers
    (c : Circuit) (hwf : WFFrom 0 c)
    (hred : L4ActualGraphCounts.GraphReduced 4 c)
    (root : Nat)
    {w : Wire} {T : TaggedFormula}
    (hT : TaggedUnroll c w T) :
    BFormula.leafCount (cutAtRoot root T) (.gate root) =
      wireIndicator w (.gate root) +
        ((readersOfWire c (.gate root)).map
          (cutGateOcc root T)).sum := by
  rw [cutAtRoot_root_occurrence_raw c hwf hred root hT]
  rw [cutReaderTagCount_eq_reader_sum c root hT (.gate root)]

theorem cutAtRoot_input_occurrence_readers
    (c : Circuit) (hwf : WFFrom 0 c)
    (hred : L4ActualGraphCounts.GraphReduced 4 c)
    (root : Nat)
    {w : Wire} {T : TaggedFormula}
    (hT : TaggedUnroll c w T)
    (i : Fin 4) :
    BFormula.leafCount (cutAtRoot root T) (.inp i.1) =
      wireIndicator w (.inp i.1) +
        ((readersOfWire c (.inp i.1)).map
          (cutGateOcc root T)).sum := by
  rw [cutAtRoot_input_occurrence_raw c hwf hred root hT i]
  rw [cutReaderTagCount_eq_reader_sum c root hT (.inp i.1)]

theorem cutGateOcc_readers_of_ne_root
    (c : Circuit) (hwf : WFFrom 0 c)
    (hred : L4ActualGraphCounts.GraphReduced 4 c)
    (root k : Nat) (hkroot : k ≠ root)
    {w : Wire} {T : TaggedFormula}
    (hT : TaggedUnroll c w T) :
    cutGateOcc root T k =
      wireIndicator w (.gate k) +
        ((readersOfWire c (.gate k)).map
          (cutGateOcc root T)).sum := by
  rw [cutGateOcc_raw_of_ne_root c hwf hred root k hkroot hT]
  rw [cutReaderTagCount_eq_reader_sum c root hT (.gate k)]

private theorem bx_mem_of_xor_branch
    (c : Circuit) {q : Nat} {bias : Bool}
    (hq : q < c.length)
    (hfn : (c.getD q GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hdeg : 2 ≤ gateOutDeg c q) :
    q ∈ L4R1Counting.bxPositions c := by
  unfold L4R1Counting.bxPositions
  have hfn' :
      ((c[q]?).getD GATE_DEFAULT).fn = GateFn.xorLike bias := by
    simpa only [List.getD_eq_getElem?_getD] using hfn
  apply List.mem_filter.2
  constructor
  · simp [hq]
  · simp [L4Parity.isXorGateB, hfn', hdeg]

theorem canonical40_other_internal_gate_outDeg_one
    (c : Circuit) (hcan : Canonical40 c)
    (root : Nat)
    (hrootC : root < c.length)
    {rootBias : Bool}
    (hrootFn :
      (c.getD root GATE_DEFAULT).fn = GateFn.xorLike rootBias)
    (hrootBranch : 2 ≤ gateOutDeg c root)
    (hBX : BX c = 1)
    {q : Nat} (hqInternal : q + 1 < c.length)
    (hqRoot : q ≠ root) :
    gateOutDeg c q = 1 := by
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hzero := L4SixGateActualSlack.canonical40_actual_zero_slack c hcan
  have hqC : q < c.length := by omega
  have hpos : 0 < gateOutDeg c q := hred.gates_live q hqInternal
  have hle : gateOutDeg c q ≤ 2 :=
    L4SixGateActualSlack.gateOutDeg_le_two_of_QActual_zero
      4 c hzero.2.1 hqC
  cases hfn : (c.getD q GATE_DEFAULT).fn with
  | andLike a b cc =>
      exact L4SixGateActualSlack.canonical40_internal_and_outDeg_eq_one
        c hcan hqInternal hfn
  | xorLike bias =>
      by_cases htwo : gateOutDeg c q = 2
      · have hqMem : q ∈ L4R1Counting.bxPositions c :=
          bx_mem_of_xor_branch c hqC hfn (by omega)
        have hrootMem : root ∈ L4R1Counting.bxPositions c :=
          bx_mem_of_xor_branch c hrootC hrootFn hrootBranch
        have hlenBX : (L4R1Counting.bxPositions c).length = 1 := by
          rw [L4R1Counting.bxPositions_length]
          exact hBX
        have hqr : q = root :=
          R1Star.mem_unique_of_length_one
            (L4R1Counting.bxPositions c) hlenBX hqMem hrootMem
        exact False.elim (hqRoot hqr)
      · omega

private theorem reader_mem_refs
    (c : Circuit) {w : Wire} {q : Nat}
    (h : q ∈ readersOfWire c w) :
    q < c.length ∧ refsWireB (c.getD q GATE_DEFAULT) w = true := by
  simpa [readersOfWire] using h

private theorem refsWireB_true_iff_reads
    (gd : GateDef) (w : Wire) :
    refsWireB gd w = true ↔ gd.lhs = w ∨ gd.rhs = w := by
  simp [refsWireB]

private theorem root_reader_gate_eq_child
    (c : Circuit) (root child r q : Nat)
    (hshape :
      ((c.getD root GATE_DEFAULT).lhs = .inp r ∧
       (c.getD root GATE_DEFAULT).rhs = .gate child) ∨
      ((c.getD root GATE_DEFAULT).rhs = .inp r ∧
       (c.getD root GATE_DEFAULT).lhs = .gate child))
    (hread : root ∈ readersOfWire c (.gate q)) :
    q = child := by
  have href := (reader_mem_refs c hread).2
  have hread' :
      (c.getD root GATE_DEFAULT).lhs = .gate q ∨
      (c.getD root GATE_DEFAULT).rhs = .gate q :=
    (refsWireB_true_iff_reads _ _).mp href
  rcases hshape with hLR | hRL
  · rcases hread' with hL | hR
    · have hbad : Wire.inp r = Wire.gate q := hLR.1.symm.trans hL
      cases hbad
    · exact Wire.gate.inj (hR.symm.trans hLR.2)
  · rcases hread' with hL | hR
    · exact Wire.gate.inj (hL.symm.trans hRL.2)
    · have hbad : Wire.inp r = Wire.gate q := hRL.1.symm.trans hR
      cases hbad

private theorem child_not_reader_of_gate
    (c : Circuit) (child i j q : Nat)
    (hchildL : (c.getD child GATE_DEFAULT).lhs = .inp i)
    (hchildR : (c.getD child GATE_DEFAULT).rhs = .inp j) :
    child ∉ readersOfWire c (.gate q) := by
  intro hread
  have href := (reader_mem_refs c hread).2
  have hread' :
      (c.getD child GATE_DEFAULT).lhs = .gate q ∨
      (c.getD child GATE_DEFAULT).rhs = .gate q :=
    (refsWireB_true_iff_reads _ _).mp href
  rcases hread' with hL | hR
  · have hbad : Wire.inp i = Wire.gate q := hchildL.symm.trans hL
    cases hbad
  · have hbad : Wire.inp j = Wire.gate q := hchildR.symm.trans hR
    cases hbad

private theorem root_mem_readers_child
    (c : Circuit) (root child r : Nat)
    (hrootC : root < c.length)
    (hshape :
      ((c.getD root GATE_DEFAULT).lhs = .inp r ∧
       (c.getD root GATE_DEFAULT).rhs = .gate child) ∨
      ((c.getD root GATE_DEFAULT).rhs = .inp r ∧
       (c.getD root GATE_DEFAULT).lhs = .gate child)) :
    root ∈ readersOfWire c (.gate child) := by
  unfold readersOfWire
  apply List.mem_filter.2
  constructor
  · exact List.mem_range.2 hrootC
  · rcases hshape with hLR | hRL
    · exact (refsWireB_true_iff_reads _ _).mpr (Or.inr hLR.2)
    · exact (refsWireB_true_iff_reads _ _).mpr (Or.inl hRL.2)

private theorem output_cut_gate_occ_profile
    (c : Circuit) (hcan : Canonical40 c)
    (root child r i j : Nat)
    (hrootC : root < c.length)
    (hchildC : child < c.length)
    (hchildRoot : child < root)
    {rootBias childBias : Bool}
    (hrootFn :
      (c.getD root GATE_DEFAULT).fn = GateFn.xorLike rootBias)
    (hrootBranch : 2 ≤ gateOutDeg c root)
    (hchildFn :
      (c.getD child GATE_DEFAULT).fn = GateFn.xorLike childBias)
    (hchildDeg : gateOutDeg c child = 1)
    (hchildL : (c.getD child GATE_DEFAULT).lhs = .inp i)
    (hchildR : (c.getD child GATE_DEFAULT).rhs = .inp j)
    (hshape :
      ((c.getD root GATE_DEFAULT).lhs = .inp r ∧
       (c.getD root GATE_DEFAULT).rhs = .gate child) ∨
      ((c.getD root GATE_DEFAULT).rhs = .inp r ∧
       (c.getD root GATE_DEFAULT).lhs = .gate child))
    (hBX : BX c = 1)
    {Tfull : TaggedFormula}
    (hTfull : TaggedUnroll c (.gate (c.length - 1)) Tfull) :
    cutGateOcc root Tfull root = 0 ∧
    cutGateOcc root Tfull child = 0 ∧
    ∀ q : Nat, q < c.length → q ≠ root → q ≠ child →
      cutGateOcc root Tfull q = 1 := by
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hpos : 0 < c.length := by
    rw [hcan.1.2.2]
    omega
  have hrootZero : cutGateOcc root Tfull root = 0 :=
    cutGateOcc_root_eq_zero root Tfull
  have hchildNeRoot : child ≠ root := by omega
  have hrootMem : root ∈ readersOfWire c (.gate child) :=
    root_mem_readers_child c root child r hrootC hshape
  have hchildReadersLen :
      (readersOfWire c (.gate child)).length = 1 := by
    rw [readers_gate_length_eq_outDeg, hchildDeg]
  obtain ⟨onlyReader, hchildReaders⟩ :=
    exists_eq_singleton_of_length_one
      (readersOfWire c (.gate child)) hchildReadersLen
  have hOnlyRoot : onlyReader = root := by
    have hOnlyMem : onlyReader ∈ readersOfWire c (.gate child) := by
      rw [hchildReaders]
      simp
    exact R1Star.mem_unique_of_length_one
      (readersOfWire c (.gate child)) hchildReadersLen
      hOnlyMem hrootMem
  subst onlyReader
  have hchildLast : c.length - 1 ≠ child := by omega
  have hchildRec :=
    cutGateOcc_readers_of_ne_root
      c hcan.1.1 hred root child hchildNeRoot hTfull
  have hchildZero : cutGateOcc root Tfull child = 0 := by
    rw [hchildReaders] at hchildRec
    simpa [wireIndicator, hchildLast, hrootZero] using hchildRec

  have haux :
      ∀ fuel : Nat, ∀ q : Nat,
        q < c.length → c.length - q = fuel →
        q ≠ root → q ≠ child →
        cutGateOcc root Tfull q = 1 := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
        intro q hqC hfuel hqRoot hqChild
        by_cases hqLast : q + 1 = c.length
        · have hread0 : gateOutDeg c q = 0 := by
            have hqEq : q = c.length - 1 := by omega
            subst q
            exact L4ActualGraphCounts.gateOutDeg_last_eq_zero c hcan.1.1
          have hreadLen : (readersOfWire c (.gate q)).length = 0 := by
            rw [readers_gate_length_eq_outDeg, hread0]
          have hreadNil : readersOfWire c (.gate q) = [] := by
            cases hs : readersOfWire c (.gate q) with
            | nil => rfl
            | cons a as => simp [hs] at hreadLen
          have hrec :=
            cutGateOcc_readers_of_ne_root
              c hcan.1.1 hred root q hqRoot hTfull
          have houtEq : c.length - 1 = q := by omega
          rw [hreadNil] at hrec
          simpa [wireIndicator, houtEq] using hrec
        · have hqInternal : q + 1 < c.length := by omega
          have hdeg1 : gateOutDeg c q = 1 :=
            canonical40_other_internal_gate_outDeg_one
              c hcan root hrootC hrootFn hrootBranch hBX
              hqInternal hqRoot
          have hreadLen : (readersOfWire c (.gate q)).length = 1 := by
            rw [readers_gate_length_eq_outDeg, hdeg1]
          obtain ⟨s, hreadEq⟩ :=
            exists_eq_singleton_of_length_one
              (readersOfWire c (.gate q)) hreadLen
          have hsMem : s ∈ readersOfWire c (.gate q) := by
            rw [hreadEq]
            simp
          have hsC : s < c.length := reader_mem_lt_length c hsMem
          have hqs : q < s := gate_reader_gt c hcan.1.1 hsMem
          have hsRoot : s ≠ root := by
            intro h
            subst s
            have hqc : q = child :=
              root_reader_gate_eq_child c root child r q hshape hsMem
            exact hqChild hqc
          have hsChild : s ≠ child := by
            intro h
            subst s
            exact child_not_reader_of_gate c child i j q hchildL hchildR hsMem
          have hfuelS : c.length - s < fuel := by omega
          have hsOcc : cutGateOcc root Tfull s = 1 :=
            ih (c.length - s) hfuelS s hsC rfl hsRoot hsChild
          have hrec :=
            cutGateOcc_readers_of_ne_root
              c hcan.1.1 hred root q hqRoot hTfull
          have houtNe : c.length - 1 ≠ q := by omega
          rw [hreadEq] at hrec
          simpa [wireIndicator, houtNe, hsOcc] using hrec
  refine ⟨hrootZero, hchildZero, ?_⟩
  intro q hqC hqRoot hqChild
  exact haux (c.length - q) q hqC rfl hqRoot hqChild

private theorem sum_map_eq_length_of_all_one
    {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x, x ∈ xs → f x = 1) :
    (xs.map f).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      have ha := h a (by simp)
      have htail : ∀ x, x ∈ xs → f x = 1 := by
        intro x hx
        exact h x (by simp [hx])
      simp [ha, ih htail]
      omega

/-- The root-cut occurrence facts needed by the `d1 = 2` proof.  The root
    contributes exactly two opaque leaves.  Every primary input which is
    not one of the three tree-leaf values is untouched by the cut, hence
    keeps its full physical out-degree as its cut-formula leaf count. -/
theorem cutAtRoot_occurrence_counts
    (c : Circuit) (hcan : Canonical40 c)
    (Tsel : SelectedPrimaryParityTree c)
    (hlen : Tsel.leaves.length = 3)
    (hd1 : d1 c = 2)
    {Tfull : TaggedFormula}
    (hTfull : TaggedUnroll c (.gate (c.length - 1)) Tfull) :
    BFormula.leafCount (cutAtRoot Tsel.root Tfull) (.gate Tsel.root) =
        gateOutDeg c Tsel.root ∧
    gateOutDeg c Tsel.root = 2 ∧
    ∃ child r i j : Nat,
      child < Tsel.root ∧ r < 4 ∧ i < 4 ∧ j < 4 ∧ i ≠ j ∧
      (∀ t : Fin 4,
        t.1 ≠ r → t.1 ≠ i → t.1 ≠ j →
        BFormula.leafCount (cutAtRoot Tsel.root Tfull) (.inp t.1) =
          inpOutDeg c t.1) := by
  obtain ⟨hBX, _hX⟩ :=
    canonical40_d1_two_numerical_profile c hcan Tsel hlen hd1
  obtain ⟨rootBias, childBias, child, r, i, j,
      hrootC, hchildC, hchildRoot, hr, hi, hj, hij,
      hrootFn, hrootBranch, hchildFn, hchildDeg,
      hchildL, hchildR, hshape⟩ :=
    selected_three_leaf_exact_shape c hcan Tsel hlen
  have hshapeWire :
      ((c.getD Tsel.root GATE_DEFAULT).lhs = .inp r ∧
       (c.getD Tsel.root GATE_DEFAULT).rhs = .gate child) ∨
      ((c.getD Tsel.root GATE_DEFAULT).rhs = .inp r ∧
       (c.getD Tsel.root GATE_DEFAULT).lhs = .gate child) := by
    rcases hshape with hLR | hRL
    · exact Or.inl ⟨hLR.1, hLR.2.1⟩
    · exact Or.inr ⟨hRL.1, hRL.2.1⟩
  have hprofile :=
    output_cut_gate_occ_profile
      c hcan Tsel.root child r i j hrootC hchildC hchildRoot
      hrootFn hrootBranch hchildFn hchildDeg hchildL hchildR hshapeWire
      hBX hTfull
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hzero := L4SixGateActualSlack.canonical40_actual_zero_slack c hcan
  have hrootLe : gateOutDeg c Tsel.root ≤ 2 :=
    L4SixGateActualSlack.gateOutDeg_le_two_of_QActual_zero
      4 c hzero.2.1 hrootC
  have hrootDeg : gateOutDeg c Tsel.root = 2 := by omega
  have hrootReaders :
      (readersOfWire c (.gate Tsel.root)).length = 2 := by
    rw [readers_gate_length_eq_outDeg, hrootDeg]
  have hrootReaderOcc :
      ∀ q, q ∈ readersOfWire c (.gate Tsel.root) →
        cutGateOcc Tsel.root Tfull q = 1 := by
    intro q hq
    have hqC : q < c.length := reader_mem_lt_length c hq
    have hrootq : Tsel.root < q := gate_reader_gt c hcan.1.1 hq
    have hqRoot : q ≠ Tsel.root := by omega
    have hqChild : q ≠ child := by omega
    exact hprofile.2.2 q hqC hqRoot hqChild
  have hrootSum :=
    sum_map_eq_length_of_all_one
      (readersOfWire c (.gate Tsel.root))
      (cutGateOcc Tsel.root Tfull) hrootReaderOcc
  have hrootRec :=
    cutAtRoot_root_occurrence_readers
      c hcan.1.1 hred Tsel.root hTfull
  have hrootLast : c.length - 1 ≠ Tsel.root := by
    intro heq
    have hdeg0 := L4ActualGraphCounts.gateOutDeg_last_eq_zero c hcan.1.1
    rw [heq, hrootDeg] at hdeg0
    omega
  have hrootCount :
      BFormula.leafCount (cutAtRoot Tsel.root Tfull) (.gate Tsel.root) = 2 := by
    rw [hrootSum, hrootReaders] at hrootRec
    simpa [wireIndicator, hrootLast] using hrootRec
  refine ⟨by simpa [hrootDeg] using hrootCount, hrootDeg,
    child, r, i, j, hchildRoot, hr, hi, hj, hij, ?_⟩
  intro t htr hti htj
  have hrec :=
    cutAtRoot_input_occurrence_readers
      c hcan.1.1 hred Tsel.root hTfull t
  have hrootNotReader :
      Tsel.root ∉ readersOfWire c (.inp t.1) := by
    intro hmem
    have href := (reader_mem_refs c hmem).2
    have hread := (refsWireB_true_iff_reads _ _).mp href
    rcases hshapeWire with hLR | hRL
    · rcases hread with hL | hR
      · have hbad : Wire.inp r = Wire.inp t.1 := hLR.1.symm.trans hL
        exact htr (Wire.inp.inj hbad.symm)
      · have hbad : Wire.gate child = Wire.inp t.1 := hLR.2.symm.trans hR
        cases hbad
    · rcases hread with hL | hR
      · have hbad : Wire.gate child = Wire.inp t.1 := hRL.2.symm.trans hL
        cases hbad
      · have hbad : Wire.inp r = Wire.inp t.1 := hRL.1.symm.trans hR
        exact htr (Wire.inp.inj hbad.symm)
  have hchildNotReader :
      child ∉ readersOfWire c (.inp t.1) := by
    intro hmem
    have href := (reader_mem_refs c hmem).2
    have hread := (refsWireB_true_iff_reads _ _).mp href
    rcases hread with hL | hR
    · have hbad : Wire.inp i = Wire.inp t.1 := hchildL.symm.trans hL
      exact hti (Wire.inp.inj hbad.symm)
    · have hbad : Wire.inp j = Wire.inp t.1 := hchildR.symm.trans hR
      exact htj (Wire.inp.inj hbad.symm)
  have hall :
      ∀ q, q ∈ readersOfWire c (.inp t.1) →
        cutGateOcc Tsel.root Tfull q = 1 := by
    intro q hq
    have hqC := reader_mem_lt_length c hq
    have hqRoot : q ≠ Tsel.root := by
      intro heq
      subst q
      exact hrootNotReader hq
    have hqChild : q ≠ child := by
      intro heq
      subst q
      exact hchildNotReader hq
    exact hprofile.2.2 q hqC hqRoot hqChild
  have hsum :=
    sum_map_eq_length_of_all_one
      (readersOfWire c (.inp t.1))
      (cutGateOcc Tsel.root Tfull) hall
  have hlenReaders := readers_input_length_eq_outDeg c t.1
  calc
    BFormula.leafCount (cutAtRoot Tsel.root Tfull) (.inp t.1) =
        ((readersOfWire c (.inp t.1)).map
          (cutGateOcc Tsel.root Tfull)).sum := by
      simpa [wireIndicator] using hrec
    _ = (readersOfWire c (.inp t.1)).length := hsum
    _ = inpOutDeg c t.1 := hlenReaders

private theorem private_path_mem_primary_branch
    {c : Circuit} {i : Nat} {w : Wire} {leaves : List Nat}
    (hB : PrimaryParityBranch c w leaves)
    (hP : PrivateXorPath c i w) :
    i ∈ leaves := by
  induction hB with
  | leaf j hj =>
      cases hP with
      | input => simp
  | node k hk bias hfn hprivate hL hR ihL ihR =>
      cases hP with
      | gate_l p b hfn' hprivate' hpath =>
          exact List.mem_append.mpr (Or.inl (ihL hpath))
      | gate_r p b hfn' hprivate' hpath =>
          exact List.mem_append.mpr (Or.inr (ihR hpath))

private theorem private_into_root_mem_primary_tree
    {c : Circuit} {i root : Nat} {leaves : List Nat}
    (hT : PrimaryParityTree c root leaves)
    (P : PrivateXorInto c i root) :
    i ∈ leaves := by
  cases hT with
  | root hk bias hfn hbranch hL hR =>
      rcases P.carrier_operand with hcar | hcar
      · have hp :
            PrivateXorPath c i (c.getD root GATE_DEFAULT).lhs := by
          rw [hcar]
          exact P.carrier_path
        exact List.mem_append.mpr
          (Or.inl (private_path_mem_primary_branch hL hp))
      · have hp :
            PrivateXorPath c i (c.getD root GATE_DEFAULT).rhs := by
          rw [hcar]
          exact P.carrier_path
        exact List.mem_append.mpr
          (Or.inr (private_path_mem_primary_branch hR hp))

private theorem good_branch_is_tree_leaf_of_BX_eq_one
    (c : Circuit)
    (T : SelectedPrimaryParityTree c)
    {i : Nat}
    (hBX : BX c = 1)
    (hgood : L4R1Extraction.HasGoodBranch c i) :
    i ∈ T.leaves := by
  obtain ⟨p, bias, P, hp, hfn, hdeg⟩ := hgood
  have hpMem : p ∈ L4R1Counting.bxPositions c :=
    L4R1Counting.good_branch_mem_bxPositions
      c bias P hp hfn hdeg
  have hrootC : T.root < c.length :=
    L4R4ThreeLeafRoot.PrimaryParityTree.root_lt T.tree
  obtain ⟨rootBias, hfnRoot, hbranchRoot⟩ :=
    L4R4ThreeLeafRoot.PrimaryParityTree.root_shape T.tree
  have hrootMem : T.root ∈ L4R1Counting.bxPositions c :=
    bx_mem_of_xor_branch c hrootC hfnRoot hbranchRoot
  have hlenBX : (L4R1Counting.bxPositions c).length = 1 := by
    rw [L4R1Counting.bxPositions_length]
    exact hBX
  have hpr : p = T.root :=
    R1Star.mem_unique_of_length_one
      (L4R1Counting.bxPositions c) hlenBX hpMem hrootMem
  subst p
  exact private_into_root_mem_primary_tree T.tree P

private theorem canonical40_input_degree_one_or_two
    (c : Circuit) (hcan : Canonical40 c)
    {i : Nat} (hi : i < 4) :
    inpOutDeg c i = 1 ∨ inpOutDeg c i = 2 := by
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hpos : 0 < inpOutDeg c i := hred.inputs_live i hi
  have hle : inpOutDeg c i ≤ 2 :=
    L4SixGateActualSlack.canonical40_inputOutDeg_le_two c hcan hi
  omega

private theorem mem_eq_one_of_two_of_length_two
    {α : Type} (xs : List α) {a b x : α}
    (hlen : xs.length = 2)
    (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≠ b)
    (hx : x ∈ xs) :
    x = a ∨ x = b := by
  cases xs with
  | nil => simp at hlen
  | cons u us =>
      cases us with
      | nil => simp at hlen
      | cons v vs =>
          cases vs with
          | nil =>
              have ha' : a = u ∨ a = v := by simpa using ha
              have hb' : b = u ∨ b = v := by simpa using hb
              have hx' : x = u ∨ x = v := by simpa using hx
              rcases ha' with hau | hav
              · rcases hb' with hbu | hbv
                · exact False.elim (hab (hau.trans hbu.symm))
                · rcases hx' with hxu | hxv
                  · exact Or.inl (hxu.trans hau.symm)
                  · exact Or.inr (hxv.trans hbv.symm)
              · rcases hb' with hbu | hbv
                · rcases hx' with hxu | hxv
                  · exact Or.inr (hxu.trans hbu.symm)
                  · exact Or.inl (hxv.trans hav.symm)
                · exact False.elim (hab (hav.trans hbv.symm))
          | cons z zs => simp at hlen

private theorem input_reader_mem
    (c : Circuit) {q i : Nat}
    (hqC : q < c.length)
    (hread :
      (c.getD q GATE_DEFAULT).lhs = .inp i ∨
      (c.getD q GATE_DEFAULT).rhs = .inp i) :
    q ∈ readersOfWire c (.inp i) := by
  unfold readersOfWire
  apply List.mem_filter.2
  constructor
  · exact List.mem_range.2 hqC
  · rcases hread with hL | hR
    · exact (refsWireB_true_iff_reads _ _).mpr (Or.inl hL)
    · exact (refsWireB_true_iff_reads _ _).mpr (Or.inr hR)

private theorem cut_input_count_zero_of_degree_one_cut_reader
    (c : Circuit) (hcan : Canonical40 c)
    (root child i : Nat)
    (hrootC : root < c.length) (hchildC : child < c.length)
    (hi : i < 4)
    (hdeg : inpOutDeg c i = 1)
    (hread :
      (root ∈ readersOfWire c (.inp i) ∨
       child ∈ readersOfWire c (.inp i)))
    {Tfull : TaggedFormula}
    (hTfull : TaggedUnroll c (.gate (c.length - 1)) Tfull)
    (hrootZero : cutGateOcc root Tfull root = 0)
    (hchildZero : cutGateOcc root Tfull child = 0) :
    BFormula.leafCount (cutAtRoot root Tfull) (.inp i) = 0 := by
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hlen : (readersOfWire c (.inp i)).length = 1 := by
    rw [readers_input_length_eq_outDeg, hdeg]
  obtain ⟨q, hreaders⟩ :=
    exists_eq_singleton_of_length_one (readersOfWire c (.inp i)) hlen
  have hqZero : cutGateOcc root Tfull q = 0 := by
    rcases hread with hr | hc
    · have hq : q = root :=
        R1Star.mem_unique_of_length_one
          (readersOfWire c (.inp i)) hlen
          (by rw [hreaders]; simp) hr
      simpa [hq] using hrootZero
    · have hq : q = child :=
        R1Star.mem_unique_of_length_one
          (readersOfWire c (.inp i)) hlen
          (by rw [hreaders]; simp) hc
      simpa [hq] using hchildZero
  have hrec :=
    cutAtRoot_input_occurrence_readers
      c hcan.1.1 hred root hTfull ⟨i, hi⟩
  rw [hreaders] at hrec
  simpa [wireIndicator, hqZero] using hrec

private theorem sum_map_eq_zero_of_all_zero
    {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x, x ∈ xs → f x = 0) :
    (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      have ha := h a (by simp)
      have ht : ∀ x, x ∈ xs → f x = 0 := by
        intro x hx
        exact h x (by simp [hx])
      simp [ha, ih ht]

private theorem sum_map_eq_one_of_length_two_one_zero
    {α : Type} (xs : List α) (f : α → Nat) (q0 : α)
    (hnd : xs.Nodup)
    (hlen : xs.length = 2)
    (hq0 : q0 ∈ xs)
    (hz : f q0 = 0)
    (hone : ∀ q, q ∈ xs → q ≠ q0 → f q = 1) :
    (xs.map f).sum = 1 := by
  cases xs with
  | nil => simp at hlen
  | cons a as =>
      cases as with
      | nil => simp at hlen
      | cons b bs =>
          cases bs with
          | nil =>
              have hab : a ≠ b := by
                intro hab
                subst b
                exact (List.nodup_cons.mp hnd).1 (by simp)
              have hq : q0 = a ∨ q0 = b := by simpa using hq0
              rcases hq with rfl | rfl
              · have hb : f b = 1 := hone b (by simp) (fun h => hab h.symm)
                simp [hz, hb]
              · have ha : f a = 1 := hone a (by simp) hab
                simp [hz, ha]
          | cons d ds => simp at hlen

private theorem readers_nodup
    (c : Circuit) (w : Wire) :
    (readersOfWire c w).Nodup := by
  unfold readersOfWire
  exact List.nodup_range.filter _

private theorem cut_input_count_one_of_degree_two_one_cut_reader
    (c : Circuit) (hcan : Canonical40 c)
    (root child i q0 : Nat)
    (hi : i < 4)
    (hdeg : inpOutDeg c i = 2)
    {Tfull : TaggedFormula}
    (hq0mem : q0 ∈ readersOfWire c (.inp i))
    (hq0zero : cutGateOcc root Tfull q0 = 0)
    (hprofile :
      ∀ q : Nat, q < c.length → q ≠ root → q ≠ child →
        cutGateOcc root Tfull q = 1)
    (hotherZeroNotMem :
      (q0 = root → child ∉ readersOfWire c (.inp i)) ∧
      (q0 = child → root ∉ readersOfWire c (.inp i)))
    (hTfull : TaggedUnroll c (.gate (c.length - 1)) Tfull) :
    BFormula.leafCount (cutAtRoot root Tfull) (.inp i) = 1 := by
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hlen : (readersOfWire c (.inp i)).length = 2 := by
    rw [readers_input_length_eq_outDeg, hdeg]
  have hone :
      ∀ q, q ∈ readersOfWire c (.inp i) → q ≠ q0 →
        cutGateOcc root Tfull q = 1 := by
    intro q hq hqne
    have hqC := reader_mem_lt_length c hq
    have hqRoot : q ≠ root := by
      intro heq
      subst q
      by_cases hq0r : q0 = root
      · exact hqne hq0r.symm
      · have hnr := hotherZeroNotMem.2
        have hq0c : q0 = child := by
          -- `q0` is intended to be exactly one of the two cut gates.
          apply Classical.byContradiction
          intro hne
          have hq0C := reader_mem_lt_length c hq0mem
          have hq0one := hprofile q0 hq0C hq0r hne
          omega
        exact hnr hq0c hq
    have hqChild : q ≠ child := by
      intro heq
      subst q
      by_cases hq0c : q0 = child
      · exact hqne hq0c.symm
      · have hnr := hotherZeroNotMem.1
        have hq0r : q0 = root := by
          apply Classical.byContradiction
          intro hne
          have hq0C := reader_mem_lt_length c hq0mem
          have hq0one := hprofile q0 hq0C hne hq0c
          omega
        exact hnr hq0r hq
    exact hprofile q hqC hqRoot hqChild
  have hsum :=
    sum_map_eq_one_of_length_two_one_zero
      (readersOfWire c (.inp i))
      (cutGateOcc root Tfull) q0
      (readers_nodup c (.inp i)) hlen hq0mem hq0zero hone
  have hrec :=
    cutAtRoot_input_occurrence_readers
      c hcan.1.1 hred root hTfull ⟨i, hi⟩
  simpa [wireIndicator, hsum] using hrec

private theorem selected_root_computed_formula
    (c : Circuit) (hcan : Canonical40 c)
    (root child r i j : Nat)
    (hrootC : root < c.length) (hchildC : child < c.length)
    {rootBias childBias : Bool}
    (hrootFn :
      (c.getD root GATE_DEFAULT).fn = GateFn.xorLike rootBias)
    (hchildFn :
      (c.getD child GATE_DEFAULT).fn = GateFn.xorLike childBias)
    (hchildL : (c.getD child GATE_DEFAULT).lhs = .inp i)
    (hchildR : (c.getD child GATE_DEFAULT).rhs = .inp j)
    (hshape :
      ((c.getD root GATE_DEFAULT).lhs = .inp r ∧
       (c.getD root GATE_DEFAULT).rhs = .gate child) ∨
      ((c.getD root GATE_DEFAULT).rhs = .inp r ∧
       (c.getD root GATE_DEFAULT).lhs = .gate child)) :
    ∀ x : Nat → Bool,
      computedWireFrom x [] c (.gate root) =
        xor
          (xor (x r) (xor (xor (x i) (x j)) childBias))
          rootBias := by
  intro x
  rw [computedWireFrom_gate_eval c hcan.1.1 x hrootC, hrootFn]
  rcases hshape with hLR | hRL
  · rw [hLR.1, hLR.2]
    rw [computedWireFrom_gate_eval c hcan.1.1 x hchildC, hchildFn,
      hchildL, hchildR]
    simp [computedWireFrom, evalGate, getWire]
  · rw [hRL.2, hRL.1]
    rw [computedWireFrom_gate_eval c hcan.1.1 x hchildC, hchildFn,
      hchildL, hchildR]
    simp [computedWireFrom, evalGate, getWire]
    bool_ring

private theorem repeated_tree_input_cut_count_zero
    (c : Circuit) (hcan : Canonical40 c)
    (root child r i j : Nat)
    (hrootC : root < c.length) (hchildC : child < c.length)
    (hchildRoot : child < root)
    (hr : r < 4) (hi : i < 4) (hj : j < 4)
    (hchildL : (c.getD child GATE_DEFAULT).lhs = .inp i)
    (hchildR : (c.getD child GATE_DEFAULT).rhs = .inp j)
    (hshape :
      ((c.getD root GATE_DEFAULT).lhs = .inp r ∧
       (c.getD root GATE_DEFAULT).rhs = .gate child) ∨
      ((c.getD root GATE_DEFAULT).rhs = .inp r ∧
       (c.getD root GATE_DEFAULT).lhs = .gate child))
    (hrep : r = i ∨ r = j)
    {Tfull : TaggedFormula}
    (hTfull : TaggedUnroll c (.gate (c.length - 1)) Tfull)
    (hrootZero : cutGateOcc root Tfull root = 0)
    (hchildZero : cutGateOcc root Tfull child = 0) :
    BFormula.leafCount (cutAtRoot root Tfull) (.inp r) = 0 := by
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hrootRead : root ∈ readersOfWire c (.inp r) := by
    rcases hshape with hLR | hRL
    · exact input_reader_mem c hrootC (Or.inl hLR.1)
    · exact input_reader_mem c hrootC (Or.inr hRL.1)
  have hchildRead : child ∈ readersOfWire c (.inp r) := by
    rcases hrep with hri | hrj
    · subst r
      exact input_reader_mem c hchildC (Or.inl hchildL)
    · subst r
      exact input_reader_mem c hchildC (Or.inr hchildR)
  have hrootChildNe : root ≠ child := by omega
  have hge2 : 2 ≤ (readersOfWire c (.inp r)).length :=
    L4R1Counting.list_length_ge_two_of_mem_ne
      hrootRead hchildRead hrootChildNe
  have hle2 : inpOutDeg c r ≤ 2 :=
    L4SixGateActualSlack.canonical40_inputOutDeg_le_two c hcan hr
  have hge2' : 2 ≤ inpOutDeg c r := by
    simpa [readers_input_length_eq_outDeg] using hge2
  have hlen : (readersOfWire c (.inp r)).length = 2 := by
    rw [readers_input_length_eq_outDeg]
    omega
  have hallZero :
      ∀ q, q ∈ readersOfWire c (.inp r) →
        cutGateOcc root Tfull q = 0 := by
    intro q hq
    have hqCases : q = root ∨ q = child :=
      mem_eq_one_of_two_of_length_two
        (readersOfWire c (.inp r)) hlen
        hrootRead hchildRead hrootChildNe hq
    rcases hqCases with rfl | rfl
    · exact hrootZero
    · exact hchildZero
  have hsum :=
    sum_map_eq_zero_of_all_zero
      (readersOfWire c (.inp r))
      (cutGateOcc root Tfull) hallZero
  have hrec :=
    cutAtRoot_input_occurrence_readers
      c hcan.1.1 hred root hTfull ⟨r, hr⟩
  simpa [wireIndicator, hsum] using hrec

private theorem repeated_leaf_case_false
    (c : Circuit) (hcan : Canonical40 c)
    (root child r i j : Nat)
    (hrootC : root < c.length) (hchildC : child < c.length)
    (hchildRoot : child < root)
    (hr : r < 4) (hi : i < 4) (hj : j < 4)
    (hij : i ≠ j)
    {rootBias childBias : Bool}
    (hrootFn :
      (c.getD root GATE_DEFAULT).fn = GateFn.xorLike rootBias)
    (hchildFn :
      (c.getD child GATE_DEFAULT).fn = GateFn.xorLike childBias)
    (hchildL : (c.getD child GATE_DEFAULT).lhs = .inp i)
    (hchildR : (c.getD child GATE_DEFAULT).rhs = .inp j)
    (hshape :
      ((c.getD root GATE_DEFAULT).lhs = .inp r ∧
       (c.getD root GATE_DEFAULT).rhs = .gate child) ∨
      ((c.getD root GATE_DEFAULT).rhs = .inp r ∧
       (c.getD root GATE_DEFAULT).lhs = .gate child))
    (hrep : r = i ∨ r = j)
    {Tfull : TaggedFormula}
    (hTfull : TaggedUnroll c (.gate (c.length - 1)) Tfull)
    (hsem : ∀ x : Fin 4 → Bool,
      BFormula.eval (cutAtRoot root Tfull) (rootCutEnv c root x) =
        MOD 3 0 4 (lift4 x))
    (hrootZero : cutGateOcc root Tfull root = 0)
    (hchildZero : cutGateOcc root Tfull child = 0) : False := by
  have hcut0 :=
    repeated_tree_input_cut_count_zero
      c hcan root child r i j hrootC hchildC hchildRoot hr hi hj
      hchildL hchildR hshape hrep hTfull hrootZero hchildZero
  let rf : Fin 4 := ⟨r, hr⟩
  let x0 : Fin 4 → Bool := fun _ => false
  let x1 : Fin 4 → Bool :=
    MOD40FormulaObstructionDraft.setVar x0 rf true
  have hrootFormula :=
    selected_root_computed_formula
      c hcan root child r i j hrootC hchildC
      hrootFn hchildFn hchildL hchildR hshape
  have hrootEq :
      computedWireFrom (lift4 x1) [] c (.gate root) =
        computedWireFrom (lift4 x0) [] c (.gate root) := by
    rw [hrootFormula (lift4 x1), hrootFormula (lift4 x0)]
    rcases hrep with hri | hrj
    · subst i
      have hjr : j ≠ r := by
        intro h
        apply hij
        exact h.symm
      simp [x0, x1, rf, MOD40FormulaObstructionDraft.setVar,
        lift4, hr, hj, hjr]
    · subst j
      have hir : i ≠ r := by
        intro h
        apply hij
        exact h
      simp [x0, x1, rf, MOD40FormulaObstructionDraft.setVar,
        lift4, hr, hi, hir]
  have henv :
      rootCutEnv c root x1 =
        MOD40FormulaObstructionDraft.setVar
          (rootCutEnv c root x0) (.inp r) true := by
    funext w
    cases w with
    | inp n =>
        by_cases hnr : n = r
        · subst n
          simp [rootCutEnv, x0, x1, rf,
            MOD40FormulaObstructionDraft.setVar, lift4, hr]
        · simp [rootCutEnv, x0, x1, rf,
            MOD40FormulaObstructionDraft.setVar, lift4, hnr]
    | const b =>
        simp [rootCutEnv, MOD40FormulaObstructionDraft.setVar]
    | gate q =>
        by_cases hqr : q = root
        · subst q
          simp [rootCutEnv, MOD40FormulaObstructionDraft.setVar, hrootEq]
        · simp [rootCutEnv, MOD40FormulaObstructionDraft.setVar, hqr]
  have hevalCut :=
    MOD40FormulaObstructionDraft.BFormula.eval_setVar_eq_of_leafCount_zero
      (cutAtRoot root Tfull) (.inp r) hcut0
      (rootCutEnv c root x0) true
  have hevalEq :
      BFormula.eval (cutAtRoot root Tfull) (rootCutEnv c root x1) =
        BFormula.eval (cutAtRoot root Tfull) (rootCutEnv c root x0) := by
    rw [henv]
    exact hevalCut
  have hmodEq :
      MOD 3 0 4 (lift4 x1) = MOD 3 0 4 (lift4 x0) := by
    rw [← hsem x1, ← hsem x0]
    exact hevalEq
  have hderiv :=
    MOD40FormulaObstructionDraft.M40_deriv_eq_Dmodel rf x0
  have hDtrue : MOD40FormulaObstructionDraft.Dmodel rf x0 = true := by
    simp [MOD40FormulaObstructionDraft.Dmodel,
      MOD40FormulaObstructionDraft.Dbool, L3StructuralLower.m3, L3StructuralLower.bitN, x0]
  have hneq :
      MOD 3 0 4 (lift4 x0) ≠ MOD 3 0 4 (lift4 x1) := by
    intro heq
    have hset0 :
        MOD40FormulaObstructionDraft.setVar x0 rf false = x0 := by
      funext q
      simp [MOD40FormulaObstructionDraft.setVar, x0]
    have hM0 :
        MOD40FormulaObstructionDraft.M40
            (MOD40FormulaObstructionDraft.setVar x0 rf false) =
          MOD 3 0 4 (lift4 x0) := by
      rw [hset0]
      rfl
    have hM1 :
        MOD40FormulaObstructionDraft.M40
            (MOD40FormulaObstructionDraft.setVar x0 rf true) =
          MOD 3 0 4 (lift4 x1) := by rfl
    have hdFalse :
        MOD40FormulaObstructionDraft.bderiv
          MOD40FormulaObstructionDraft.M40 rf x0 = false := by
      unfold MOD40FormulaObstructionDraft.bderiv
      rw [hM0, hM1, heq]
      simp
    rw [hderiv, hDtrue] at hdFalse
    cases hdFalse
  exact hneq hmodEq.symm

theorem cutAtRoot_positive_leaf_shape
    (root : Nat) (T : TaggedFormula) (w : Wire)
    (hpos : 0 < BFormula.leafCount (cutAtRoot root T) w) :
    w = .gate root ∨ ∃ i : Fin 4, w = .inp i.1 := by
  induction T with
  | var i =>
      right
      refine ⟨i, ?_⟩
      by_cases h : w = .inp i.1
      · exact h
      · exfalso
        have h' : .inp i.1 ≠ w := by
          intro hw
          exact h hw.symm
        simpa [cutAtRoot, BFormula.leafCount, h'] using hpos
  | gate q fn L R ihL ihR =>
      by_cases hqr : q = root
      · subst q
        left
        by_cases h : w = .gate root
        · exact h
        · exfalso
          have h' : .gate root ≠ w := by
            intro hw
            exact h hw.symm
          simpa [cutAtRoot, BFormula.leafCount, h'] using hpos
      · cases hfn : fn with
        | xorLike bias =>
            simp [cutAtRoot, hqr, hfn, BFormula.leafCount] at hpos
            have hs :
                0 < BFormula.leafCount (cutAtRoot root L) w ∨
                0 < BFormula.leafCount (cutAtRoot root R) w := by omega
            rcases hs with hL | hR
            · exact ihL hL
            · exact ihR hR
        | andLike a b cc =>
            simp [cutAtRoot, hqr, hfn, BFormula.leafCount] at hpos
            have hs :
                0 < BFormula.leafCount (cutAtRoot root L) w ∨
                0 < BFormula.leafCount (cutAtRoot root R) w := by omega
            rcases hs with hL | hR
            · exact ihL hL
            · exact ihR hR

theorem cutAtRoot_leafSize_eq_root_add_inputs
    (root : Nat) (T : TaggedFormula) :
    (cutAtRoot root T).leafSize =
      BFormula.leafCount (cutAtRoot root T) (.gate root) +
      BFormula.leafCount (cutAtRoot root T) (.inp 0) +
      BFormula.leafCount (cutAtRoot root T) (.inp 1) +
      BFormula.leafCount (cutAtRoot root T) (.inp 2) +
      BFormula.leafCount (cutAtRoot root T) (.inp 3) := by
  induction T with
  | var i =>
      rcases MOD40FormulaObstructionDraft.fin4_cases i with h0 | h1 | h2 | h3
      · subst i
        simp [cutAtRoot, BFormula.leafSize, BFormula.leafCount] <;> rfl
      · subst i
        simp [cutAtRoot, BFormula.leafSize, BFormula.leafCount] <;> rfl
      · subst i
        simp [cutAtRoot, BFormula.leafSize, BFormula.leafCount] <;> rfl
      · subst i
        simp [cutAtRoot, BFormula.leafSize, BFormula.leafCount] <;> rfl
  | gate q fn L R ihL ihR =>
      by_cases hqr : q = root
      · subst q
        simp [cutAtRoot, BFormula.leafSize, BFormula.leafCount]
      · cases hfn : fn with
        | xorLike bias =>
            simp [cutAtRoot, hqr, hfn, BFormula.leafSize,
              BFormula.leafCount, ihL, ihR] <;> omega
        | andLike a b cc =>
            simp [cutAtRoot, hqr, hfn, BFormula.leafSize,
              BFormula.leafCount, ihL, ihR] <;> omega

private theorem three_leafCounts_le_leafSize
    {F : BFormula Wire} {u v w : Wire}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    BFormula.leafCount F u +
      BFormula.leafCount F v +
      BFormula.leafCount F w ≤ F.leafSize := by
  induction F with
  | var k =>
      by_cases hku : k = u
      · subst k
        simp [BFormula.leafCount, BFormula.leafSize, huv, huw]
      · by_cases hkv : k = v
        · subst k
          simp [BFormula.leafCount, BFormula.leafSize, hku, huv, hvw]
        · by_cases hkw : k = w
          · subst k
            simp [BFormula.leafCount, BFormula.leafSize,
              hku, hkv, huw, hvw]
          · simp [BFormula.leafCount, BFormula.leafSize,
              hku, hkv, hkw]
  | xorLike a L R ihL ihR =>
      simp [BFormula.leafCount, BFormula.leafSize] at ihL ihR ⊢
      omega
  | andLike a b cc L R ihL ihR =>
      simp [BFormula.leafCount, BFormula.leafSize] at ihL ihR ⊢
      omega

private theorem andSibling_positive_in_parent
    {pathVar k : Wire} {F : BFormula Wire}
    {P : MOD40FormulaObstructionDraft.PathSummary Wire}
    (hP : MOD40FormulaObstructionDraft.UniquePath pathVar F P)
    {S : MOD40FormulaObstructionDraft.PolSibling Wire}
    (hS : S ∈ P.andSibs)
    (hk : 0 < BFormula.leafCount S.formula k) :
    0 < BFormula.leafCount F k := by
  have hp := MOD40FormulaObstructionDraft.UniquePath.leafCount_partition hP k
  have hm : BFormula.leafCount S.formula k ∈
      P.andSibs.map (fun U => BFormula.leafCount U.formula k) :=
    List.mem_map.mpr ⟨S, hS, rfl⟩
  have hle := MOD40FormulaObstructionDraft.nat_mem_le_sum hm
  omega

private theorem xorSibling_positive_in_parent
    {pathVar k : Wire} {F : BFormula Wire}
    {P : MOD40FormulaObstructionDraft.PathSummary Wire}
    (hP : MOD40FormulaObstructionDraft.UniquePath pathVar F P)
    {G : BFormula Wire}
    (hG : G ∈ P.xorSibs)
    (hk : 0 < BFormula.leafCount G k) :
    0 < BFormula.leafCount F k := by
  have hp := MOD40FormulaObstructionDraft.UniquePath.leafCount_partition hP k
  have hm : BFormula.leafCount G k ∈
      P.xorSibs.map (fun U => BFormula.leafCount U k) :=
    List.mem_map.mpr ⟨G, hG, rfl⟩
  have hle := MOD40FormulaObstructionDraft.nat_mem_le_sum hm
  omega

/-- Canonical four-variable presentation of the distinct-leaf residual.
    The first coordinate is the degree-one tree input solved from the
    normalized root parity `s`; the fourth coordinate is the unique outside
    degree-one input. -/
def H40env (s a b z : Bool) : Fin 4 → Bool :=
  fun q =>
    if q = 0 then xor (xor a b) s
    else if q = 1 then a
    else if q = 2 then b
    else z

def H40 (s a b z : Bool) : Bool :=
  MOD40FormulaObstructionDraft.M40 (H40env s a b z)

def HD40 (s a b : Bool) : Bool :=
  xor (H40 s a b false) (H40 s a b true)

open KnuthBits (digit digit_le digit_xor perm_four sum_four)

/-- The three leaves on the cut side have total weight of parity s. -/
private theorem H40_weight (s a b z : Bool) :
    H40 s a b z = decide ((((digit a + digit b) % 2 + digit s) % 2 +
        digit a + digit b + digit z) % 3 = 0) := by
  unfold H40
  rw [MOD40FormulaObstructionDraft.M40_eq
    (i:=0) (j:=1) (k:=2) (l:=3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), ← digit_xor a b, ← digit_xor]
  rfl

private theorem digit_true (x : Bool) : x = true ↔ digit x = 1 := by cases x <;> decide

private theorem digit_false (x : Bool) : x = false ↔ digit x = 0 := by cases x <;> decide

-- The weight lies between a+b and a+b+1 and has the parity s.
private theorem cut_weight (s a b : Bool) :
    let n := digit a + digit b
    let w := ((n % 2 + digit s) % 2 + digit a + digit b)
    n ≤ w ∧ w ≤ n+1 ∧ w%2 = digit s := by
  have := digit_le s
  dsimp only
  constructor
  · omega
  constructor
  · omega
  rw [Nat.add_assoc, Nat.add_mod, Nat.mod_mod, Nat.mod_add_mod]
  omega

private theorem HD40_verified (s a b : Bool) :
    HD40 s a b = ((!s) || (a && b)) := by
  have := digit_le s
  have := digit_le a
  have := digit_le b
  have cw := cut_weight s a b
  dsimp only at cw
  have diff (u v : Bool) : xor u v = true ↔ ¬ (u = true ↔ v = true) := by
    cases u <;> simp
  rw [Bool.eq_iff_iff, HD40, diff, H40_weight, H40_weight, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', digit_false s, digit_true a, digit_true b]
  simp only [decide_eq_true_eq, show digit false = 0 from rfl, show digit true = 1 from rfl]
  generalize ((digit a + digit b) % 2 + digit s) % 2 + digit a + digit b = w at cw ⊢
  have supp : ¬ (w % 3 = 0 ↔ (w+1) % 3 = 0) ↔ w ≠ 1 := by omega
  rw [supp]
  omega

private theorem H40_zero (s a b : Bool) :
    H40 s a b false = if s then a && b else (!a) && (!b) := by
  have := digit_le a
  have := digit_le b
  have := digit_le s
  have := cut_weight s a b
  rw [H40_weight, Bool.eq_iff_iff, decide_eq_true_eq, show digit false = 0 from rfl]
  split
  next h =>
    rw [digit_true] at h
    rw [Bool.and_eq_true, digit_true, digit_true]
    omega
  next h =>
    rw [digit_true] at h
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', digit_false, digit_false]
    omega

/-- Physical placement of the four distinct circuit inputs. -/
def physicalHEnv
    (t a b z : Fin 4) (s va vb vz : Bool) : Fin 4 → Bool :=
  fun q =>
    if q = t then xor (xor va vb) s
    else if q = a then va
    else if q = b then vb
    else if q = z then vz
    else false

private theorem M40_physicalH_eq_H40
    (t a b z : Fin 4)
    (hta : t ≠ a) (htb : t ≠ b) (htz : t ≠ z)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (s va vb vz : Bool) :
    MOD40FormulaObstructionDraft.M40
        (physicalHEnv t a b z s va vb vz) =
      H40 s va vb vz := by
  rw [MOD40FormulaObstructionDraft.M40_eq hta.symm htb.symm htz.symm hab haz hbz,
    H40_weight, ← digit_xor va vb, ← digit_xor]
  simp only [physicalHEnv, ite_true, ite_eq_right hta.symm, ite_eq_right htb.symm,
    ite_eq_right htz.symm, ite_eq_right hab.symm, ite_eq_right haz.symm, ite_eq_right hbz.symm]
  rfl

/-- Abstract value environment of the five-leaf residual.  Unlike
    `rootCutEnv`, the normalized root signal `s` is explicit. -/
def abstractHEnv
    (root t a b z : Nat) (totalBias : Bool)
    (s va vb vz : Bool) : Wire → Bool
  | .gate q => if q = root then xor s totalBias else false
  | .inp n =>
      if n = t then xor (xor va vb) s
      else if n = a then va
      else if n = b then vb
      else if n = z then vz
      else false
  | .const c => c

private theorem abstractHEnv_set_z
    (root t a b z : Nat) (totalBias s va vb : Bool)
    (htz : t ≠ z) (haz : a ≠ z) (hbz : b ≠ z) :
    MOD40FormulaObstructionDraft.setVar
        (abstractHEnv root t a b z totalBias s va vb false)
        (.inp z) true =
      abstractHEnv root t a b z totalBias s va vb true := by
  funext w
  cases w with
  | inp n =>
      by_cases hnz : n = z
      · subst n
        have hzt : z ≠ t := fun h => htz h.symm
        have hza : z ≠ a := fun h => haz h.symm
        have hzb : z ≠ b := fun h => hbz h.symm
        simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv,
          hzt, hza, hzb]
      · simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv, hnz]
  | const c =>
      simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv]
  | gate q =>
      simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv]

private theorem abstractHEnv_change_s
    (root t a b z : Nat) (totalBias va vb vz : Bool)
    (hta : t ≠ a) (htb : t ≠ b) (htz : t ≠ z) :
    abstractHEnv root t a b z totalBias true va vb vz =
      MOD40FormulaObstructionDraft.setVar
        (MOD40FormulaObstructionDraft.setVar
          (abstractHEnv root t a b z totalBias false va vb vz)
          (.gate root) (xor true totalBias))
        (.inp t) (xor (xor va vb) true) := by
  funext w
  cases w with
  | inp n =>
      by_cases hnt : n = t
      · subst n
        simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv,
          hta, htb, htz]
      · simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv, hnt]
  | const c =>
      simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv]
  | gate q =>
      by_cases hqr : q = root
      · subst q
        simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv]
      · simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv, hqr]

private theorem abstractHEnv_change_a
    (root t a b z : Nat) (totalBias s vb vz : Bool)
    (hta : t ≠ a) (hab : a ≠ b) (haz : a ≠ z) :
    abstractHEnv root t a b z totalBias s true vb vz =
      MOD40FormulaObstructionDraft.setVar
        (MOD40FormulaObstructionDraft.setVar
          (abstractHEnv root t a b z totalBias s false vb vz)
          (.inp a) true)
        (.inp t) (xor (xor true vb) s) := by
  funext w
  cases w with
  | inp n =>
      by_cases hnt : n = t
      · subst n
        simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv, hta]
      · by_cases hna : n = a
        · subst n
          simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv,
            hta, hab, haz]
        · simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv,
            hnt, hna]
  | const c =>
      simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv]
  | gate q =>
      simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv]

private theorem abstractHEnv_change_b
    (root t a b z : Nat) (totalBias s va vz : Bool)
    (htb : t ≠ b) (hab : a ≠ b) (hbz : b ≠ z) :
    abstractHEnv root t a b z totalBias s va true vz =
      MOD40FormulaObstructionDraft.setVar
        (MOD40FormulaObstructionDraft.setVar
          (abstractHEnv root t a b z totalBias s va false vz)
          (.inp b) true)
        (.inp t) (xor (xor va true) s) := by
  funext w
  cases w with
  | inp n =>
      by_cases hnt : n = t
      · subst n
        simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv, htb]
      · by_cases hnb : n = b
        · subst n
          have hbt : b ≠ t := fun h => htb h.symm
          have hba : b ≠ a := fun h => hab h.symm
          simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv,
            hbt, hba, hbz]
        · simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv,
            hnt, hnb]
  | const c =>
      simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv]
  | gate q =>
      simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv]

private theorem eval_eq_of_two_zero_counts
    (F : BFormula Wire) (u v : Wire)
    (hu : BFormula.leafCount F u = 0)
    (hv : BFormula.leafCount F v = 0)
    (x y : Wire → Bool)
    (hxy :
      y = MOD40FormulaObstructionDraft.setVar
            (MOD40FormulaObstructionDraft.setVar x u (y u))
            v (y v)) :
    BFormula.eval F y = BFormula.eval F x := by
  rw [hxy]
  calc
    BFormula.eval F
        (MOD40FormulaObstructionDraft.setVar
          (MOD40FormulaObstructionDraft.setVar x u (y u)) v (y v)) =
        BFormula.eval F
          (MOD40FormulaObstructionDraft.setVar x u (y u)) :=
      MOD40FormulaObstructionDraft.BFormula.eval_setVar_eq_of_leafCount_zero
        F v hv _ _
    _ = BFormula.eval F x :=
      MOD40FormulaObstructionDraft.BFormula.eval_setVar_eq_of_leafCount_zero
        F u hu _ _

private theorem fin4_one_of_four_distinct
    (t a b z q : Fin 4)
    (hta : t ≠ a) (htb : t ≠ b) (htz : t ≠ z)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) :
    q = t ∨ q = a ∨ q = b ∨ q = z := by
  omega

attribute [local instance] Classical.propDecidable

/-- Five-leaf formula obstruction in the normalized root-cut coordinates.
    This is the formula-level core of the distinct-leaf case. -/
private theorem five_leaf_H40_impossible
    (F : BFormula Wire)
    (root t a b z : Nat)
    (hta : t ≠ a) (htb : t ≠ b) (htz : t ≠ z)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (totalBias : Bool)
    (hsize : F.leafSize = 5)
    (hroot : BFormula.leafCount F (.gate root) = 2)
    (ht0 : BFormula.leafCount F (.inp t) = 0)
    (ha1 : BFormula.leafCount F (.inp a) = 1)
    (hb1 : BFormula.leafCount F (.inp b) = 1)
    (hz1 : BFormula.leafCount F (.inp z) = 1)
    (hsupport :
      ∀ w : Wire, 0 < BFormula.leafCount F w →
        w = .gate root ∨ w = .inp t ∨ w = .inp a ∨
        w = .inp b ∨ w = .inp z)
    (hsem :
      ∀ s va vb vz : Bool,
        BFormula.eval F
            (abstractHEnv root t a b z totalBias s va vb vz) =
          H40 s va vb vz) : False := by
  rcases MOD40FormulaObstructionDraft.UniquePath.exists_of_leafCount_one
      F (.inp z) hz1 with ⟨P, hP⟩
  have hsib :=
    MOD40FormulaObstructionDraft.UniquePath.leafSize_eq_one_add_siblingSize hP
  have hsib4 : P.siblingSize = 4 := by omega

  have hzSetFalse :
      ∀ s va vb,
        MOD40FormulaObstructionDraft.setVar
            (abstractHEnv root t a b z totalBias s va vb false)
            (.inp z) false =
          abstractHEnv root t a b z totalBias s va vb false := by
    intro s va vb
    funext w
    cases w with
    | inp n =>
        by_cases hnz : n = z
        · subst n
          have hzt : z ≠ t := fun h => htz h.symm
          have hza : z ≠ a := fun h => haz h.symm
          have hzb : z ≠ b := fun h => hbz h.symm
          simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv,
            hzt, hza, hzb]
        · simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv, hnz]
    | const c =>
        simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv]
    | gate q =>
        simp [MOD40FormulaObstructionDraft.setVar, abstractHEnv]

  have hAndEq :
      ∀ s va vb,
        P.andValue
            (abstractHEnv root t a b z totalBias s va vb false) =
          HD40 s va vb := by
    intro s va vb
    have hder :=
      MOD40FormulaObstructionDraft.UniquePath.deriv_eq_andValue hP
        (abstractHEnv root t a b z totalBias s va vb false)
    unfold MOD40FormulaObstructionDraft.bderiv at hder
    rw [hzSetFalse s va vb,
      abstractHEnv_set_z root t a b z totalBias s va vb htz haz hbz,
      hsem s va vb false, hsem s va vb true] at hder
    exact hder.symm

  have hD000 : HD40 false false false = true := by
    simp [HD40_verified]
  have hD100 : HD40 true false false = false := by
    simp [HD40_verified]
  have hD111 : HD40 true true true = true := by
    simp [HD40_verified]
  have hD010 : HD40 false true false = true := by
    simp [HD40_verified]
  have hD001 : HD40 false false true = true := by
    simp [HD40_verified]
  have hD101 : HD40 true false true = false := by
    simp [HD40_verified]
  have hD110 : HD40 true true false = false := by
    simp [HD40_verified]

  have hAndNc : MOD40FormulaObstructionDraft.Nonconstant P.andValue := by
    refine ⟨
      abstractHEnv root t a b z totalBias false false false false,
      abstractHEnv root t a b z totalBias true false false false, ?_⟩
    rw [hAndEq false false false, hAndEq true false false,
      hD000, hD100]
    simp

  have hfactor2 :
      ∀ S ∈ P.andSibs,
        MOD40FormulaObstructionDraft.Nonconstant
          (MOD40FormulaObstructionDraft.PathSummary.factorValue S) →
        2 ≤ S.formula.leafSize := by
    intro S hS hnc
    apply Classical.byContradiction
    intro hnot
    have hle1 : S.formula.leafSize ≤ 1 := by omega
    have hposS := BFormula.leafSize_pos S.formula
    have hsize1 : S.formula.leafSize = 1 := by omega
    rcases BFormula.leafSize_eq_one_iff.mp hsize1 with ⟨k, hkF⟩
    rcases S with ⟨G, pol⟩
    change G = .var k at hkF
    subst G
    have hkPath0 :=
      MOD40FormulaObstructionDraft.UniquePath.andSibling_avoids_path_var
        hP hS
    have hkPath : k ≠ .inp z := by
      intro h
      subst k
      simp [BFormula.leafCount] at hkPath0
    have hkt0 :=
      (MOD40FormulaObstructionDraft.sibling_avoids_of_parent_zero hP ht0).1
        ⟨.var k, pol⟩ hS
    have hkt : k ≠ .inp t := by
      intro h
      subst k
      simp [BFormula.leafCount] at hkt0
    have hkPosParent : 0 < BFormula.leafCount F k :=
      andSibling_positive_in_parent hP hS (by
        simp [BFormula.leafCount])
    have hkShape := hsupport k hkPosParent
    have htrue :
        ∀ s va vb, HD40 s va vb = true →
          MOD40FormulaObstructionDraft.PathSummary.factorValue
            ⟨.var k, pol⟩
            (abstractHEnv root t a b z totalBias s va vb false) = true := by
      intro s va vb hD
      apply MOD40FormulaObstructionDraft.UniquePath.andValue_true_of_mem P hS
      rw [hAndEq, hD]
    rcases hkShape with hkRoot | hkT | hkA | hkB | hkZ
    · subst k
      have h0 := htrue false false false hD000
      have h1 := htrue true true true hD111
      simp [MOD40FormulaObstructionDraft.PathSummary.factorValue,
        BFormula.eval, abstractHEnv] at h0 h1
      cases totalBias <;> cases pol <;> simp_all
    · exact False.elim (hkt hkT)
    · subst k
      have h0 := htrue false false false hD000
      have h1 := htrue false true false hD010
      simp [MOD40FormulaObstructionDraft.PathSummary.factorValue,
        BFormula.eval, abstractHEnv, hta, hab, haz] at h0 h1
      cases pol <;> simp_all
    · subst k
      have h0 := htrue false false false hD000
      have h1 := htrue false false true hD001
      simp [MOD40FormulaObstructionDraft.PathSummary.factorValue,
        BFormula.eval, abstractHEnv, htb, hab, hbz] at h0 h1
      cases pol <;> simp_all
    · exact False.elim (hkPath hkZ)

  have hncPos :=
    MOD40FormulaObstructionDraft.ncCount_pos_of_andValue_nonconstant P hAndNc
  have hnc1 : 1 ≤ MOD40FormulaObstructionDraft.ncCount P.andSibs := by omega

  have hxor1 : P.xorSize ≤ 1 := by
    by_cases htwo : 2 ≤ MOD40FormulaObstructionDraft.ncCount P.andSibs
    · have hA4 :=
        MOD40FormulaObstructionDraft.andSize_ge_mul_ncCount P 2 hfactor2
      unfold MOD40FormulaObstructionDraft.PathSummary.siblingSize at hsib4
      omega
    · have hncEq : MOD40FormulaObstructionDraft.ncCount P.andSibs = 1 := by omega
      have huniq :=
        MOD40FormulaObstructionDraft.unique_nonconstant_factor_of_ncCount_one
          P.andSibs hncEq hAndNc
      rcases huniq with ⟨S, hS, hSnc, hprod⟩
      have hSt0 :=
        (MOD40FormulaObstructionDraft.sibling_avoids_of_parent_zero hP ht0).1
          S hS
      have hSrootPos :
          0 < BFormula.leafCount S.formula (.gate root) := by
        apply Classical.byContradiction
        intro hnot
        have hz : BFormula.leafCount S.formula (.gate root) = 0 := by omega
        let E0 := abstractHEnv root t a b z totalBias false false false false
        let E1 := abstractHEnv root t a b z totalBias true false false false
        have henv :
            E1 = MOD40FormulaObstructionDraft.setVar
              (MOD40FormulaObstructionDraft.setVar E0 (.gate root) (E1 (.gate root)))
              (.inp t) (E1 (.inp t)) := by
          dsimp [E0, E1]
          simpa [abstractHEnv] using
            abstractHEnv_change_s root t a b z totalBias false false false
              hta htb htz
        have heval :=
          eval_eq_of_two_zero_counts S.formula (.gate root) (.inp t)
            hz hSt0 E0 E1 henv
        have hfac :
            MOD40FormulaObstructionDraft.PathSummary.factorValue S E1 =
              MOD40FormulaObstructionDraft.PathSummary.factorValue S E0 := by
          unfold MOD40FormulaObstructionDraft.PathSummary.factorValue
          rw [heval]
        have h1 :
            MOD40FormulaObstructionDraft.PathSummary.factorValue S E1 =
              P.andValue E1 := by
          simpa [MOD40FormulaObstructionDraft.PathSummary.andValue] using
            (hprod E1).symm
        have h0 :
            MOD40FormulaObstructionDraft.PathSummary.factorValue S E0 =
              P.andValue E0 := by
          simpa [MOD40FormulaObstructionDraft.PathSummary.andValue] using
            (hprod E0).symm
        rw [h1, h0, hAndEq true false false, hAndEq false false false,
          hD100, hD000] at hfac
        cases hfac
      have hSaPos : 0 < BFormula.leafCount S.formula (.inp a) := by
        apply Classical.byContradiction
        intro hnot
        have hz : BFormula.leafCount S.formula (.inp a) = 0 := by omega
        let E0 := abstractHEnv root t a b z totalBias true false true false
        let E1 := abstractHEnv root t a b z totalBias true true true false
        have henv :
            E1 = MOD40FormulaObstructionDraft.setVar
              (MOD40FormulaObstructionDraft.setVar E0 (.inp a) (E1 (.inp a)))
              (.inp t) (E1 (.inp t)) := by
          dsimp [E0, E1]
          simpa [abstractHEnv] using
            abstractHEnv_change_a root t a b z totalBias true true false
              hta hab haz
        have heval :=
          eval_eq_of_two_zero_counts S.formula (.inp a) (.inp t)
            hz hSt0 E0 E1 henv
        have hfac :
            MOD40FormulaObstructionDraft.PathSummary.factorValue S E1 =
              MOD40FormulaObstructionDraft.PathSummary.factorValue S E0 := by
          unfold MOD40FormulaObstructionDraft.PathSummary.factorValue
          rw [heval]
        have h1 :
            MOD40FormulaObstructionDraft.PathSummary.factorValue S E1 =
              P.andValue E1 := by
          simpa [MOD40FormulaObstructionDraft.PathSummary.andValue] using
            (hprod E1).symm
        have h0 :
            MOD40FormulaObstructionDraft.PathSummary.factorValue S E0 =
              P.andValue E0 := by
          simpa [MOD40FormulaObstructionDraft.PathSummary.andValue] using
            (hprod E0).symm
        rw [h1, h0, hAndEq true true true, hAndEq true false true,
          hD111, hD101] at hfac
        cases hfac
      have hSbPos : 0 < BFormula.leafCount S.formula (.inp b) := by
        apply Classical.byContradiction
        intro hnot
        have hz : BFormula.leafCount S.formula (.inp b) = 0 := by omega
        let E0 := abstractHEnv root t a b z totalBias true true false false
        let E1 := abstractHEnv root t a b z totalBias true true true false
        have henv :
            E1 = MOD40FormulaObstructionDraft.setVar
              (MOD40FormulaObstructionDraft.setVar E0 (.inp b) (E1 (.inp b)))
              (.inp t) (E1 (.inp t)) := by
          dsimp [E0, E1]
          simpa [abstractHEnv] using
            abstractHEnv_change_b root t a b z totalBias true true false
              htb hab hbz
        have heval :=
          eval_eq_of_two_zero_counts S.formula (.inp b) (.inp t)
            hz hSt0 E0 E1 henv
        have hfac :
            MOD40FormulaObstructionDraft.PathSummary.factorValue S E1 =
              MOD40FormulaObstructionDraft.PathSummary.factorValue S E0 := by
          unfold MOD40FormulaObstructionDraft.PathSummary.factorValue
          rw [heval]
        have h1 :
            MOD40FormulaObstructionDraft.PathSummary.factorValue S E1 =
              P.andValue E1 := by
          simpa [MOD40FormulaObstructionDraft.PathSummary.andValue] using
            (hprod E1).symm
        have h0 :
            MOD40FormulaObstructionDraft.PathSummary.factorValue S E0 =
              P.andValue E0 := by
          simpa [MOD40FormulaObstructionDraft.PathSummary.andValue] using
            (hprod E0).symm
        rw [h1, h0, hAndEq true true true, hAndEq true true false,
          hD111, hD110] at hfac
        cases hfac
      have hS3 : 3 ≤ S.formula.leafSize := by
        have hle :=
          three_leafCounts_le_leafSize
            (F := S.formula)
            (u := .gate root) (v := .inp a) (w := .inp b)
            (by simp) (by simp) (by simp [hab])
        omega
      have hmem : S.formula.leafSize ∈
          P.andSibs.map (fun U => U.formula.leafSize) :=
        List.mem_map.mpr ⟨S, hS, rfl⟩
      have hAle : S.formula.leafSize ≤ P.andSize :=
        MOD40FormulaObstructionDraft.nat_mem_le_sum hmem
      unfold MOD40FormulaObstructionDraft.PathSummary.siblingSize at hsib4
      omega

  have hcof :
      ∀ s va vb, HD40 s va vb = true →
        H40 s va vb false =
          P.xorValue
            (abstractHEnv root t a b z totalBias s va vb false) := by
    intro s va vb hD
    let E := abstractHEnv root t a b z totalBias s va vb false
    have hderTrue :
        MOD40FormulaObstructionDraft.bderiv (BFormula.eval F) (.inp z) E = true := by
      rw [MOD40FormulaObstructionDraft.UniquePath.deriv_eq_andValue hP]
      dsimp [E]
      rw [hAndEq, hD]
    have hraw :=
      MOD40FormulaObstructionDraft.UniquePath.zero_cofactor_eq_xorValue_of_deriv_one
        hP E hderTrue
    have hset :
        MOD40FormulaObstructionDraft.setVar E (.inp z) false = E := by
      dsimp [E]
      exact hzSetFalse s va vb
    rw [hset] at hraw
    dsimp [E] at hraw
    rw [hsem s va vb false] at hraw
    exact hraw

  have hC000 : H40 false false false false = true := by
    have h := H40_zero false false false
    simpa using h
  have hC001 : H40 false false true false = false := by
    have h := H40_zero false false true
    simpa using h
  have hC010 : H40 false true false false = false := by
    have h := H40_zero false true false
    simpa using h

  rcases MOD40FormulaObstructionDraft.xorSibs_shape_of_xorSize_le_one P hxor1 with
      hnil | ⟨k, hsingle⟩
  · have c0 := hcof false false false hD000
    have c1 := hcof false false true hD001
    rw [hC000] at c0
    rw [hC001] at c1
    simp [MOD40FormulaObstructionDraft.PathSummary.xorValue,
      MOD40FormulaObstructionDraft.PathSummary.xorTerms, hnil] at c0 c1
    cases P.bias <;> simp_all
  · have hkMem : (.var k : BFormula Wire) ∈ P.xorSibs := by
      rw [hsingle]
      simp
    have hkPath0 :=
      MOD40FormulaObstructionDraft.UniquePath.xorSibling_avoids_path_var hP hkMem
    have hkPath : k ≠ .inp z := by
      intro h
      subst k
      simp [BFormula.leafCount] at hkPath0
    have hkt0 :=
      (MOD40FormulaObstructionDraft.sibling_avoids_of_parent_zero hP ht0).2
        (.var k) hkMem
    have hkt : k ≠ .inp t := by
      intro h
      subst k
      simp [BFormula.leafCount] at hkt0
    have hkPosParent : 0 < BFormula.leafCount F k :=
      xorSibling_positive_in_parent hP hkMem (by
        simp [BFormula.leafCount])
    have hkShape := hsupport k hkPosParent
    rcases hkShape with hkRoot | hkT | hkA | hkB | hkZ
    · subst k
      have c0 := hcof false false false hD000
      have c1 := hcof false false true hD001
      rw [hC000] at c0
      rw [hC001] at c1
      simp [MOD40FormulaObstructionDraft.PathSummary.xorValue,
        MOD40FormulaObstructionDraft.PathSummary.xorTerms, hsingle,
        BFormula.eval, abstractHEnv] at c0 c1
      exact c0 c1
    · exact False.elim (hkt hkT)
    · subst k
      have c0 := hcof false false false hD000
      have c1 := hcof false false true hD001
      rw [hC000] at c0
      rw [hC001] at c1
      simp [MOD40FormulaObstructionDraft.PathSummary.xorValue,
        MOD40FormulaObstructionDraft.PathSummary.xorTerms, hsingle,
        BFormula.eval, abstractHEnv, hta, hab, haz] at c0 c1
      cases P.bias <;> simp_all
    · subst k
      have c0 := hcof false false false hD000
      have c1 := hcof false true false hD010
      rw [hC000] at c0
      rw [hC010] at c1
      simp [MOD40FormulaObstructionDraft.PathSummary.xorValue,
        MOD40FormulaObstructionDraft.PathSummary.xorTerms, hsingle,
        BFormula.eval, abstractHEnv, htb, hab, hbz] at c0 c1
      cases P.bias <;> simp_all
    · exact False.elim (hkPath hkZ)

private theorem other_tree_leaf_degree_two
    (c : Circuit) (hcan : Canonical40 c)
    (T : SelectedPrimaryParityTree c)
    {t a : Nat}
    (htMem : t ∈ T.leaves) (haMem : a ∈ T.leaves)
    (hta : t ≠ a)
    (htdeg : inpOutDeg c t = 1)
    (ha : a < 4) :
    inpOutDeg c a = 2 := by
  rcases canonical40_input_degree_one_or_two c hcan ha with h1 | h2
  · exact False.elim
      (L4R4LeafPaths.two_degree_one_primary_leaves_impossible
        c hcan T htMem haMem hta htdeg h1)
  · exact h2

private theorem root_not_reader_of_distinct_tree_input
    (c : Circuit) (root child r u : Nat)
    (hshape :
      ((c.getD root GATE_DEFAULT).lhs = .inp r ∧
       (c.getD root GATE_DEFAULT).rhs = .gate child) ∨
      ((c.getD root GATE_DEFAULT).rhs = .inp r ∧
       (c.getD root GATE_DEFAULT).lhs = .gate child))
    (hur : u ≠ r) :
    root ∉ readersOfWire c (.inp u) := by
  intro hmem
  have href := (reader_mem_refs c hmem).2
  have hread := (refsWireB_true_iff_reads _ _).mp href
  rcases hshape with hLR | hRL
  · rcases hread with hL | hR
    · have hbad : Wire.inp r = Wire.inp u := hLR.1.symm.trans hL
      exact hur (Wire.inp.inj hbad.symm)
    · have hbad : Wire.gate child = Wire.inp u := hLR.2.symm.trans hR
      cases hbad
  · rcases hread with hL | hR
    · have hbad : Wire.gate child = Wire.inp u := hRL.2.symm.trans hL
      cases hbad
    · have hbad : Wire.inp r = Wire.inp u := hRL.1.symm.trans hR
      exact hur (Wire.inp.inj hbad.symm)

private theorem child_not_reader_of_distinct_input
    (c : Circuit) (child i j u : Nat)
    (hchildL : (c.getD child GATE_DEFAULT).lhs = .inp i)
    (hchildR : (c.getD child GATE_DEFAULT).rhs = .inp j)
    (hui : u ≠ i) (huj : u ≠ j) :
    child ∉ readersOfWire c (.inp u) := by
  intro hmem
  have href := (reader_mem_refs c hmem).2
  have hread := (refsWireB_true_iff_reads _ _).mp href
  rcases hread with hL | hR
  · have hbad : Wire.inp i = Wire.inp u := hchildL.symm.trans hL
    exact hui (Wire.inp.inj hbad.symm)
  · have hbad : Wire.inp j = Wire.inp u := hchildR.symm.trans hR
    exact huj (Wire.inp.inj hbad.symm)

private theorem cut_leafSize_five_of_profile
    (root t a b z : Nat)
    (ht : t < 4) (ha : a < 4) (hb : b < 4) (hz : z < 4)
    (hta : t ≠ a) (htb : t ≠ b) (htz : t ≠ z)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (Tfull : TaggedFormula)
    (hroot : BFormula.leafCount (cutAtRoot root Tfull) (.gate root) = 2)
    (ht0 : BFormula.leafCount (cutAtRoot root Tfull) (.inp t) = 0)
    (ha1 : BFormula.leafCount (cutAtRoot root Tfull) (.inp a) = 1)
    (hb1 : BFormula.leafCount (cutAtRoot root Tfull) (.inp b) = 1)
    (hz1 : BFormula.leafCount (cutAtRoot root Tfull) (.inp z) = 1) :
    (cutAtRoot root Tfull).leafSize = 5 := by
  have hsum := cutAtRoot_leafSize_eq_root_add_inputs root Tfull
  have e := sum_four (fun i => BFormula.leafCount (cutAtRoot root Tfull) (.inp i))
    (perm_four ht ha hb hz hta htb htz hab haz hbz)
  omega

private theorem rootCutEnv_eq_abstractHEnv
    (c : Circuit) (root t a b z : Nat)
    (ht : t < 4) (ha : a < 4) (hb : b < 4) (hz : z < 4)
    (hta : t ≠ a) (htb : t ≠ b) (htz : t ≠ z)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (totalBias : Bool)
    (hrootSem :
      ∀ x : Nat → Bool,
        computedWireFrom x [] c (.gate root) =
          xor (xor (xor (x t) (x a)) (x b)) totalBias)
    (s va vb vz : Bool) :
    rootCutEnv c root
        (physicalHEnv ⟨t, ht⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨z, hz⟩ s va vb vz) =
      abstractHEnv root t a b z totalBias s va vb vz := by
  funext w
  cases w with
  | const cc =>
      simp [rootCutEnv, abstractHEnv]
  | gate q =>
      by_cases hqr : q = root
      · subst q
        rw [rootCutEnv, ite_eq_left rfl, hrootSem]
        have hat : a ≠ t := fun h => hta h.symm
        have hbt' : b ≠ t := fun h => htb h.symm
        have hba : b ≠ a := fun h => hab h.symm
        simp only [abstractHEnv, physicalHEnv, lift4, dite_eq_left ht,
          dite_eq_left ha, dite_eq_left hb, Fin.mk.injEq, ite_true, ite_eq_right hat,
          ite_eq_right hbt', ite_eq_right hba]
        bool_ring
      · simp [rootCutEnv, abstractHEnv, hqr]
  | inp n =>
      by_cases hn : n < 4
      · have hcases :=
          fin4_one_of_four_distinct
            ⟨t, ht⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨z, hz⟩ ⟨n, hn⟩
            (by intro h; exact hta (congrArg Fin.val h))
            (by intro h; exact htb (congrArg Fin.val h))
            (by intro h; exact htz (congrArg Fin.val h))
            (by intro h; exact hab (congrArg Fin.val h))
            (by intro h; exact haz (congrArg Fin.val h))
            (by intro h; exact hbz (congrArg Fin.val h))
        rcases hcases with hnt | hna | hnb | hnz
        · have hv : n = t := by
            simpa using congrArg Fin.val hnt
          subst n
          simp [rootCutEnv, abstractHEnv, physicalHEnv, lift4,
            ht, ha, hb, hz, hta, htb, htz, hab, haz, hbz]
        · have hv : n = a := by
            simpa using congrArg Fin.val hna
          subst n
          simp [rootCutEnv, abstractHEnv, physicalHEnv, lift4,
            ht, ha, hb, hz, hta, htb, htz, hab, haz, hbz]
        · have hv : n = b := by
            simpa using congrArg Fin.val hnb
          subst n
          simp [rootCutEnv, abstractHEnv, physicalHEnv, lift4,
            ht, ha, hb, hz, hta, htb, htz, hab, haz, hbz]
        · have hv : n = z := by
            simpa using congrArg Fin.val hnz
          subst n
          simp [rootCutEnv, abstractHEnv, physicalHEnv, lift4,
            ht, ha, hb, hz, hta, htb, htz, hab, haz, hbz]
      · have hnt : n ≠ t := by omega
        have hna : n ≠ a := by omega
        have hnb : n ≠ b := by omega
        have hnz : n ≠ z := by omega
        simp [rootCutEnv, abstractHEnv, lift4, hn,
          hnt, hna, hnb, hnz]

/-- If neither of the two collapsed gates directly reads an input, then
    root cutting does not change that input's occurrence count. -/
private theorem cut_input_count_eq_degree_of_no_cut_readers
    (c : Circuit) (hcan : Canonical40 c)
    (root child i : Nat)
    (hi : i < 4)
    {Tfull : TaggedFormula}
    (hrootNot : root ∉ readersOfWire c (.inp i))
    (hchildNot : child ∉ readersOfWire c (.inp i))
    (hprofile :
      ∀ q : Nat, q < c.length → q ≠ root → q ≠ child →
        cutGateOcc root Tfull q = 1)
    (hTfull : TaggedUnroll c (.gate (c.length - 1)) Tfull) :
    BFormula.leafCount (cutAtRoot root Tfull) (.inp i) = inpOutDeg c i := by
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hall :
      ∀ q, q ∈ readersOfWire c (.inp i) →
        cutGateOcc root Tfull q = 1 := by
    intro q hq
    have hqC : q < c.length := reader_mem_lt_length c hq
    have hqRoot : q ≠ root := by
      intro heq
      subst q
      exact hrootNot hq
    have hqChild : q ≠ child := by
      intro heq
      subst q
      exact hchildNot hq
    exact hprofile q hqC hqRoot hqChild
  have hsum :=
    sum_map_eq_length_of_all_one
      (readersOfWire c (.inp i))
      (cutGateOcc root Tfull) hall
  have hrec :=
    cutAtRoot_input_occurrence_readers
      c hcan.1.1 hred root hTfull ⟨i, hi⟩
  calc
    BFormula.leafCount (cutAtRoot root Tfull) (.inp i) =
        ((readersOfWire c (.inp i)).map
          (cutGateOcc root Tfull)).sum := by
      simpa [wireIndicator] using hrec
    _ = (readersOfWire c (.inp i)).length := hsum
    _ = inpOutDeg c i := readers_input_length_eq_outDeg c i

/-- Concrete extraction of two distinct degree-one inputs from `d1 = 2`.
    This is only a four-flag Boolean split, not circuit enumeration. -/
private theorem d1_eq_two_has_two_inputs
    (c : Circuit) (hd1 : d1 c = 2) :
    ∃ u v : Nat,
      u < 4 ∧ v < 4 ∧ u ≠ v ∧
      inpOutDeg c u = 1 ∧ inpOutDeg c v = 1 := by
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

/-- Positive leaves of a root-cut formula are supported on the root signal
    and four named, pairwise-distinct primary inputs. -/
private theorem cutAtRoot_support_of_four_inputs
    (root t a b z : Nat)
    (ht : t < 4) (ha : a < 4) (hb : b < 4) (hz : z < 4)
    (hta : t ≠ a) (htb : t ≠ b) (htz : t ≠ z)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (Tfull : TaggedFormula)
    (w : Wire)
    (hpos : 0 < BFormula.leafCount (cutAtRoot root Tfull) w) :
    w = .gate root ∨ w = .inp t ∨ w = .inp a ∨
      w = .inp b ∨ w = .inp z := by
  rcases cutAtRoot_positive_leaf_shape root Tfull w hpos with hroot | ⟨q, hq⟩
  · exact Or.inl hroot
  · have hcases :=
      fin4_one_of_four_distinct
        ⟨t, ht⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨z, hz⟩ q
        (by intro h; exact hta (congrArg Fin.val h))
        (by intro h; exact htb (congrArg Fin.val h))
        (by intro h; exact htz (congrArg Fin.val h))
        (by intro h; exact hab (congrArg Fin.val h))
        (by intro h; exact haz (congrArg Fin.val h))
        (by intro h; exact hbz (congrArg Fin.val h))
    rcases hcases with hqt | hqa | hqb | hqz
    · right; left
      calc
        w = .inp q.1 := hq
        _ = .inp t := by rw [hqt]
    · right; right; left
      calc
        w = .inp q.1 := hq
        _ = .inp a := by rw [hqa]
    · right; right; right; left
      calc
        w = .inp q.1 := hq
        _ = .inp b := by rw [hqb]
    · right; right; right; right
      calc
        w = .inp q.1 := hq
        _ = .inp z := by rw [hqz]

/-- Once the five-leaf profile and the normalized root parity are known,
    the verified `D/C` obstruction closes the circuit case. -/
private theorem five_leaf_bridge_false
    (c : Circuit)
    (root t a b z : Nat)
    (ht : t < 4) (ha : a < 4) (hb : b < 4) (hz : z < 4)
    (hta : t ≠ a) (htb : t ≠ b) (htz : t ≠ z)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (totalBias : Bool)
    (Tfull : TaggedFormula)
    (hrootSem :
      ∀ x : Nat → Bool,
        computedWireFrom x [] c (.gate root) =
          xor (xor (xor (x t) (x a)) (x b)) totalBias)
    (hsem :
      ∀ x : Fin 4 → Bool,
        BFormula.eval (cutAtRoot root Tfull) (rootCutEnv c root x) =
          MOD 3 0 4 (lift4 x))
    (hroot : BFormula.leafCount (cutAtRoot root Tfull) (.gate root) = 2)
    (ht0 : BFormula.leafCount (cutAtRoot root Tfull) (.inp t) = 0)
    (ha1 : BFormula.leafCount (cutAtRoot root Tfull) (.inp a) = 1)
    (hb1 : BFormula.leafCount (cutAtRoot root Tfull) (.inp b) = 1)
    (hz1 : BFormula.leafCount (cutAtRoot root Tfull) (.inp z) = 1) : False := by
  have hsize : (cutAtRoot root Tfull).leafSize = 5 :=
    cut_leafSize_five_of_profile
      root t a b z ht ha hb hz hta htb htz hab haz hbz
      Tfull hroot ht0 ha1 hb1 hz1
  have hsupport :
      ∀ w : Wire, 0 < BFormula.leafCount (cutAtRoot root Tfull) w →
        w = .gate root ∨ w = .inp t ∨ w = .inp a ∨
          w = .inp b ∨ w = .inp z :=
    cutAtRoot_support_of_four_inputs
      root t a b z ht ha hb hz hta htb htz hab haz hbz Tfull
  have hsemH :
      ∀ s va vb vz : Bool,
        BFormula.eval (cutAtRoot root Tfull)
            (abstractHEnv root t a b z totalBias s va vb vz) =
          H40 s va vb vz := by
    intro s va vb vz
    let x : Fin 4 → Bool :=
      physicalHEnv ⟨t, ht⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨z, hz⟩ s va vb vz
    have henv :
        rootCutEnv c root x =
          abstractHEnv root t a b z totalBias s va vb vz := by
      simpa [x] using
        rootCutEnv_eq_abstractHEnv
          c root t a b z ht ha hb hz hta htb htz hab haz hbz
          totalBias hrootSem s va vb vz
    calc
      BFormula.eval (cutAtRoot root Tfull)
          (abstractHEnv root t a b z totalBias s va vb vz) =
          BFormula.eval (cutAtRoot root Tfull) (rootCutEnv c root x) := by
            rw [henv]
      _ = MOD 3 0 4 (lift4 x) := hsem x
      _ = MOD40FormulaObstructionDraft.M40 x := rfl
      _ = H40 s va vb vz := by
        simpa [x] using
          M40_physicalH_eq_H40
            ⟨t, ht⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨z, hz⟩
            (by intro h; exact hta (congrArg Fin.val h))
            (by intro h; exact htb (congrArg Fin.val h))
            (by intro h; exact htz (congrArg Fin.val h))
            (by intro h; exact hab (congrArg Fin.val h))
            (by intro h; exact haz (congrArg Fin.val h))
            (by intro h; exact hbz (congrArg Fin.val h))
            s va vb vz
  exact five_leaf_H40_impossible
    (cutAtRoot root Tfull) root t a b z
    hta htb htz hab haz hbz totalBias
    hsize hroot ht0 ha1 hb1 hz1 hsupport hsemH

/-- The all-distinct three-leaf shape is impossible at `d1 = 2`.  R1 puts
    one of the two degree-one inputs in the selected tree; leaf collision
    puts the other outside.  The remaining two tree inputs therefore have
    degree two, yielding exactly the five-leaf root-cut profile. -/
private theorem distinct_leaf_case_false
    (c : Circuit) (hcan : Canonical40 c)
    (T : SelectedPrimaryParityTree c)
    (hlen : T.leaves.length = 3)
    (hd1 : d1 c = 2)
    (root child r i j : Nat)
    (hrootEq : root = T.root)
    (hrootC : root < c.length) (hchildC : child < c.length)
    (hchildRoot : child < root)
    (hr : r < 4) (hi : i < 4) (hj : j < 4)
    (hij : i ≠ j)
    {rootBias childBias : Bool}
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike rootBias)
    (hrootBranch : 2 ≤ gateOutDeg c root)
    (hchildFn : (c.getD child GATE_DEFAULT).fn = GateFn.xorLike childBias)
    (hchildDeg : gateOutDeg c child = 1)
    (hchildL : (c.getD child GATE_DEFAULT).lhs = .inp i)
    (hchildR : (c.getD child GATE_DEFAULT).rhs = .inp j)
    (hshape :
      ((c.getD root GATE_DEFAULT).lhs = .inp r ∧
       (c.getD root GATE_DEFAULT).rhs = .gate child ∧
       T.leaves = [r, i, j]) ∨
      ((c.getD root GATE_DEFAULT).rhs = .inp r ∧
       (c.getD root GATE_DEFAULT).lhs = .gate child ∧
       T.leaves = [i, j, r]))
    (hri : r ≠ i) (hrj : r ≠ j)
    {Tfull : TaggedFormula}
    (hTfull : TaggedUnroll c (.gate (c.length - 1)) Tfull)
    (hsem : ∀ x : Fin 4 → Bool,
      BFormula.eval (cutAtRoot root Tfull) (rootCutEnv c root x) =
        MOD 3 0 4 (lift4 x)) : False := by
  obtain ⟨hBX, _hX⟩ :=
    canonical40_d1_two_numerical_profile c hcan T hlen hd1
  have hshapeWire :
      ((c.getD root GATE_DEFAULT).lhs = .inp r ∧
       (c.getD root GATE_DEFAULT).rhs = .gate child) ∨
      ((c.getD root GATE_DEFAULT).rhs = .inp r ∧
       (c.getD root GATE_DEFAULT).lhs = .gate child) := by
    rcases hshape with hLR | hRL
    · exact Or.inl ⟨hLR.1, hLR.2.1⟩
    · exact Or.inr ⟨hRL.1, hRL.2.1⟩
  have hleaves : T.leaves = [r, i, j] ∨ T.leaves = [i, j, r] := by
    rcases hshape with hLR | hRL
    · exact Or.inl hLR.2.2
    · exact Or.inr hRL.2.2
  have hrMem : r ∈ T.leaves := by
    rcases hleaves with h | h
    · rw [h]; simp
    · rw [h]; simp
  have hiMem : i ∈ T.leaves := by
    rcases hleaves with h | h
    · rw [h]; simp
    · rw [h]; simp
  have hjMem : j ∈ T.leaves := by
    rcases hleaves with h | h
    · rw [h]; simp
    · rw [h]; simp

  have hgateProfile :=
    output_cut_gate_occ_profile
      c hcan root child r i j hrootC hchildC hchildRoot
      hrootFn hrootBranch hchildFn hchildDeg hchildL hchildR
      hshapeWire hBX hTfull
  have hrootZero := hgateProfile.1
  have hchildZero := hgateProfile.2.1
  have hotherProfile := hgateProfile.2.2
  have hrootCountT :
      BFormula.leafCount (cutAtRoot T.root Tfull) (.gate T.root) = 2 := by
    have hocc := cutAtRoot_occurrence_counts c hcan T hlen hd1 hTfull
    calc
      BFormula.leafCount (cutAtRoot T.root Tfull) (.gate T.root) =
          gateOutDeg c T.root := hocc.1
      _ = 2 := hocc.2.1
  have hrootCount :
      BFormula.leafCount (cutAtRoot root Tfull) (.gate root) = 2 := by
    rw [hrootEq]
    exact hrootCountT

  have hrootReadR : root ∈ readersOfWire c (.inp r) := by
    rcases hshapeWire with hLR | hRL
    · exact input_reader_mem c hrootC (Or.inl hLR.1)
    · exact input_reader_mem c hrootC (Or.inr hRL.1)
  have hchildReadI : child ∈ readersOfWire c (.inp i) :=
    input_reader_mem c hchildC (Or.inl hchildL)
  have hchildReadJ : child ∈ readersOfWire c (.inp j) :=
    input_reader_mem c hchildC (Or.inr hchildR)
  have hrootNotI : root ∉ readersOfWire c (.inp i) :=
    root_not_reader_of_distinct_tree_input
      c root child r i hshapeWire (by intro h; exact hri h.symm)
  have hrootNotJ : root ∉ readersOfWire c (.inp j) :=
    root_not_reader_of_distinct_tree_input
      c root child r j hshapeWire (by intro h; exact hrj h.symm)
  have hchildNotR : child ∉ readersOfWire c (.inp r) :=
    child_not_reader_of_distinct_input
      c child i j r hchildL hchildR hri hrj

  obtain ⟨u, v, hu, hv, huv, hdu, hdv⟩ :=
    d1_eq_two_has_two_inputs c hd1
  have hmin : L4GraphReducedMinimal.LengthMinimalFor (MOD 3 0 4) c :=
    L4SixGateActualSlack.lengthMinimalFor_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hgood :=
    L4R1Counting.two_degree_one_have_good
      0 (by omega) c hmin hu hv huv hdu hdv

  have hclose :
      ∀ t z : Nat,
        t < 4 → z < 4 → t ≠ z →
        inpOutDeg c t = 1 → inpOutDeg c z = 1 →
        L4R1Extraction.HasGoodBranch c t → False := by
    intro t z ht hz htz htdeg hzdeg hgoodt
    have htMem : t ∈ T.leaves :=
      good_branch_is_tree_leaf_of_BX_eq_one c T hBX hgoodt
    have hzNotMem : z ∉ T.leaves := by
      intro hzMem
      exact L4R4LeafPaths.two_degree_one_primary_leaves_impossible
        c hcan T htMem hzMem htz htdeg hzdeg
    have hzr : z ≠ r := by
      intro h
      subst z
      exact hzNotMem hrMem
    have hzi : z ≠ i := by
      intro h
      subst z
      exact hzNotMem hiMem
    have hzj : z ≠ j := by
      intro h
      subst z
      exact hzNotMem hjMem
    have htz' : t ≠ z := htz
    have htCases : t = r ∨ t = i ∨ t = j := by
      rcases hleaves with h | h
      · rw [h] at htMem
        simpa [or_assoc, or_left_comm, or_comm] using htMem
      · rw [h] at htMem
        simpa [or_assoc, or_left_comm, or_comm] using htMem
    have hzCountEq :
        BFormula.leafCount (cutAtRoot root Tfull) (.inp z) = inpOutDeg c z := by
      have hrootNotZ : root ∉ readersOfWire c (.inp z) :=
        root_not_reader_of_distinct_tree_input
          c root child r z hshapeWire hzr
      have hchildNotZ : child ∉ readersOfWire c (.inp z) :=
        child_not_reader_of_distinct_input
          c child i j z hchildL hchildR hzi hzj
      exact cut_input_count_eq_degree_of_no_cut_readers
        c hcan root child z hz hrootNotZ hchildNotZ
        hotherProfile hTfull
    have hz1 : BFormula.leafCount (cutAtRoot root Tfull) (.inp z) = 1 := by
      rw [hzCountEq, hzdeg]

    have hrootRaw :=
      selected_root_computed_formula
        c hcan root child r i j hrootC hchildC
        hrootFn hchildFn hchildL hchildR hshapeWire
    let totalBias : Bool := xor childBias rootBias

    rcases htCases with htr | hti | htj
    · subst t
      have hiDeg : inpOutDeg c i = 2 :=
        other_tree_leaf_degree_two
          c hcan T hrMem hiMem hri htdeg hi
      have hjDeg : inpOutDeg c j = 2 :=
        other_tree_leaf_degree_two
          c hcan T hrMem hjMem hrj htdeg hj
      have hr0 : BFormula.leafCount (cutAtRoot root Tfull) (.inp r) = 0 :=
        cut_input_count_zero_of_degree_one_cut_reader
          c hcan root child r hrootC hchildC hr htdeg
          (Or.inl hrootReadR) hTfull hrootZero hchildZero
      have hi1 : BFormula.leafCount (cutAtRoot root Tfull) (.inp i) = 1 := by
        apply cut_input_count_one_of_degree_two_one_cut_reader
          c hcan root child i child hi hiDeg hchildReadI hchildZero
          hotherProfile
        · constructor
          · intro h
            omega
          · intro _
            exact hrootNotI
        · exact hTfull
      have hj1 : BFormula.leafCount (cutAtRoot root Tfull) (.inp j) = 1 := by
        apply cut_input_count_one_of_degree_two_one_cut_reader
          c hcan root child j child hj hjDeg hchildReadJ hchildZero
          hotherProfile
        · constructor
          · intro h
            omega
          · intro _
            exact hrootNotJ
        · exact hTfull
      have hrootSem :
          ∀ x : Nat → Bool,
            computedWireFrom x [] c (.gate root) =
              xor (xor (xor (x r) (x i)) (x j)) totalBias := by
        intro x
        rw [hrootRaw x]
        dsimp [totalBias]
        bool_ring
      exact five_leaf_bridge_false
        c root r i j z hr hi hj hz
        hri hrj htz' hij
        (by intro h; exact hzi h.symm)
        (by intro h; exact hzj h.symm)
        totalBias Tfull hrootSem hsem
        hrootCount hr0 hi1 hj1 hz1

    · subst t
      have hrDeg : inpOutDeg c r = 2 :=
        other_tree_leaf_degree_two
          c hcan T hiMem hrMem (by intro h; exact hri h.symm) htdeg hr
      have hjDeg : inpOutDeg c j = 2 :=
        other_tree_leaf_degree_two
          c hcan T hiMem hjMem hij htdeg hj
      have hi0 : BFormula.leafCount (cutAtRoot root Tfull) (.inp i) = 0 :=
        cut_input_count_zero_of_degree_one_cut_reader
          c hcan root child i hrootC hchildC hi htdeg
          (Or.inr hchildReadI) hTfull hrootZero hchildZero
      have hr1 : BFormula.leafCount (cutAtRoot root Tfull) (.inp r) = 1 := by
        apply cut_input_count_one_of_degree_two_one_cut_reader
          c hcan root child r root hr hrDeg hrootReadR hrootZero
          hotherProfile
        · constructor
          · intro _
            exact hchildNotR
          · intro h
            omega
        · exact hTfull
      have hj1 : BFormula.leafCount (cutAtRoot root Tfull) (.inp j) = 1 := by
        apply cut_input_count_one_of_degree_two_one_cut_reader
          c hcan root child j child hj hjDeg hchildReadJ hchildZero
          hotherProfile
        · constructor
          · intro h
            omega
          · intro _
            exact hrootNotJ
        · exact hTfull
      have hrootSem :
          ∀ x : Nat → Bool,
            computedWireFrom x [] c (.gate root) =
              xor (xor (xor (x i) (x r)) (x j)) totalBias := by
        intro x
        rw [hrootRaw x]
        dsimp [totalBias]
        bool_ring
      exact five_leaf_bridge_false
        c root i r j z hi hr hj hz
        (by intro h; exact hri h.symm)
        hij htz' hrj
        (by intro h; exact hzr h.symm)
        (by intro h; exact hzj h.symm)
        totalBias Tfull hrootSem hsem
        hrootCount hi0 hr1 hj1 hz1

    · subst t
      have hrDeg : inpOutDeg c r = 2 :=
        other_tree_leaf_degree_two
          c hcan T hjMem hrMem (by intro h; exact hrj h.symm) htdeg hr
      have hiDeg : inpOutDeg c i = 2 :=
        other_tree_leaf_degree_two
          c hcan T hjMem hiMem (by intro h; exact hij h.symm) htdeg hi
      have hj0 : BFormula.leafCount (cutAtRoot root Tfull) (.inp j) = 0 :=
        cut_input_count_zero_of_degree_one_cut_reader
          c hcan root child j hrootC hchildC hj htdeg
          (Or.inr hchildReadJ) hTfull hrootZero hchildZero
      have hr1 : BFormula.leafCount (cutAtRoot root Tfull) (.inp r) = 1 := by
        apply cut_input_count_one_of_degree_two_one_cut_reader
          c hcan root child r root hr hrDeg hrootReadR hrootZero
          hotherProfile
        · constructor
          · intro _
            exact hchildNotR
          · intro h
            omega
        · exact hTfull
      have hi1 : BFormula.leafCount (cutAtRoot root Tfull) (.inp i) = 1 := by
        apply cut_input_count_one_of_degree_two_one_cut_reader
          c hcan root child i child hi hiDeg hchildReadI hchildZero
          hotherProfile
        · constructor
          · intro h
            omega
          · intro _
            exact hrootNotI
        · exact hTfull
      have hrootSem :
          ∀ x : Nat → Bool,
            computedWireFrom x [] c (.gate root) =
              xor (xor (xor (x j) (x r)) (x i)) totalBias := by
        intro x
        rw [hrootRaw x]
        dsimp [totalBias]
        bool_ring
      exact five_leaf_bridge_false
        c root j r i z hj hr hi hz
        (by intro h; exact hrj h.symm)
        (by intro h; exact hij h.symm)
        htz' hri
        (by intro h; exact hzr h.symm)
        (by intro h; exact hzi h.symm)
        totalBias Tfull hrootSem hsem
        hrootCount hj0 hr1 hi1 hz1

  rcases hgood with hgu | hgv
  · exact hclose u v hu hv huv hdu hdv hgu
  · exact hclose v u hv hu huv.symm hdv hdu hgv

/-- No selected three-leaf primary parity tree exists in the `d1 = 2`
    boundary case. -/
theorem canonical40_no_three_leaf_tree_at_d1_two
    (c : Circuit)
    (hcan : Canonical40 c)
    (_hnoAnd : NoInputAND c)
    (T : SelectedPrimaryParityTree c)
    (hlen : T.leaves.length = 3)
    (hd1 : d1 c = 2) :
    False := by
  obtain ⟨hBX, _hX⟩ :=
    canonical40_d1_two_numerical_profile c hcan T hlen hd1
  obtain ⟨rootBias, childBias, child, r, i, j,
      hrootC, hchildC, hchildRoot, hr, hi, hj, hij,
      hrootFn, hrootBranch, hchildFn, hchildDeg,
      hchildL, hchildR, hshape⟩ :=
    selected_three_leaf_exact_shape c hcan T hlen
  obtain ⟨Tfull, hTfull, hsem⟩ :=
    canonical40_selected_root_cut_formula c hcan T
  have hshapeWire :
      ((c.getD T.root GATE_DEFAULT).lhs = .inp r ∧
       (c.getD T.root GATE_DEFAULT).rhs = .gate child) ∨
      ((c.getD T.root GATE_DEFAULT).rhs = .inp r ∧
       (c.getD T.root GATE_DEFAULT).lhs = .gate child) := by
    rcases hshape with hLR | hRL
    · exact Or.inl ⟨hLR.1, hLR.2.1⟩
    · exact Or.inr ⟨hRL.1, hRL.2.1⟩
  have hprofile :=
    output_cut_gate_occ_profile
      c hcan T.root child r i j hrootC hchildC hchildRoot
      hrootFn hrootBranch hchildFn hchildDeg hchildL hchildR
      hshapeWire hBX hTfull
  by_cases hri : r = i
  · exact repeated_leaf_case_false
      c hcan T.root child r i j
      hrootC hchildC hchildRoot hr hi hj hij
      hrootFn hchildFn hchildL hchildR hshapeWire
      (Or.inl hri) hTfull hsem hprofile.1 hprofile.2.1
  · by_cases hrj : r = j
    · exact repeated_leaf_case_false
        c hcan T.root child r i j
        hrootC hchildC hchildRoot hr hi hj hij
        hrootFn hchildFn hchildL hchildR hshapeWire
        (Or.inr hrj) hTfull hsem hprofile.1 hprofile.2.1
    · exact distinct_leaf_case_false
        c hcan T hlen hd1
        T.root child r i j rfl
        hrootC hchildC hchildRoot hr hi hj hij
        hrootFn hrootBranch hchildFn hchildDeg hchildL hchildR
        hshape hri hrj hTfull hsem

end L4R4ThreeLeafD1Two
