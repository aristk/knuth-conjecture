import KnuthConjecture.Small.L4R4TwoInputGate
import KnuthConjecture.Small.L4R4TwoLeafEscapeProgress

set_option autoImplicit false
namespace L4R4TwoLeafFirstRootEscape
open L4Canonical
open L4Parity
open L4R4PrimaryTree
open L4R4PrimaryExtractionProgress
open L4R4TwoLeafEscapeProgress
open L4ActualGraphCounts
open L4R1Extraction
open L4R1Counting
open L4R1GoodCollision
open R1Star
open L4FormulaUnrollBridge
open L4R4ConeANDSemanticEscape

private theorem d1_le_two_of_two_degree_two
    (c : Circuit) {i j : Nat}
    (hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (hdi : inpOutDeg c i = 2)
    (hdj : inpOutDeg c j = 2) :
    d1 c ≤ 2 := by
  have hiCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hjCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  by_cases h0 : inpOutDeg c 0 = 1
  all_goals by_cases h1 : inpOutDeg c 1 = 1
  all_goals by_cases h2 : inpOutDeg c 2 = 1
  all_goals by_cases h3 : inpOutDeg c 3 = 1
  all_goals
    rcases hiCases with rfl | rfl | rfl | rfl <;>
      rcases hjCases with rfl | rfl | rfl | rfl <;>
      simp_all [L4R1Complete.d1_flag_formula]

theorem d1_eq_two_has_two_inputs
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

private theorem private_xor_path_to_input_eq
    {c : Circuit} {u v : Nat}
    (P : PrivateXorPath c u (.inp v)) :
    u = v := by
  cases P
  rfl

/-- Both direct leaves cannot be escaping inputs. Thus the certified
    two-leaf root has exactly one degree-one leaf and one degree-two leaf. -/
theorem certified_two_leaf_root_not_both_escaping
    (c : Circuit)
    (hcan : Canonical40 c)
    (root : Nat) (bias : Bool) (i j : Nat)
    (hroot : root + 1 < c.length)
    (hfn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hdeg : gateOutDeg c root = 2)
    (hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (hleft : (c.getD root GATE_DEFAULT).lhs = .inp i)
    (hright : (c.getD root GATE_DEFAULT).rhs = .inp j) :
    ¬ (inpOutDeg c i = 2 ∧ inpOutDeg c j = 2) := by
  intro hboth
  obtain ⟨hdi, hdj⟩ := hboth
  have hrootC : root < c.length := by omega
  let T : SelectedPrimaryParityTree c :=
    { root := root
      leaves := [i, j]
      tree := by
        have hL :
            PrimaryParityBranch c
              (c.getD root GATE_DEFAULT).lhs [i] := by
          rw [hleft]
          exact PrimaryParityBranch.leaf i hi
        have hR :
            PrimaryParityBranch c
              (c.getD root GATE_DEFAULT).rhs [j] := by
          rw [hright]
          exact PrimaryParityBranch.leaf j hj
        simpa using
          (PrimaryParityTree.root root hrootC bias hfn (by omega)
            hL hR) }
  have hBXpos : 1 ≤ BX c :=
    L4R4ThreeLeafEquality.selected_primary_tree_root_mem_BX c T
  have hd1le : d1 c ≤ 2 :=
    d1_le_two_of_two_degree_two c hi hj hij hdi hdj
  have hd1eq :=
    L4R4ThreeLeafDegreeOneBound.canonical40_d1_eq_BX_add_one c hcan
  have hBX : BX c = 1 := by omega
  have hd1 : d1 c = 2 := by omega
  obtain ⟨u, v, hu, hv, huv, hdu, hdv⟩ :=
    d1_eq_two_has_two_inputs c hd1
  have hmin : L4GraphReducedMinimal.LengthMinimalFor (MOD 3 0 4) c :=
    L4SixGateActualSlack.lengthMinimalFor_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain hgood | hgood :=
    L4R1Counting.two_degree_one_have_good
      0 (by omega) c hmin hu hv huv hdu hdv
  · obtain ⟨p, pBias, P, hp, hpfn, hpdeg⟩ := hgood
    have hpMem :=
      good_branch_mem_bxPositions c pBias P hp hpfn hpdeg
    have hrootMem : root ∈ bxPositions c := by
      have hfn' :
          ((c[root]?).getD GATE_DEFAULT).fn =
            GateFn.xorLike bias := by
        simpa only [List.getD_eq_getElem?_getD] using hfn
      unfold bxPositions
      apply List.mem_filter.2
      refine ⟨List.mem_range.2 hrootC, ?_⟩
      simp [L4Parity.isXorGateB, hfn', hdeg]
    have hlen : (bxPositions c).length = 1 := by
      rw [bxPositions_length]
      exact hBX
    have hpr : p = root :=
      R1Star.mem_unique_of_length_one
        (bxPositions c) hlen hpMem hrootMem
    subst p
    rcases P.carrier_operand with hcar | hcar
    · rw [hleft] at hcar
      have hpath := P.carrier_path
      rw [← hcar] at hpath
      have huEq : u = i := by
        exact private_xor_path_to_input_eq hpath
      rw [huEq, hdi] at hdu
      omega
    · rw [hright] at hcar
      have hpath := P.carrier_path
      rw [← hcar] at hpath
      have huEq : u = j := by
        exact private_xor_path_to_input_eq hpath
      rw [huEq, hdj] at hdu
      omega
  · obtain ⟨p, pBias, P, hp, hpfn, hpdeg⟩ := hgood
    have hpMem :=
      good_branch_mem_bxPositions c pBias P hp hpfn hpdeg
    have hrootMem : root ∈ bxPositions c := by
      have hfn' :
          ((c[root]?).getD GATE_DEFAULT).fn =
            GateFn.xorLike bias := by
        simpa only [List.getD_eq_getElem?_getD] using hfn
      unfold bxPositions
      apply List.mem_filter.2
      refine ⟨List.mem_range.2 hrootC, ?_⟩
      simp [L4Parity.isXorGateB, hfn', hdeg]
    have hlen : (bxPositions c).length = 1 := by
      rw [bxPositions_length]
      exact hBX
    have hpr : p = root :=
      R1Star.mem_unique_of_length_one
        (bxPositions c) hlen hpMem hrootMem
    subst p
    rcases P.carrier_operand with hcar | hcar
    · rw [hleft] at hcar
      have hpath := P.carrier_path
      rw [← hcar] at hpath
      have hvEq : v = i := by
        exact private_xor_path_to_input_eq hpath
      rw [hvEq, hdi] at hdv
      omega
    · rw [hright] at hcar
      have hpath := P.carrier_path
      rw [← hcar] at hpath
      have hvEq : v = j := by
        exact private_xor_path_to_input_eq hpath
      rw [hvEq, hdj] at hdv
      omega

private theorem retained_root_mem_bxPositions
    (c : Circuit) {root : Nat} {bias : Bool}
    (hroot : root < c.length)
    (hfn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hdeg : gateOutDeg c root = 2) :
    root ∈ bxPositions c := by
  have hfn' :
      ((c[root]?).getD GATE_DEFAULT).fn = GateFn.xorLike bias := by
    simpa only [List.getD_eq_getElem?_getD] using hfn
  unfold bxPositions
  apply List.mem_filter.2
  refine ⟨List.mem_range.2 hroot, ?_⟩
  simp [L4Parity.isXorGateB, hfn', hdeg]

private theorem degree_one_other_of_d1_three_and_degree_two_local
    (c : Circuit) (hd1 : d1 c = 3)
    {i j : Nat}
    (hi : i < 4) (hdi : inpOutDeg c i = 2)
    (hj : j < 4) (hji : j ≠ i) :
    inpOutDeg c j = 1 := by
  have hiCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hjCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hiCases with rfl | rfl | rfl | rfl <;>
    rcases hjCases with rfl | rfl | rfl | rfl <;>
    simp_all [L4R1Complete.d1_flag_formula]
  all_goals
    by_cases h0 : inpOutDeg c 0 = 1
    all_goals by_cases h1 : inpOutDeg c 1 = 1
    all_goals by_cases h2 : inpOutDeg c 2 = 1
    all_goals by_cases h3 : inpOutDeg c 3 = 1
    all_goals simp_all

private theorem other_member_of_nodup_length_two
    {α : Type} (xs : List α) (a : α)
    (hlen : xs.length = 2)
    (hnodup : xs.Nodup)
    (ha : a ∈ xs) :
    ∃ b : α, b ∈ xs ∧ b ≠ a := by
  cases xs with
  | nil =>
      simp at hlen
  | cons x xs =>
      cases xs with
      | nil =>
          simp at hlen
      | cons y ys =>
          cases ys with
          | nil =>
              have hxy : x ≠ y := by
                intro heq
                subst y
                simp at hnodup
              have hacases : a = x ∨ a = y := by
                simpa using ha
              rcases hacases with hax | hay
              · refine ⟨y, by simp, ?_⟩
                intro hya
                exact hxy (hax.symm.trans hya.symm)
              · refine ⟨x, by simp, ?_⟩
                intro hxa
                exact hxy (hxa.trans hay)
          | cons z zs =>
              simp at hlen

/-- An input with exactly two actual readers has a reader other than any
specified reader. The conclusion refers to gates in `c` itself, so it
preserves the selected-root provenance. -/
theorem second_actual_reader_of_degree_two
    (c : Circuit) (u root : Nat)
    (hdegree : inpOutDeg c u = 2)
    (hroot : root < c.length)
    (hrootReads : refsInpB (c.getD root GATE_DEFAULT) u = true) :
    ∃ s : Nat,
      s < c.length ∧ s ≠ root ∧
      ((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
       (c.getD s GATE_DEFAULT).rhs = Wire.inp u) := by
  let readers :=
    (List.range c.length).filter
      (fun k => refsInpB (c.getD k GATE_DEFAULT) u)
  have hlen : readers.length = 2 := by
    simpa only [readers, inpOutDeg] using hdegree
  have hnodup : readers.Nodup := by
    exact (List.nodup_range).filter _
  have hrootMem : root ∈ readers := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hroot, hrootReads⟩
  obtain ⟨s, hsMem, hsNe⟩ :=
    other_member_of_nodup_length_two readers root hlen hnodup hrootMem
  have hs := List.mem_filter.mp hsMem
  have hsShape :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u := by
    simpa only [refsInpB, Bool.or_eq_true, beq_iff_eq] using hs.2
  exact ⟨s, List.mem_range.mp hs.1, hsNe, hsShape⟩

private theorem mem_pair_exhaustive
    {α : Type} (xs : List α) (a b x : α)
    (hlen : xs.length = 2) (hnodup : xs.Nodup)
    (hab : a ≠ b) (ha : a ∈ xs) (hb : b ∈ xs) (hx : x ∈ xs) :
    x = a ∨ x = b := by
  cases xs with
  | nil => simp at hlen
  | cons y ys =>
    cases ys with
    | nil => simp at hlen
    | cons z zs =>
      cases zs with
      | nil =>
        have hyz : y ≠ z := by
          intro heq
          subst z
          simp at hnodup
        have hayz : a = y ∨ a = z := by simpa using ha
        have hbyz : b = y ∨ b = z := by simpa using hb
        have hxyz : x = y ∨ x = z := by simpa using hx
        rcases hayz with hay | haz <;>
          rcases hbyz with hby | hbz
        · exact False.elim (hab (hay.trans hby.symm))
        · subst a
          subst b
          rcases hxyz with hxy | hxz
          · exact Or.inl hxy
          · exact Or.inr hxz
        · subst a
          subst b
          rcases hxyz with hxy | hxz
          · exact Or.inr hxy
          · exact Or.inl hxz
        · exact False.elim (hab (haz.trans hbz.symm))
      | cons w ws => simp at hlen

/-- A degree-two primary input has exactly the two supplied readers.
This is the list-level fact needed to control whether an AND reader's
earlier gate operand can itself read the same primary input. -/
theorem degree_two_readers_exhausted
    (c : Circuit) (u root s t : Nat)
    (hdegree : inpOutDeg c u = 2)
    (hroot : root < c.length)
    (hrootReads : refsInpB (c.getD root GATE_DEFAULT) u = true)
    (hs : s < c.length)
    (hsNeRoot : root ≠ s)
    (hsReads : refsInpB (c.getD s GATE_DEFAULT) u = true)
    (ht : t < c.length)
    (htReads : refsInpB (c.getD t GATE_DEFAULT) u = true) :
    t = root ∨ t = s := by
  let readers :=
    (List.range c.length).filter
      (fun k => refsInpB (c.getD k GATE_DEFAULT) u)
  have hlen : readers.length = 2 := by
    simpa only [readers, inpOutDeg] using hdegree
  have hnodup : readers.Nodup := by
    exact (List.nodup_range).filter _
  have hrootMem : root ∈ readers := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hroot, hrootReads⟩
  have hsMem : s ∈ readers := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hs, hsReads⟩
  have htMem : t ∈ readers := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr ht, htReads⟩
  exact
    mem_pair_exhaustive readers root s t hlen hnodup
      hsNeRoot hrootMem hsMem htMem

/-- Classify the actual second reader of an escaping primary input.

If it is XOR, then its output is private whenever it precedes the selected
first branching root. If it is AND, `NoInputAND` and valid-source constraints
force its other operand to be an earlier gate. The statement retains the
actual gate index and operand orientation for downstream semantic arguments. -/
theorem second_reader_xor_or_mixed_and
    (c : Circuit) (hcan : Canonical40 c) (hno : NoInputAND c)
    (u root : Nat)
    (hdegree : inpOutDeg c u = 2)
    (hroot : root < c.length)
    (hrootReads : refsInpB (c.getD root GATE_DEFAULT) u = true)
    (hfirst :
      ∀ k : Nat, ∀ a : Bool, k < root →
        (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
        gateOutDeg c k = 1) :
    ∃ s : Nat,
      s < c.length ∧ s ≠ root ∧
      ((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
       (c.getD s GATE_DEFAULT).rhs = Wire.inp u) ∧
      ((∃ bias : Bool,
          (c.getD s GATE_DEFAULT).fn = GateFn.xorLike bias ∧
          (s < root → gateOutDeg c s = 1)) ∨
       ∃ a b cc : Bool, ∃ p : Nat,
          (c.getD s GATE_DEFAULT).fn = GateFn.andLike a b cc ∧
          p < s ∧
          (((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∧
            (c.getD s GATE_DEFAULT).rhs = Wire.gate p) ∨
           ((c.getD s GATE_DEFAULT).rhs = Wire.inp u ∧
            (c.getD s GATE_DEFAULT).lhs = Wire.gate p)) ∧
          (p = root ∨
            refsInpB (c.getD p GATE_DEFAULT) u = false)) := by
  obtain ⟨s, hs, hsr, hshape⟩ :=
    second_actual_reader_of_degree_two
      c u root hdegree hroot hrootReads
  have hwf : WFFrom 0 c := hcan.1.1
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨hLsrc, hRsrc, _⟩ :=
    graphReduced4_sources_valid_distinct c hwf hred hs
  have hshapeOut :
      ((c[s]?.getD GATE_DEFAULT).lhs = Wire.inp u ∨
       (c[s]?.getD GATE_DEFAULT).rhs = Wire.inp u) := by
    simpa only [List.getD_eq_getElem?_getD] using hshape
  have hsReads : refsInpB (c.getD s GATE_DEFAULT) u = true := by
    simpa only [refsInpB, Bool.or_eq_true, beq_iff_eq] using hshape
  cases hfn : (c.getD s GATE_DEFAULT).fn with
  | xorLike bias =>
      refine ⟨s, hs, hsr, hshapeOut, Or.inl ⟨bias, hfn, ?_⟩⟩
      intro hsrRoot
      exact hfirst s bias hsrRoot hfn
  | andLike a b cc =>
      have hnotInput :
          isInputANDGateB (c.getD s GATE_DEFAULT) = false :=
        no_input_and_at c hno s hs
      rcases hshape with hLeft | hRight
      · rcases source4Before_shape s _ hRsrc with
          ⟨v, hv, hRightInput⟩ | ⟨p, hp, hRightGate⟩
        · have hbad :
              isInputANDGateB (c.getD s GATE_DEFAULT) = true := by
            unfold isInputANDGateB
            rw [hfn, hLeft, hRightInput]
          rw [hbad] at hnotInput
          cases hnotInput
        · have hLeft' :
              (c[s]?.getD GATE_DEFAULT).lhs = Wire.inp u := by
            simpa only [List.getD_eq_getElem?_getD] using hLeft
          refine ⟨s, hs, hsr, Or.inl hLeft',
              Or.inr ⟨a, b, cc, p, hfn, hp, ?_, ?_⟩⟩
          · exact Or.inl ⟨hLeft, hRightGate⟩
          · by_cases hpReads : refsInpB (c.getD p GATE_DEFAULT) u = true
            · have hpBound : p < c.length := by omega
              have hpIsRoot :=
                degree_two_readers_exhausted
                  c u root s p hdegree hroot hrootReads
                  hs hsr.symm hsReads hpBound hpReads
              rcases hpIsRoot with hpRoot | hpSecond
              · exact Or.inl hpRoot
              · subst p
                omega
            · have hpFalse : refsInpB (c.getD p GATE_DEFAULT) u = false := by
                cases hv : refsInpB (c.getD p GATE_DEFAULT) u <;> simp_all
              exact Or.inr hpFalse
      · rcases source4Before_shape s _ hLsrc with
          ⟨v, hv, hLeftInput⟩ | ⟨p, hp, hLeftGate⟩
        · have hbad :
              isInputANDGateB (c.getD s GATE_DEFAULT) = true := by
            unfold isInputANDGateB
            rw [hfn, hLeftInput, hRight]
          rw [hbad] at hnotInput
          cases hnotInput
        · have hRight' :
              (c[s]?.getD GATE_DEFAULT).rhs = Wire.inp u := by
            simpa only [List.getD_eq_getElem?_getD] using hRight
          refine ⟨s, hs, hsr, Or.inr hRight',
              Or.inr ⟨a, b, cc, p, hfn, hp, ?_, ?_⟩⟩
          · exact Or.inr ⟨hRight, hLeftGate⟩
          · by_cases hpReads : refsInpB (c.getD p GATE_DEFAULT) u = true
            · have hpBound : p < c.length := by omega
              have hpIsRoot :=
                degree_two_readers_exhausted
                  c u root s p hdegree hroot hrootReads
                  hs hsr.symm hsReads hpBound hpReads
              rcases hpIsRoot with hpRoot | hpSecond
              · exact Or.inl hpRoot
              · subst p
                omega
            · have hpFalse : refsInpB (c.getD p GATE_DEFAULT) u = false := by
                cases hv : refsInpB (c.getD p GATE_DEFAULT) u <;> simp_all
              exact Or.inr hpFalse

private theorem no_input_and_forbids_primary_primary_and_for_second_reader
    (c : Circuit) (hnoAnd : NoInputAND c)
    {p i j : Nat} {a b cc : Bool}
    (hp : p < c.length)
    (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hL : (c.getD p GATE_DEFAULT).lhs = Wire.inp i)
    (hR : (c.getD p GATE_DEFAULT).rhs = Wire.inp j) :
    False := by
  have hno := no_input_and_at c hnoAnd p hp
  have hbad : isInputANDGateB (c.getD p GATE_DEFAULT) = true := by
    unfold isInputANDGateB
    rw [hfn, hL, hR]
  rw [hbad] at hno
  cases hno

private theorem and_second_reader_ne_zero
    (c : Circuit) (hcan : Canonical40 c)
    (hnoAnd : NoInputAND c)
    {s : Nat} {a b cc : Bool}
    (hs : s < c.length)
    (hfn : (c.getD s GATE_DEFAULT).fn = GateFn.andLike a b cc) :
    s ≠ 0 := by
  intro hs0
  subst s
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨i, j, _hi, _hj, _hij, hL, hR⟩ :=
    L4R4TwoInputGate.gate_zero_reads_two_inputs
      c hcan.1.1 hred (by omega)
  exact
    no_input_and_forbids_primary_primary_and_for_second_reader
      c hnoAnd (by omega) hfn hL hR

private theorem canonical40_internal_gate_degree_one_or_two_for_second_reader
    (c : Circuit) (hcan : Canonical40 c)
    {p : Nat} (hpInternal : p + 1 < c.length) :
    gateOutDeg c p = 1 ∨ gateOutDeg c p = 2 := by
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hpos : 0 < gateOutDeg c p := hred.gates_live p hpInternal
  have hzero :=
    L4SixGateActualSlack.canonical40_actual_zero_slack c hcan
  have hle : gateOutDeg c p ≤ 2 :=
    L4SixGateActualSlack.gateOutDeg_le_two_of_QActual_zero
      4 c hzero.2.1 (by omega)
  omega

private theorem canonical40_branching_gate_is_xor_for_second_reader
    (c : Circuit) (hcan : Canonical40 c)
    {g : Nat} (hg : g < c.length)
    (hdeg : gateOutDeg c g = 2) :
    ∃ bias : Bool,
      (c.getD g GATE_DEFAULT).fn = GateFn.xorLike bias := by
  have hBA : L4ActualGraphCounts.BAActual c = 0 :=
    (L4SixGateActualSlack.canonical40_actual_zero_slack c hcan).1
  cases hfn : (c.getD g GATE_DEFAULT).fn with
  | xorLike bias => exact ⟨bias, rfl⟩
  | andLike a b cc =>
      have hlt : gateOutDeg c g < 2 :=
        L4SixGateActualSlack.BAActual_zero_forbids_branching_and
          c hBA hg hfn
      omega

private theorem and_second_reader_other_operand_is_gate
    (c : Circuit) (hcan : Canonical40 c)
    (hnoAnd : NoInputAND c)
    {u s : Nat} {a b cc : Bool}
    (hs : s < c.length)
    (hfn : (c.getD s GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hread :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u) :
    ∃ g : Nat,
      g < s ∧
      (((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∧
        (c.getD s GATE_DEFAULT).rhs = Wire.gate g) ∨
       ((c.getD s GATE_DEFAULT).rhs = Wire.inp u ∧
        (c.getD s GATE_DEFAULT).lhs = Wire.gate g)) := by
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨hsrcL, hsrcR, _hne⟩ :=
    L4FormulaUnrollBridge.graphReduced4_sources_valid_distinct
      c hcan.1.1 hred hs
  rcases hread with hL | hR
  · rcases no_input_and_has_gate_operand c hnoAnd s hs
        ⟨a, b, cc, hfn⟩ hsrcL hsrcR with
      ⟨p, hp, hLp⟩ | ⟨p, hp, hRp⟩
    · rw [hL] at hLp
      cases hLp
    · exact ⟨p, hp, Or.inl ⟨hL, hRp⟩⟩
  · rcases no_input_and_has_gate_operand c hnoAnd s hs
        ⟨a, b, cc, hfn⟩ hsrcL hsrcR with
      ⟨p, hp, hLp⟩ | ⟨p, hp, hRp⟩
    · exact ⟨p, hp, Or.inr ⟨hR, hLp⟩⟩
    · rw [hR] at hRp
      cases hRp

/-- The other gate feeding a mixed AND second reader is private or a
branching XOR. -/
private theorem and_second_reader_other_source_split
    (c : Circuit) (hcan : Canonical40 c)
    (hnoAnd : NoInputAND c)
    {u s : Nat} {a b cc : Bool}
    (hs : s < c.length)
    (hfn : (c.getD s GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hread :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u) :
    ∃ g : Nat,
      g < s ∧
      (((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∧
        (c.getD s GATE_DEFAULT).rhs = Wire.gate g) ∨
       ((c.getD s GATE_DEFAULT).rhs = Wire.inp u ∧
        (c.getD s GATE_DEFAULT).lhs = Wire.gate g)) ∧
      (gateOutDeg c g = 1 ∨
       (gateOutDeg c g = 2 ∧
        ∃ bias : Bool,
          (c.getD g GATE_DEFAULT).fn = GateFn.xorLike bias)) := by
  obtain ⟨g, hgs, hshape⟩ :=
    and_second_reader_other_operand_is_gate
      c hcan hnoAnd hs hfn hread
  have hgInternal : g + 1 < c.length := by omega
  have hgC : g < c.length := by omega
  rcases canonical40_internal_gate_degree_one_or_two_for_second_reader
      c hcan hgInternal with hg1 | hg2
  · exact ⟨g, hgs, hshape, Or.inl hg1⟩
  · obtain ⟨bias, hgfn⟩ :=
      canonical40_branching_gate_is_xor_for_second_reader
        c hcan hgC hg2
    exact ⟨g, hgs, hshape, Or.inr ⟨hg2, bias, hgfn⟩⟩

/-- A positive-index first root and a mixed AND second reader force the
branching-XOR count down to one. -/
theorem and_second_reader_root_pos_forces_BX_one
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c)
    {root u s : Nat} {bias a b cc : Bool}
    (hroot : root + 1 < c.length) (hrootPos : 0 < root)
    (hrootFn :
      (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hu : u < 4) (huDeg : inpOutDeg c u = 2)
    (hrootReadsU :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp u)
    (hs : s < c.length) (hsNeRoot : s ≠ root)
    (hsReadsU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u)
    (hsFn :
      (c.getD s GATE_DEFAULT).fn = GateFn.andLike a b cc) :
    BX c = 1 := by
  have hrootC : root < c.length := by omega
  have hsNeZero := and_second_reader_ne_zero c hcan hnoAnd hs hsFn
  have hrootNeZero : root ≠ 0 := by omega
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨i0, j0, hi0, hj0, hij0, h0L, h0R⟩ :=
    L4R4TwoInputGate.gate_zero_reads_two_inputs
      c hcan.1.1 hred (by omega)
  have h0notU :
      ¬ ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp u ∨
         (c.getD 0 GATE_DEFAULT).rhs = Wire.inp u) := by
    intro h0ReadsU
    have hreaders :=
      degree_two_readers_exhausted
        c u root s 0 huDeg hrootC
        (R1Star.refsInpB_true_of_reads _ _ hrootReadsU)
        hs hsNeRoot.symm
        (R1Star.refsInpB_true_of_reads _ _ hsReadsU)
        (by omega) (R1Star.refsInpB_true_of_reads _ _ h0ReadsU)
    rcases hreaders with h0r | h0s
    · exact hrootNeZero h0r.symm
    · exact hsNeZero h0s.symm
  have hi0neU : i0 ≠ u := by
    intro hiu
    apply h0notU
    left
    simpa [hiu] using h0L
  have hj0neU : j0 ≠ u := by
    intro hju
    apply h0notU
    right
    simpa [hju] using h0R
  have hrootMem : root ∈ bxPositions c :=
    retained_root_mem_bxPositions c hrootC hrootFn hrootDeg
  have hBXpos : 1 ≤ BX c := by
    have hlenPos : 0 < (bxPositions c).length :=
      List.length_pos_of_mem hrootMem
    rw [bxPositions_length] at hlenPos
    omega
  have hBXle : BX c ≤ 2 :=
    L4R4TwoInputGate.canonical40_BX_le_two c hcan
  by_cases hBX1 : BX c = 1
  · exact hBX1
  · have hBX2 : BX c = 2 := by omega
    have hd1Eq :=
      L4R4ThreeLeafDegreeOneBound.canonical40_d1_eq_BX_add_one c hcan
    have hd1 : d1 c = 3 := by omega
    have hi0Deg : inpOutDeg c i0 = 1 :=
      degree_one_other_of_d1_three_and_degree_two_local
        c hd1 hu huDeg hi0 hi0neU
    have hj0Deg : inpOutDeg c j0 = 1 :=
      degree_one_other_of_d1_three_and_degree_two_local
        c hd1 hu huDeg hj0 hj0neU
    have hmin : L4GraphReducedMinimal.LengthMinimalFor
        (MOD 3 0 4) c :=
      L4SixGateActualSlack.lengthMinimalFor_of_sixGateMOD3_4
        0 (by omega) c hcan.1
    exact False.elim
      (L4R4TwoInputGate.two_input_gate_degree_one_impossible
        c hmin 0 i0 j0 (by omega) hi0 hj0 hij0
        (Or.inl h0L) (Or.inr h0R) hi0Deg hj0Deg)

/-- Under the same positive-root mixed-AND hypotheses, the earlier gate
operand of the AND is private or is exactly the retained root. -/
theorem and_second_reader_root_pos_other_source_private_or_root
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c)
    {root u s : Nat} {bias a b cc : Bool}
    (hroot : root + 1 < c.length) (hrootPos : 0 < root)
    (hrootFn :
      (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hu : u < 4) (huDeg : inpOutDeg c u = 2)
    (hrootReadsU :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp u)
    (hs : s < c.length) (hsNeRoot : s ≠ root)
    (hsReadsU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u)
    (hsFn :
      (c.getD s GATE_DEFAULT).fn = GateFn.andLike a b cc) :
    ∃ g : Nat,
      g < s ∧
      (((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∧
        (c.getD s GATE_DEFAULT).rhs = Wire.gate g) ∨
       ((c.getD s GATE_DEFAULT).rhs = Wire.inp u ∧
        (c.getD s GATE_DEFAULT).lhs = Wire.gate g)) ∧
      (gateOutDeg c g = 1 ∨ g = root) := by
  obtain ⟨g, hgs, hshape, hgSplit⟩ :=
    and_second_reader_other_source_split
      c hcan hnoAnd hs hsFn hsReadsU
  refine ⟨g, hgs, hshape, ?_⟩
  rcases hgSplit with hg1 | hg2
  · exact Or.inl hg1
  · right
    obtain ⟨hgDeg, gbias, hgFn⟩ := hg2
    have hBX1 :=
      and_second_reader_root_pos_forces_BX_one
        c hcan hnoAnd hroot hrootPos hrootFn hrootDeg
        hu huDeg hrootReadsU hs hsNeRoot hsReadsU hsFn
    have hrootC : root < c.length := by omega
    have hgC : g < c.length := by omega
    have hrootMem : root ∈ bxPositions c :=
      retained_root_mem_bxPositions c hrootC hrootFn hrootDeg
    have hgMem : g ∈ bxPositions c :=
      retained_root_mem_bxPositions c hgC hgFn hgDeg
    have hlen : (bxPositions c).length = 1 := by
      rw [bxPositions_length]
      exact hBX1
    exact
      R1Star.mem_unique_of_length_one
        (bxPositions c) hlen hgMem hrootMem

end L4R4TwoLeafFirstRootEscape
