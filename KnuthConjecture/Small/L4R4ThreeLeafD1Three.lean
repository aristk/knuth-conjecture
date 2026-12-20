import KnuthConjecture.Small.L4R4ThreeLeafShape
import KnuthConjecture.Small.L4R4ThreeLeafXcountExact

set_option autoImplicit false
namespace L4R4ThreeLeafD1Three
open L4Canonical
open L4Parity
open L4R4PrimaryTree
open L4R4ThreeLeafXcountExact
open L4R4ThreeLeafShape
open L4R4ThreeLeafDegreeOneBound
open L4R1Extraction
open L4R1Counting
open L4GraphReducedMinimal
open L4FormulaUnrollBridge
open R1Star

private theorem primary_branch_length_one_shape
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

private theorem primary_branch_mem_of_private_path
    {c : Circuit} {w : Wire} {leaves : List Nat} {i : Nat}
    (h : PrimaryParityBranch c w leaves)
    (hpath : PrivateXorPath c i w) :
    i ∈ leaves := by
  induction h with
  | leaf j hj =>
      cases hpath
      simp
  | node k hk bias hfn hprivate hL hR ihL ihR =>
      cases hpath with
      | gate_l p b hfn' hprivate' hpath =>
          exact List.mem_append.mpr (Or.inl (ihL hpath))
      | gate_r p b hfn' hprivate' hpath =>
          exact List.mem_append.mpr (Or.inr (ihR hpath))

private theorem filter_not_length_sum
    {α : Type} (p : α → Bool) :
    ∀ xs : List α,
      (xs.filter p).length +
        (xs.filter (fun x => !(p x))).length = xs.length := by
  intro xs
  induction xs with
  | nil =>
      rfl
  | cons a xs ih =>
      cases hpa : p a <;> simp [hpa] <;> omega

private theorem filter_length_le_one_of_three_false
    {α : Type} (p : α → Bool) (xs : List α)
    {a b d : α}
    (hlen : xs.length = 4)
    (ha : a ∈ xs) (hb : b ∈ xs) (hd : d ∈ xs)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hpa : p a = false) (hpb : p b = false) (hpd : p d = false) :
    (xs.filter p).length ≤ 1 := by
  have ha' : a ∈ xs.filter (fun x => !(p x)) := by
    apply List.mem_filter.mpr
    exact ⟨ha, by simp [hpa]⟩
  have hb' : b ∈ xs.filter (fun x => !(p x)) := by
    apply List.mem_filter.mpr
    exact ⟨hb, by simp [hpb]⟩
  have hd' : d ∈ xs.filter (fun x => !(p x)) := by
    apply List.mem_filter.mpr
    exact ⟨hd, by simp [hpd]⟩
  have hthree :
      3 ≤ (xs.filter (fun x => !(p x))).length :=
    L4R1Counting.list_length_ge_three_of_mem_pairwise
      ha' hb' hd' hab had hbd
  have hpart := filter_not_length_sum p xs
  omega

private theorem mem_eq_one_of_two_of_length_two
    {α : Type} (xs : List α) {a b x : α}
    (hlen : xs.length = 2)
    (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≠ b)
    (hx : x ∈ xs) :
    x = a ∨ x = b := by
  cases xs with
  | nil =>
      simp at hlen
  | cons u us =>
      cases us with
      | nil =>
          simp at hlen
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
          | cons z zs =>
              simp at hlen

private theorem any_true_has_member
    {α : Type} (f : α → Bool) :
    ∀ xs : List α, xs.any f = true →
      ∃ x : α, x ∈ xs ∧ f x = true := by
  intro xs
  induction xs with
  | nil =>
      intro h
      simp at h
  | cons a xs ih =>
      intro h
      cases hfa : f a with
      | false =>
          have ht : xs.any f = true := by
            simpa [List.any, hfa] using h
          obtain ⟨x, hx, hfx⟩ := ih ht
          exact ⟨x, by simp [hx], hfx⟩
      | true =>
          exact ⟨a, by simp, hfa⟩

private theorem nonlinear_consumer_witness_of_true
    (c : Circuit) (i : Nat)
    (h : inputHasNonlinearConsumerB c i = true) :
    ∃ q : Nat,
      q < c.length ∧
      L4Parity.isAndGateB (c.getD q GATE_DEFAULT) = true ∧
      ((c.getD q GATE_DEFAULT).lhs = .inp i ∨
       (c.getD q GATE_DEFAULT).rhs = .inp i) := by
  unfold inputHasNonlinearConsumerB at h
  obtain ⟨q, hqmem, hflag⟩ :=
    any_true_has_member
      (fun k =>
        let gd := c.getD k GATE_DEFAULT
        L4Parity.isAndGateB gd && gateReadsInputB gd i)
      (List.range c.length) h
  have hq : q < c.length := List.mem_range.mp hqmem
  rw [Bool.and_eq_true] at hflag
  have hflag' :
      L4Parity.isAndGateB (c.getD q GATE_DEFAULT) = true ∧
      gateReadsInputB (c.getD q GATE_DEFAULT) i = true := by
    simpa only [List.getD_eq_getElem?_getD] using hflag
  have hand : L4Parity.isAndGateB (c.getD q GATE_DEFAULT) = true := by
    exact hflag'.1
  have hreadB : gateReadsInputB (c.getD q GATE_DEFAULT) i = true := by
    exact hflag'.2
  have href :
      refsInpB (c.getD q GATE_DEFAULT) i = true := by
    rw [← L4SixGateActualSlack.gateReadsInputB_eq_refsInpB]
    exact hreadB
  have hread :
      (c.getD q GATE_DEFAULT).lhs = .inp i ∨
      (c.getD q GATE_DEFAULT).rhs = .inp i := by
    simpa [refsInpB] using href
  exact ⟨q, hq, hand, hread⟩

/-- A gate whose table is `xorLike` is never `isAndGateB`. Shared shape of
    the three `hand`/`hx` contradictions below. -/
private theorem and_false_of_xorLike_reader
    (c : Circuit) {q : Nat} {bias : Bool}
    (hfn : (c.getD q GATE_DEFAULT).fn = GateFn.xorLike bias) :
    L4Parity.isAndGateB (c.getD q GATE_DEFAULT) = false := by
  have hfn' : ((c[q]?).getD GATE_DEFAULT).fn = GateFn.xorLike bias := by
    simpa only [List.getD_eq_getElem?_getD] using hfn
  have hx' : L4Parity.isAndGateB ((c[q]?).getD GATE_DEFAULT) = false := by
    simp [L4Parity.isAndGateB, hfn']
  simpa only [List.getD_eq_getElem?_getD] using hx'

private theorem no_direct_and_of_degree_one_xor_reader
    (c : Circuit) {i r : Nat}
    (hdeg : inpOutDeg c i = 1)
    (hrC : r < c.length)
    (hread :
      (c.getD r GATE_DEFAULT).lhs = .inp i ∨
      (c.getD r GATE_DEFAULT).rhs = .inp i)
    {bias : Bool}
    (hfn : (c.getD r GATE_DEFAULT).fn = GateFn.xorLike bias) :
    inputHasNonlinearConsumerB c i = false := by
  cases hnl : inputHasNonlinearConsumerB c i with
  | false => rfl
  | true =>
      obtain ⟨q, hqC, hand, hqread⟩ :=
        nonlinear_consumer_witness_of_true c i hnl
      have hqr : q = r :=
        R1Star.inp_reader_unique_of_outDeg_one
          c i q r hdeg hqC hrC hqread hread
      subst q
      rw [and_false_of_xorLike_reader c hfn] at hand
      cases hand

private theorem no_direct_and_of_degree_two_two_xor_readers
    (c : Circuit) {i r s : Nat}
    (hdeg : inpOutDeg c i = 2)
    (hrC : r < c.length) (hsC : s < c.length)
    (hrs : r ≠ s)
    (hrread :
      (c.getD r GATE_DEFAULT).lhs = .inp i ∨
      (c.getD r GATE_DEFAULT).rhs = .inp i)
    (hsread :
      (c.getD s GATE_DEFAULT).lhs = .inp i ∨
      (c.getD s GATE_DEFAULT).rhs = .inp i)
    {br bs : Bool}
    (hfnr : (c.getD r GATE_DEFAULT).fn = GateFn.xorLike br)
    (hfns : (c.getD s GATE_DEFAULT).fn = GateFn.xorLike bs) :
    inputHasNonlinearConsumerB c i = false := by
  have hlen : (consumersOfInp c i).length = 2 := by
    simpa [consumersOfInp, inpOutDeg] using hdeg
  have hrmem : r ∈ consumersOfInp c i :=
    (R1Star.mem_consumersOfInp_iff c i r).2
      ⟨hrC, R1Star.refsInpB_true_of_reads _ _ hrread⟩
  have hsmem : s ∈ consumersOfInp c i :=
    (R1Star.mem_consumersOfInp_iff c i s).2
      ⟨hsC, R1Star.refsInpB_true_of_reads _ _ hsread⟩
  cases hnl : inputHasNonlinearConsumerB c i with
  | false => rfl
  | true =>
      obtain ⟨q, hqC, hand, hqread⟩ :=
        nonlinear_consumer_witness_of_true c i hnl
      have hqmem : q ∈ consumersOfInp c i :=
        (R1Star.mem_consumersOfInp_iff c i q).2
          ⟨hqC, R1Star.refsInpB_true_of_reads _ _ hqread⟩
      have hqrs : q = r ∨ q = s :=
        mem_eq_one_of_two_of_length_two
          (consumersOfInp c i) hlen hrmem hsmem hrs hqmem
      rcases hqrs with hqr | hqs
      · subst q
        rw [and_false_of_xorLike_reader c hfnr] at hand
        cases hand
      · subst q
        rw [and_false_of_xorLike_reader c hfns] at hand
        cases hand

private theorem p_le_one_of_three_inputs_without_direct_and
    (c : Circuit) {a b d : Nat}
    (ha : a < 4) (hb : b < 4) (hd : d < 4)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hna : inputHasNonlinearConsumerB c a = false)
    (hnb : inputHasNonlinearConsumerB c b = false)
    (hnd : inputHasNonlinearConsumerB c d = false) :
    p c ≤ 1 := by
  have h :=
    filter_length_le_one_of_three_false
      (fun i => inputHasNonlinearConsumerB c i)
      (List.range 4)
      (by simp)
      (List.mem_range.mpr ha)
      (List.mem_range.mpr hb)
      (List.mem_range.mpr hd)
      hab had hbd hna hnb hnd
  simpa [L4Parity.p] using h

private theorem d1_eq_three_has_three_degree_one_inputs
    (c : Circuit) (hd1 : d1 c = 3) :
    ∃ i j k : Nat,
      i < 4 ∧ j < 4 ∧ k < 4 ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      inpOutDeg c i = 1 ∧
      inpOutDeg c j = 1 ∧
      inpOutDeg c k = 1 := by
  rw [L4R1Complete.d1_flag_formula] at hd1
  by_cases h0 : inpOutDeg c 0 = 1
  · by_cases h1 : inpOutDeg c 1 = 1
    · by_cases h2 : inpOutDeg c 2 = 1
      · exact ⟨0, 1, 2, by omega, by omega, by omega,
          by omega, by omega, by omega, h0, h1, h2⟩
      · have h3 : inpOutDeg c 3 = 1 := by
          apply Classical.byContradiction
          intro h3
          simp [h0, h1, h2, h3] at hd1
        exact ⟨0, 1, 3, by omega, by omega, by omega,
          by omega, by omega, by omega, h0, h1, h3⟩
    · by_cases h2 : inpOutDeg c 2 = 1
      · have h3 : inpOutDeg c 3 = 1 := by
          apply Classical.byContradiction
          intro h3
          simp [h0, h1, h2, h3] at hd1
        exact ⟨0, 2, 3, by omega, by omega, by omega,
          by omega, by omega, by omega, h0, h2, h3⟩
      · by_cases h3 : inpOutDeg c 3 = 1
        · simp [h0, h1, h2, h3] at hd1
        · simp [h0, h1, h2, h3] at hd1
  · by_cases h1 : inpOutDeg c 1 = 1
    · by_cases h2 : inpOutDeg c 2 = 1
      · have h3 : inpOutDeg c 3 = 1 := by
          apply Classical.byContradiction
          intro h3
          simp [h0, h1, h2, h3] at hd1
        exact ⟨1, 2, 3, by omega, by omega, by omega,
          by omega, by omega, by omega, h1, h2, h3⟩
      · by_cases h3 : inpOutDeg c 3 = 1
        · simp [h0, h1, h2, h3] at hd1
        · simp [h0, h1, h2, h3] at hd1
    · by_cases h2 : inpOutDeg c 2 = 1
      · by_cases h3 : inpOutDeg c 3 = 1
        · simp [h0, h1, h2, h3] at hd1
        · simp [h0, h1, h2, h3] at hd1
      · by_cases h3 : inpOutDeg c 3 = 1
        · simp [h0, h1, h2, h3] at hd1
        · simp [h0, h1, h2, h3] at hd1

private theorem degree_one_other_of_d1_three_and_degree_two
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
  all_goals apply Classical.byContradiction
  all_goals intro hjNot
  all_goals by_cases h0 : inpOutDeg c 0 = 1
  all_goals by_cases h1 : inpOutDeg c 1 = 1
  all_goals by_cases h2 : inpOutDeg c 2 = 1
  all_goals by_cases h3 : inpOutDeg c 3 = 1
  all_goals simp_all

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

private theorem xor_shape_of_isXorGateB_true
    (gd : GateDef)
    (h : L4Parity.isXorGateB gd = true) :
    ∃ bias : Bool, gd.fn = GateFn.xorLike bias := by
  cases hfn : gd.fn with
  | xorLike bias => exact ⟨bias, rfl⟩
  | andLike a b cc => simp [L4Parity.isXorGateB, hfn] at h

private theorem private_xor_eq_of_BX_two_Xcount_three
    (c : Circuit)
    (hBX : BX c = 2) (hX : Xcount c = 3)
    {child t : Nat}
    (hchildC : child < c.length)
    {childBias : Bool}
    (hchildFn :
      (c.getD child GATE_DEFAULT).fn = GateFn.xorLike childBias)
    (hchildDeg : gateOutDeg c child = 1)
    (htC : t < c.length)
    {tbias : Bool}
    (htFn : (c.getD t GATE_DEFAULT).fn = GateFn.xorLike tbias)
    (htDeg : gateOutDeg c t = 1) :
    t = child := by
  apply Classical.byContradiction
  intro hne
  have hbsNodup : (bxPositions c).Nodup := by
    unfold bxPositions
    exact List.nodup_range.filter _
  have hchildNot : child ∉ bxPositions c := by
    intro hm
    have hp := (List.mem_filter.mp hm).2
    simp [hchildDeg] at hp
  have htNot : t ∉ bxPositions c := by
    intro hm
    have hp := (List.mem_filter.mp hm).2
    simp [htDeg] at hp
  let ks := bxPositions c ++ [child, t]
  have hnodup : ks.Nodup := by
    unfold ks
    apply List.nodup_append.mpr
    refine ⟨hbsNodup, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_false_eq_true]
      exact ⟨Ne.symm hne, trivial, List.Pairwise.nil⟩
    intro a ha b hb hab
    subst b
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h
    · subst a
      exact hchildNot ha
    · subst a
      exact htNot ha
  have hxor :
      ∀ k, k ∈ ks →
        ∃ a : Bool, k < c.length ∧
          (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a := by
    intro k hk
    unfold ks at hk
    rw [List.mem_append] at hk
    rcases hk with hk | hk
    · have hm := List.mem_filter.mp hk
      have hkC := List.mem_range.mp hm.1
      have hx := (Bool.and_eq_true_iff.mp hm.2).1
      obtain ⟨bias, hbias⟩ :=
        xor_shape_of_isXorGateB_true (c.getD k GATE_DEFAULT) hx
      exact ⟨bias, hkC, hbias⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact ⟨childBias, hchildC, hchildFn⟩
      · exact ⟨tbias, htC, htFn⟩
  have hcount :=
    L4R9ListCore.nodup_xor_positions_length_le c ks hnodup hxor
  unfold ks at hcount
  simp only [List.length_append, List.length_cons, List.length_nil,
    Nat.add_assoc] at hcount
  rw [bxPositions_length, hBX, hX] at hcount
  omega

/-- Shared shape of the `gate_l`/`gate_r` cases in
    `good_outside_tree_reads_branching_xor_directly`: the private-XOR
    carrier's operand, one step below the parent, must equal `child`. -/
private theorem outside_tree_child_eq_contra
    (c : Circuit) (hcan : Canonical40 c)
    (hBX : BX c = 2) (hX : Xcount c = 3)
    {child : Nat} {childBias : Bool}
    (hchildC : child < c.length)
    (hchildFn : (c.getD child GATE_DEFAULT).fn = GateFn.xorLike childBias)
    (hchildDeg : gateOutDeg c child = 1)
    {p t : Nat} {tbias : Bool}
    (hp : p < c.length)
    (carrierOperand :
      (c.getD p GATE_DEFAULT).lhs = Wire.gate t ∨
      (c.getD p GATE_DEFAULT).rhs = Wire.gate t)
    (htFn : (c.getD t GATE_DEFAULT).fn = GateFn.xorLike tbias)
    (htDeg : gateOutDeg c t = 1) :
    t = child := by
  have htLtP : t < p := by
    have href := L4R3ReplaceGateAt.WFFrom_getD_local 0 c hcan.1.1 p hp
    rcases carrierOperand with hcar | hcar
    · have h := href.1
      rw [hcar] at h
      simpa [wireRefOk] using h
    · have h := href.2
      rw [hcar] at h
      simpa [wireRefOk] using h
  have htC : t < c.length := by omega
  exact private_xor_eq_of_BX_two_Xcount_three
    c hBX hX hchildC hchildFn hchildDeg htC htFn htDeg

private theorem good_outside_tree_reads_branching_xor_directly
    (c : Circuit) (hcan : Canonical40 c)
    (T : SelectedPrimaryParityTree c)
    (hBX : BX c = 2) (hX : Xcount c = 3)
    {child : Nat} {childBias : Bool} {childLeaves : List Nat}
    (hchildC : child < c.length)
    (hchildFn :
      (c.getD child GATE_DEFAULT).fn = GateFn.xorLike childBias)
    (hchildDeg : gateOutDeg c child = 1)
    (hchildBranch : PrimaryParityBranch c (.gate child) childLeaves)
    {i : Nat}
    (hiNotTree : i ∉ T.leaves)
    (hchildSubset : ∀ j : Nat, j ∈ childLeaves → j ∈ T.leaves)
    (hgood : HasGoodBranch c i) :
    ∃ p : Nat, ∃ bias : Bool,
      p < c.length ∧
      (c.getD p GATE_DEFAULT).fn = GateFn.xorLike bias ∧
      2 ≤ gateOutDeg c p ∧
      ((c.getD p GATE_DEFAULT).lhs = .inp i ∨
       (c.getD p GATE_DEFAULT).rhs = .inp i) := by
  obtain ⟨p, bias,
    ⟨carrier, carrierPath, carrierOperand, inputDeg⟩,
    hp, hfn, hbranch⟩ := hgood
  cases carrierPath with
  | input =>
      exact ⟨p, bias, hp, hfn, hbranch, carrierOperand⟩
  | gate_l t tbias htFn htDeg hpath =>
      have htc : t = child :=
        outside_tree_child_eq_contra
          c hcan hBX hX hchildC hchildFn hchildDeg hp
          carrierOperand htFn htDeg
      subst t
      have himem : i ∈ childLeaves :=
        primary_branch_mem_of_private_path hchildBranch
          (PrivateXorPath.gate_l child tbias htFn htDeg hpath)
      exact False.elim (hiNotTree (hchildSubset i himem))
  | gate_r t tbias htFn htDeg hpath =>
      have htc : t = child :=
        outside_tree_child_eq_contra
          c hcan hBX hX hchildC hchildFn hchildDeg hp
          carrierOperand htFn htDeg
      subst t
      have himem : i ∈ childLeaves :=
        primary_branch_mem_of_private_path hchildBranch
          (PrivateXorPath.gate_r child tbias htFn htDeg hpath)
      exact False.elim (hiNotTree (hchildSubset i himem))

private theorem good_pair_has_outside_tree_member
    (c : Circuit) (hcan : Canonical40 c)
    (T : SelectedPrimaryParityTree c)
    {i j : Nat}
    (hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (hdi : inpOutDeg c i = 1) (hdj : inpOutDeg c j = 1)
    (hgi : HasGoodBranch c i) (hgj : HasGoodBranch c j) :
    ∃ g : Nat,
      g < 4 ∧ g ∉ T.leaves ∧
      inpOutDeg c g = 1 ∧ HasGoodBranch c g := by
  by_cases hiMem : i ∈ T.leaves
  · have hjNot : j ∉ T.leaves := by
      intro hjMem
      exact L4R4LeafPaths.two_degree_one_primary_leaves_impossible
        c hcan T hiMem hjMem hij hdi hdj
    exact ⟨j, hj, hjNot, hdj, hgj⟩
  · exact ⟨i, hi, hiMem, hdi, hgi⟩

private theorem selected_tree_parts
    (c : Circuit) (T : SelectedPrimaryParityTree c) :
    ∃ bias : Bool, ∃ left right : List Nat,
      T.root < c.length ∧
      (c.getD T.root GATE_DEFAULT).fn = GateFn.xorLike bias ∧
      2 ≤ gateOutDeg c T.root ∧
      PrimaryParityBranch c (c.getD T.root GATE_DEFAULT).lhs left ∧
      PrimaryParityBranch c (c.getD T.root GATE_DEFAULT).rhs right ∧
      T.leaves = left ++ right := by
  cases T with
  | mk root leaves tree =>
      cases tree with
      | root hk bias hfn hbranch hL hR =>
          exact ⟨bias, _, _, hk, hfn, hbranch, hL, hR, rfl⟩

private theorem contradiction_from_one_two_split
    (c : Circuit)
    (hcan : Canonical40 c)
    (T : SelectedPrimaryParityTree c)
    (hlen : T.leaves.length = 3)
    (hd1 : d1 c = 3)
    (hX : Xcount c = 3)
    (hBX : BX c = 2)
    {wOne wTwo : Wire}
    {one two : List Nat}
    {rootBias : Bool}
    (hrootC : T.root < c.length)
    (hrootFn :
      (c.getD T.root GATE_DEFAULT).fn = GateFn.xorLike rootBias)
    (hOne : PrimaryParityBranch c wOne one)
    (hOneLen : one.length = 1)
    (hTwo : PrimaryParityBranch c wTwo two)
    (hTwoLen : two.length = 2)
    (hreadOne :
      (c.getD T.root GATE_DEFAULT).lhs = wOne ∨
      (c.getD T.root GATE_DEFAULT).rhs = wOne)
    (hreadTwo :
      (c.getD T.root GATE_DEFAULT).lhs = wTwo ∨
      (c.getD T.root GATE_DEFAULT).rhs = wTwo)
    (hOneSubset : ∀ z : Nat, z ∈ one → z ∈ T.leaves)
    (hTwoSubset : ∀ z : Nat, z ∈ two → z ∈ T.leaves) :
    False := by
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨r, hr, hOneWire, hOneList⟩ :=
    primary_branch_length_one_shape hOne hOneLen
  obtain ⟨child, childBias, i, j,
      hTwoWire, hchildC, hchildFn, hchildDeg,
      hchildL, hchildR, hTwoList⟩ :=
    L4R4ThreeLeafShape.two_leaf_branch_shape hTwo hTwoLen
  have hi : i < 4 :=
    L4R4LeafPaths.PrimaryParityBranch.leaf_lt_of_mem
      hTwo (by simp [hTwoList])
  have hj : j < 4 :=
    L4R4LeafPaths.PrimaryParityBranch.leaf_lt_of_mem
      hTwo (by simp [hTwoList])
  have hij : i ≠ j := by
    obtain ⟨_, _, hne⟩ :=
      graphReduced4_sources_valid_distinct c hcan.1.1 hred hchildC
    intro heq
    subst j
    rw [hchildL, hchildR] at hne
    exact hne rfl
  have hrMemT : r ∈ T.leaves :=
    hOneSubset r (by simp [hOneList])
  have hiMemT : i ∈ T.leaves :=
    hTwoSubset i (by simp [hTwoList])
  have hjMemT : j ∈ T.leaves :=
    hTwoSubset j (by simp [hTwoList])

  have hrepeat : r = i ∨ r = j := by
    apply Classical.byContradiction
    intro hn
    have hri : r ≠ i := by
      intro h
      exact hn (Or.inl h)
    have hrj : r ≠ j := by
      intro h
      exact hn (Or.inr h)
    rcases canonical40_input_degree_one_or_two c hcan hr with hdr1 | hdr2
    · rcases canonical40_input_degree_one_or_two c hcan hi with hdi1 | hdi2
      · exact L4R4LeafPaths.two_degree_one_primary_leaves_impossible
          c hcan T hrMemT hiMemT hri hdr1 hdi1
      · have hdj1 : inpOutDeg c j = 1 :=
          degree_one_other_of_d1_three_and_degree_two
            c hd1 hi hdi2 hj (by exact fun h => hij h.symm)
        exact L4R4LeafPaths.two_degree_one_primary_leaves_impossible
          c hcan T hrMemT hjMemT hrj hdr1 hdj1
    · have hdi1 : inpOutDeg c i = 1 :=
        degree_one_other_of_d1_three_and_degree_two
          c hd1 hr hdr2 hi (by exact fun h => hri h.symm)
      have hdj1 : inpOutDeg c j = 1 :=
        degree_one_other_of_d1_three_and_degree_two
          c hd1 hr hdr2 hj (by exact fun h => hrj h.symm)
      exact L4R4LeafPaths.two_degree_one_primary_leaves_impossible
        c hcan T hiMemT hjMemT hij hdi1 hdj1

  have hrootReadsR :
      (c.getD T.root GATE_DEFAULT).lhs = .inp r ∨
      (c.getD T.root GATE_DEFAULT).rhs = .inp r := by
    rcases hreadOne with h | h
    · exact Or.inl (h.trans hOneWire)
    · exact Or.inr (h.trans hOneWire)
  have hrootReadsChild :
      (c.getD T.root GATE_DEFAULT).lhs = .gate child ∨
      (c.getD T.root GATE_DEFAULT).rhs = .gate child := by
    rcases hreadTwo with h | h
    · exact Or.inl (h.trans hTwoWire)
    · exact Or.inr (h.trans hTwoWire)
  have hchildRoot : child < T.root := by
    have href := L4R3ReplaceGateAt.WFFrom_getD_local 0 c hcan.1.1 T.root hrootC
    rcases hrootReadsChild with h | h
    · have h' := href.1
      rw [h] at h'
      simpa [wireRefOk] using h'
    · have h' := href.2
      rw [h] at h'
      simpa [wireRefOk] using h'
  have hchildNeRoot : child ≠ T.root := by omega
  have hChildBranch : PrimaryParityBranch c (.gate child) two := by
    rw [← hTwoWire]
    exact hTwo

  -- Finish after choosing which child input is repeated at the root.
  rcases hrepeat with hri | hrj
  · subst r
    have hrepChildRead :
        (c.getD child GATE_DEFAULT).lhs = .inp i ∨
        (c.getD child GATE_DEFAULT).rhs = .inp i := Or.inl hchildL
    have hotherChildRead :
        (c.getD child GATE_DEFAULT).lhs = .inp j ∨
        (c.getD child GATE_DEFAULT).rhs = .inp j := Or.inr hchildR
    have hchildMem : child ∈ consumersOfInp c i :=
      (R1Star.mem_consumersOfInp_iff c i child).2
        ⟨hchildC, R1Star.refsInpB_true_of_reads _ _ hrepChildRead⟩
    have hrootMem : T.root ∈ consumersOfInp c i :=
      (R1Star.mem_consumersOfInp_iff c i T.root).2
        ⟨hrootC, R1Star.refsInpB_true_of_reads _ _ hrootReadsR⟩
    have hrepLower : 2 ≤ inpOutDeg c i := by
      have htwo := L4R1Counting.list_length_ge_two_of_mem_ne
        hchildMem hrootMem hchildNeRoot
      simpa [consumersOfInp, inpOutDeg] using htwo
    have hrepUpper :=
      L4SixGateActualSlack.canonical40_inputOutDeg_le_two c hcan hi
    have hrepDeg : inpOutDeg c i = 2 := by omega
    have hotherDeg : inpOutDeg c j = 1 :=
      degree_one_other_of_d1_three_and_degree_two
        c hd1 hi hrepDeg hj (by exact fun h => hij h.symm)

    obtain ⟨u, v, z, hu, hv, hz, huv, huz, hvz, hdu, hdv, hdz⟩ :=
      d1_eq_three_has_three_degree_one_inputs c hd1
    have hmin : LengthMinimalFor (MOD 3 0 4) c :=
      L4SixGateActualSlack.lengthMinimalFor_of_sixGateMOD3_4
        0 (by omega) c hcan.1
    have hgoods :=
      L4R1Counting.three_degree_one_have_two_good
        0 (by omega) c hmin
        hu hv hz huv huz hvz hdu hdv hdz
    have hout :
        ∃ g : Nat,
          g < 4 ∧ g ∉ T.leaves ∧
          inpOutDeg c g = 1 ∧ HasGoodBranch c g := by
      rcases hgoods with hUV | hUZ | hVZ
      · exact good_pair_has_outside_tree_member
          c hcan T hu hv huv hdu hdv hUV.1 hUV.2
      · exact good_pair_has_outside_tree_member
          c hcan T hu hz huz hdu hdz hUZ.1 hUZ.2
      · exact good_pair_has_outside_tree_member
          c hcan T hv hz hvz hdv hdz hVZ.1 hVZ.2
    obtain ⟨g, hg, hgNotT, hgd, hgoodg⟩ := hout
    have hgNotTwo : g ∉ two := by
      intro hm
      exact hgNotT (hTwoSubset g hm)
    obtain ⟨gp, gbias, hgpC, hgpFn, hgpBranch, hgpRead⟩ :=
      good_outside_tree_reads_branching_xor_directly
        c hcan T hBX hX hchildC hchildFn hchildDeg
        hChildBranch hgNotT hTwoSubset hgoodg
    have hnoRep : inputHasNonlinearConsumerB c i = false :=
      no_direct_and_of_degree_two_two_xor_readers
        c hrepDeg hchildC hrootC hchildNeRoot
        hrepChildRead hrootReadsR hchildFn hrootFn
    have hnoOther : inputHasNonlinearConsumerB c j = false :=
      no_direct_and_of_degree_one_xor_reader
        c hotherDeg hchildC hotherChildRead hchildFn
    have hnoGood : inputHasNonlinearConsumerB c g = false :=
      no_direct_and_of_degree_one_xor_reader
        c hgd hgpC hgpRead hgpFn
    have hig : i ≠ g := by
      intro h
      subst g
      exact hgNotT hiMemT
    have hjg : j ≠ g := by
      intro h
      subst g
      exact hgNotT hjMemT
    have hpLe : p c ≤ 1 :=
      p_le_one_of_three_inputs_without_direct_and
        c hi hj hg hij hig hjg hnoRep hnoOther hnoGood
    have hR9 := L4R9Complete.canonical40_R9 c hcan
    have hpALower : 4 ≤ p_A c := hR9.1
    have hpAUpper :
        p_A c ≤ p c + Xcount c - T.leaves.length + 2 :=
      hR9.2 T.tree.toParityTree
    omega

  · subst r
    have hrepChildRead :
        (c.getD child GATE_DEFAULT).lhs = .inp j ∨
        (c.getD child GATE_DEFAULT).rhs = .inp j := Or.inr hchildR
    have hotherChildRead :
        (c.getD child GATE_DEFAULT).lhs = .inp i ∨
        (c.getD child GATE_DEFAULT).rhs = .inp i := Or.inl hchildL
    have hchildMem : child ∈ consumersOfInp c j :=
      (R1Star.mem_consumersOfInp_iff c j child).2
        ⟨hchildC, R1Star.refsInpB_true_of_reads _ _ hrepChildRead⟩
    have hrootMem : T.root ∈ consumersOfInp c j :=
      (R1Star.mem_consumersOfInp_iff c j T.root).2
        ⟨hrootC, R1Star.refsInpB_true_of_reads _ _ hrootReadsR⟩
    have hrepLower : 2 ≤ inpOutDeg c j := by
      have htwo := L4R1Counting.list_length_ge_two_of_mem_ne
        hchildMem hrootMem hchildNeRoot
      simpa [consumersOfInp, inpOutDeg] using htwo
    have hrepUpper :=
      L4SixGateActualSlack.canonical40_inputOutDeg_le_two c hcan hj
    have hrepDeg : inpOutDeg c j = 2 := by omega
    have hotherDeg : inpOutDeg c i = 1 :=
      degree_one_other_of_d1_three_and_degree_two
        c hd1 hj hrepDeg hi hij

    obtain ⟨u, v, z, hu, hv, hz, huv, huz, hvz, hdu, hdv, hdz⟩ :=
      d1_eq_three_has_three_degree_one_inputs c hd1
    have hmin : LengthMinimalFor (MOD 3 0 4) c :=
      L4SixGateActualSlack.lengthMinimalFor_of_sixGateMOD3_4
        0 (by omega) c hcan.1
    have hgoods :=
      L4R1Counting.three_degree_one_have_two_good
        0 (by omega) c hmin
        hu hv hz huv huz hvz hdu hdv hdz
    have hout :
        ∃ g : Nat,
          g < 4 ∧ g ∉ T.leaves ∧
          inpOutDeg c g = 1 ∧ HasGoodBranch c g := by
      rcases hgoods with hUV | hUZ | hVZ
      · exact good_pair_has_outside_tree_member
          c hcan T hu hv huv hdu hdv hUV.1 hUV.2
      · exact good_pair_has_outside_tree_member
          c hcan T hu hz huz hdu hdz hUZ.1 hUZ.2
      · exact good_pair_has_outside_tree_member
          c hcan T hv hz hvz hdv hdz hVZ.1 hVZ.2
    obtain ⟨g, hg, hgNotT, hgd, hgoodg⟩ := hout
    have hgNotTwo : g ∉ two := by
      intro hm
      exact hgNotT (hTwoSubset g hm)
    obtain ⟨gp, gbias, hgpC, hgpFn, hgpBranch, hgpRead⟩ :=
      good_outside_tree_reads_branching_xor_directly
        c hcan T hBX hX hchildC hchildFn hchildDeg
        hChildBranch hgNotT hTwoSubset hgoodg
    have hnoRep : inputHasNonlinearConsumerB c j = false :=
      no_direct_and_of_degree_two_two_xor_readers
        c hrepDeg hchildC hrootC hchildNeRoot
        hrepChildRead hrootReadsR hchildFn hrootFn
    have hnoOther : inputHasNonlinearConsumerB c i = false :=
      no_direct_and_of_degree_one_xor_reader
        c hotherDeg hchildC hotherChildRead hchildFn
    have hnoGood : inputHasNonlinearConsumerB c g = false :=
      no_direct_and_of_degree_one_xor_reader
        c hgd hgpC hgpRead hgpFn
    have hjg : j ≠ g := by
      intro h
      subst g
      exact hgNotT hjMemT
    have hig : i ≠ g := by
      intro h
      subst g
      exact hgNotT hiMemT
    have hji : j ≠ i := by exact fun h => hij h.symm
    have hpLe : p c ≤ 1 :=
      p_le_one_of_three_inputs_without_direct_and
        c hj hi hg hji hjg hig hnoRep hnoOther hnoGood
    have hR9 := L4R9Complete.canonical40_R9 c hcan
    have hpALower : 4 ≤ p_A c := hR9.1
    have hpAUpper :
        p_A c ≤ p c + Xcount c - T.leaves.length + 2 :=
      hR9.2 T.tree.toParityTree
    omega

/-- No 3-leaf primary parity tree exists when `d1 c = 3`. Combined with
    the separately tracked `d1 c = 2` case, this closes the `(2,3)` branch
    of `Canonical40ThreeLeafDegreeOneBound`. -/
theorem canonical40_no_three_leaf_tree_at_d1_three
    (c : Circuit)
    (hcan : Canonical40 c)
    (_hnoAnd : NoInputAND c)
    (T : SelectedPrimaryParityTree c)
    (hlen : T.leaves.length = 3)
    (hd1 : d1 c = 3) :
    False := by
  have hX : Xcount c = 3 :=
    (canonical40_three_leaf_d1_three_Xcount_eq
      c hcan T hlen hd1).1
  have hBX : BX c = 2 := by
    have heq :=
      L4R4ThreeLeafDegreeOneBound.canonical40_d1_eq_BX_add_one c hcan
    omega
  obtain ⟨rootBias, left, right,
      hrootC, hrootFn, hrootBranch, hL, hR, hLeaves⟩ :=
    selected_tree_parts c T
  have hLpos :=
    L4R4MinimalConeAND.primary_branch_length_pos hL
  have hRpos :=
    L4R4MinimalConeAND.primary_branch_length_pos hR
  have hsum : left.length + right.length = 3 := by
    have h := hlen
    rw [hLeaves] at h
    simpa only [List.length_append] using h
  have hsplit :
      (left.length = 1 ∧ right.length = 2) ∨
      (left.length = 2 ∧ right.length = 1) := by omega
  rcases hsplit with h12 | h21
  · apply contradiction_from_one_two_split
      c hcan T hlen hd1 hX hBX
      hrootC hrootFn
      hL h12.1 hR h12.2
      (Or.inl rfl) (Or.inr rfl)
    · intro z hz
      rw [hLeaves]
      exact List.mem_append.mpr (Or.inl hz)
    · intro z hz
      rw [hLeaves]
      exact List.mem_append.mpr (Or.inr hz)
  · apply contradiction_from_one_two_split
      c hcan T hlen hd1 hX hBX
      hrootC hrootFn
      hR h21.2 hL h21.1
      (Or.inr rfl) (Or.inl rfl)
    · intro z hz
      rw [hLeaves]
      exact List.mem_append.mpr (Or.inr hz)
    · intro z hz
      rw [hLeaves]
      exact List.mem_append.mpr (Or.inl hz)

end L4R4ThreeLeafD1Three
