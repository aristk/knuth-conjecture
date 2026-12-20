import KnuthConjecture.Small.L4FormulaUnrollBridge
import KnuthConjecture.Small.L4R3RestrictionBridge

set_option autoImplicit false
namespace L4Parity
open L4Canonical
open L4SixGateActualSlack
open L4FormulaUnrollBridge
open L4ActualGraphCounts
open L4GraphReducedMinimal
open L4R3Antichain
open L4R3RestrictionBridge

private theorem list_length_ge_two_of_mem_ne
    {α : Type}
    {xs : List α} {a b : α}
    (ha : a ∈ xs)
    (hb : b ∈ xs)
    (hab : a ≠ b) :
    2 ≤ xs.length := by
  cases xs with
  | nil =>
      simp at ha
  | cons x xs =>
      cases xs with
      | nil =>
          simp at ha hb
          exact False.elim (hab (ha.trans hb.symm))
      | cons y ys =>
          simp

private theorem filter_complement_partition_length
    {α : Type}
    (xs : List α)
    (f : α → Bool) :
    xs.length =
      (xs.filter f).length +
        (xs.filter (fun x => !f x)).length := by
  induction xs with
  | nil =>
      rfl
  | cons a xs ih =>
      cases h : f a <;> simp [h, ih] <;> omega

/--
If at least three of the four positions satisfy `f`, then every
two distinct positions among the four contain at least one satisfying `f`.
-/
private theorem three_of_four_hits_distinct_pair
    (f : Nat → Bool)
    {i j : Nat}
    (hi : i < 4)
    (hj : j < 4)
    (hij : i ≠ j)
    (h3 : 3 ≤ ((List.range 4).filter f).length) :
    f i = true ∨ f j = true := by
  by_cases hfi : f i = true
  · exact Or.inl hfi

  by_cases hfj : f j = true
  · exact Or.inr hfj

  have hfi0 : f i = false := by
    cases h : f i <;> simp_all

  have hfj0 : f j = false := by
    cases h : f j <;> simp_all

  let bad :=
    (List.range 4).filter (fun x => !f x)

  have hiBad : i ∈ bad := by
    simp [bad, hi, hfi0]

  have hjBad : j ∈ bad := by
    simp [bad, hj, hfj0]

  have hbad2 : 2 ≤ bad.length :=
    list_length_ge_two_of_mem_ne hiBad hjBad hij

  have hpart :=
    filter_complement_partition_length
      (List.range 4) f

  have hpart' :
      4 =
        ((List.range 4).filter f).length +
          bad.length := by
    simpa [bad] using hpart

  omega

private theorem source4Before_zero_is_input
    {w : Wire}
    (h : Source4Before 0 w) :
    ∃ i : Nat, i < 4 ∧ w = Wire.inp i := by
  cases h with
  | inp i hi =>
      exact ⟨i, hi, rfl⟩
  | gate k hk =>
      omega

/--
Gate 0 of a canonical six-gate circuit reads two distinct primary inputs.
-/
private theorem canonical40_gate0_primary_pair
    (c : Circuit)
    (hcan : Canonical40 c) :
    ∃ i j : Nat,
      i < 4 ∧
      j < 4 ∧
      i ≠ j ∧
      (c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∧
      (c.getD 0 GATE_DEFAULT).rhs = Wire.inp j := by
  have h0 : 0 < c.length := by
    rw [hcan.1.2.2]
    omega

  have hred : GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1

  obtain ⟨hL, hR, hne⟩ :=
    graphReduced4_sources_valid_distinct
      c hcan.1.1 hred h0

  obtain ⟨i, hi, hLi⟩ :=
    source4Before_zero_is_input (by simpa using hL)
  obtain ⟨j, hj, hRj⟩ :=
    source4Before_zero_is_input (by simpa using hR)
  have hLi' :
      (c.getD 0 GATE_DEFAULT).lhs = Wire.inp i := by
        exact hLi
  have hRj' :
      (c.getD 0 GATE_DEFAULT).rhs = Wire.inp j := by
        exact hRj
  refine ⟨i, j, hi, hj, ?_, hLi', hRj'⟩
  intro hij
  apply hne
  rw [hLi', hRj', hij]

/--
Under `NoInputAND`, gate 0 cannot be `andLike`, since both of its
operands are primary inputs.
-/
private theorem canonical40_gate0_xor
    (c : Circuit)
    (hcan : Canonical40 c)
    (hno : NoInputAND c) :
    ∃ i j : Nat, ∃ bias : Bool,
      i < 4 ∧
      j < 4 ∧
      i ≠ j ∧
      (c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∧
      (c.getD 0 GATE_DEFAULT).rhs = Wire.inp j ∧
      (c.getD 0 GATE_DEFAULT).fn =
        GateFn.xorLike bias := by
  obtain ⟨i, j, hi, hj, hij, hL, hR⟩ :=
    canonical40_gate0_primary_pair c hcan

  have h0 : 0 < c.length := by
    rw [hcan.1.2.2]
    omega

  have hnot :
      isInputANDGateB
        (c.getD 0 GATE_DEFAULT) = false := by
    have hall :
        (List.range c.length).all
          (fun k =>
            !(isInputANDGateB
              (c.getD k GATE_DEFAULT))) = true := by
      simpa [NoInputAND, noInputANDB] using hno

    have hmem : 0 ∈ List.range c.length := by
      simp [h0]

    have hz :=
      (List.all_eq_true.mp hall) 0 hmem

    cases h :
        isInputANDGateB
          (c.getD 0 GATE_DEFAULT) <;>
      simp_all

  cases hfn :
      (c.getD 0 GATE_DEFAULT).fn with
  | xorLike bias =>
      exact
        ⟨i, j, bias,
          hi, hj, hij, hL, hR, rfl⟩

  | andLike a b cc =>
      have hin :
          isInputANDGateB
            (c.getD 0 GATE_DEFAULT) = true := by
        unfold isInputANDGateB
        rw [hfn, hL, hR]
      rw [hin] at hnot
      contradiction

/--
STEP 1.

If `p c >= 3`, gate 0 is an XOR of two distinct primary inputs,
and at least one of those inputs has a direct nonlinear consumer.
-/
theorem canonical40_p_ge_three_gate0_mixed
    (c : Circuit)
    (hcan : Canonical40 c)
    (hno : NoInputAND c)
    (hp3 : 3 ≤ p c) :
    ∃ i j : Nat, ∃ bias : Bool,
      i < 4 ∧
      j < 4 ∧
      i ≠ j ∧
      (c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∧
      (c.getD 0 GATE_DEFAULT).rhs = Wire.inp j ∧
      (c.getD 0 GATE_DEFAULT).fn =
        GateFn.xorLike bias ∧
      (inputHasNonlinearConsumerB c i = true ∨
       inputHasNonlinearConsumerB c j = true) := by
  obtain
    ⟨i, j, bias,
      hi, hj, hij, hL, hR, hfn⟩ :=
    canonical40_gate0_xor c hcan hno

  have hp3' :
      3 ≤
        ((List.range 4).filter
          (fun k =>
            inputHasNonlinearConsumerB c k)).length := by
    simpa [p] using hp3

  have hhit :
      inputHasNonlinearConsumerB c i = true ∨
      inputHasNonlinearConsumerB c j = true :=
    three_of_four_hits_distinct_pair
      (fun k => inputHasNonlinearConsumerB c k)
      hi hj hij hp3'

  exact
    ⟨i, j, bias,
      hi, hj, hij,
      hL, hR, hfn, hhit⟩

private theorem inputHasNonlinearConsumerB_exists_direct
    {c : Circuit} {i : Nat}
    (h :
      inputHasNonlinearConsumerB c i = true) :
    ∃ m : Nat,
      IsDirectAndConsumerAt c i m := by
  unfold inputHasNonlinearConsumerB at h
  rw [List.any_eq_true] at h
  obtain ⟨m, hmRange, hmHit⟩ := h

  have hmLt : m < c.length := by
    simpa using hmRange

  rw [Bool.and_eq_true] at hmHit
  have hmHit' :
      isAndGateB (c.getD m GATE_DEFAULT) = true ∧
      gateReadsInputB (c.getD m GATE_DEFAULT) i = true := by
    simpa only [List.getD_eq_getElem?_getD] using hmHit

  cases hfn :
      (c.getD m GATE_DEFAULT).fn with
  | xorLike bias =>
      have hnotAnd :
          isAndGateB (c.getD m GATE_DEFAULT) = false := by
        unfold isAndGateB
        rw [hfn]
      rw [hnotAnd] at hmHit'
      simp at hmHit'

  | andLike a b cc =>
      have hreadB :
          gateReadsInputB
              (c.getD m GATE_DEFAULT) i = true := by
        exact hmHit'.2

      have href :
          refsInpB
              (c.getD m GATE_DEFAULT) i = true := by
        rw [
          ← L4SixGateActualSlack.gateReadsInputB_eq_refsInpB
        ]
        exact hreadB

      have hside :
          (c.getD m GATE_DEFAULT).lhs = Wire.inp i ∨
          (c.getD m GATE_DEFAULT).rhs = Wire.inp i := by
        simpa [refsInpB] using href

      exact
        ⟨m,
          ⟨hmLt, a, b, cc, hfn, hside⟩⟩

/--
STEP 2, local form.

Suppose primary input `i` is one operand of XOR gate 0 and also has a
direct AND consumer. Then:

* that AND is a nonzero internal gate `m`;
* `i` has total input outdegree exactly two;
* `m` has a unique consumer `t`;
* necessarily `m < t`.
-/
theorem canonical40_gate0_mixed_input_chain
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
    ∃ m t : Nat, ∃ a b cc : Bool,
      0 < m ∧
      m + 1 < c.length ∧
      t < c.length ∧
      m < t ∧
      (c.getD m GATE_DEFAULT).fn =
        GateFn.andLike a b cc ∧
      ((c.getD m GATE_DEFAULT).lhs = Wire.inp i ∨
       (c.getD m GATE_DEFAULT).rhs = Wire.inp i) ∧
      inpOutDeg c i = 2 ∧
      ReadsGateAt c t m ∧
      (∀ s : Nat,
        s < c.length →
        ReadsGateAt c s m →
        s = t) := by

  obtain ⟨m, hmDirect⟩ :=
    inputHasNonlinearConsumerB_exists_direct hhas

  rcases hmDirect with
    ⟨hmLt, a, b, cc, hmfn, hmread⟩

  have h0Lt : 0 < c.length := by
    rw [hcan.1.2.2]
    omega

  -- The direct AND consumer cannot be gate 0, because gate 0 is XOR.
  have hmNe0 : m ≠ 0 := by
    intro h
    subst m
    rw [h0fn] at hmfn
    cases hmfn

  have hmPos : 0 < m := by omega

  /-
  Gate 0 and m are two distinct readers of primary input i.
  First show the input really has positive outdegree.
  -/
  have hdegPos :
      0 < inpOutDeg c i := by
    unfold inpOutDeg
    have href0 :
        refsInpB
            (c.getD 0 GATE_DEFAULT) i = true :=
      R1Star.refsInpB_true_of_reads
        (c.getD 0 GATE_DEFAULT) i h0read
    apply List.length_pos_of_mem
    exact
      List.mem_filter.mpr
        ⟨List.mem_range.mpr h0Lt, href0⟩

  /-
  Outdegree one is impossible: then the standard uniqueness lemma
  would identify the two readers 0 and m.
  -/
  have hdegNeOne :
      inpOutDeg c i ≠ 1 := by
    intro hdeg1
    have heq :
        0 = m :=
      R1Star.inp_reader_unique_of_outDeg_one
        c i 0 m
        hdeg1
        h0Lt hmLt
        h0read hmread
    exact hmNe0 heq.symm

  have hdegUpper :
      inpOutDeg c i ≤ 2 :=
    canonical40_inputOutDeg_le_two
      c hcan hi

  have hdeg :
      inpOutDeg c i = 2 := by omega

  have hmDirect' :
      IsDirectAndConsumerAt c i m :=
    ⟨hmLt, a, b, cc, hmfn, hmread⟩

  -- A direct AND consumer cannot be the output gate.
  have hmInternal :
      m + 1 < c.length :=
    canonical40_direct_and_not_output
      c hcan hi hmDirect'

  -- Zero BA slack then gives exactly one consumer of this AND.
  obtain ⟨t, htLt, htRead, htUnique⟩ :=
    canonical40_internal_and_has_unique_consumer
      c hcan hmInternal hmfn

  have hmt : m < t :=
    direct_and_predecessor_lt
      c hcan.1.1 htLt htRead

  refine
    ⟨m, t, a, b, cc,
      hmPos,
      hmInternal,
      htLt,
      hmt,
      hmfn,
      hmread,
      hdeg,
      htRead,
      ?_⟩

  intro s hs hread
  exact htUnique s hs hread

end L4Parity
