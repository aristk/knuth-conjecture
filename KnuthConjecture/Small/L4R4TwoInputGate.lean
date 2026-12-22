import KnuthConjecture.Small.L4R4ThreeLeafDegreeOneBound

set_option autoImplicit false
namespace L4R4TwoInputGate
open L4Canonical
open L4Parity
open L4R1Extraction
open R1Star
open L4GraphReducedMinimal
open L4ActualGraphCounts
open L4FormulaUnrollBridge

/-- A gate position that is read by someone is a real position. -/
theorem lt_of_gateOutDeg_pos
    (c : Circuit) (hwf : WFFrom 0 c) (p : Nat)
    (h : 0 < gateOutDeg c p) :
    p < c.length := by
  obtain ⟨q, hq, hread⟩ :=
    L4SixGateActualSlack.exists_gate_consumer_of_outDeg_pos c h
  have hwfq := CircuitTwoBadBridge.WFFrom_getD 0 c hwf q hq
  simp only [Nat.zero_add] at hwfq
  rcases hread with hl | hr
  · rw [hl] at hwfq
    exact Nat.lt_trans hwfq.1 hq
  · rw [hr] at hwfq
    exact Nat.lt_trans hwfq.2 hq

/-- Shared tail of `privateXorPath_swap`'s two induction cases: once the
    branching gate is pinned to `p`, a fresh path for `j` at `p` is built by
    splitting on which operand of `p` carries `j`. -/
private theorem privateXorPath_swap_tail
    (c : Circuit) (j p : Nat) (b : Bool)
    (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.xorLike b)
    (hprivate : gateOutDeg c p = 1)
    (hreadJ :
      (c.getD p GATE_DEFAULT).lhs = Wire.inp j ∨
      (c.getD p GATE_DEFAULT).rhs = Wire.inp j) :
    PrivateXorPath c j (.gate p) := by
  rcases hreadJ with hjl | hjr
  · exact PrivateXorPath.gate_l p b hfn hprivate (by rw [hjl]; exact PrivateXorPath.input)
  · exact PrivateXorPath.gate_r p b hfn hprivate (by rw [hjr]; exact PrivateXorPath.input)

/-- **Path swap.** If gate `g` reads both `.inp i` and `.inp j`, and `i`
    has out-degree one, then every private XOR path carried by `i` is also
    carried by `j`, except for the trivial path `.inp i` itself: `g` is
    `i`'s only consumer, so a path leaving `i` must enter `g`, and `j`
    enters `g` as well. -/
theorem privateXorPath_swap
    (c : Circuit) (hwf : WFFrom 0 c)
    (i j g : Nat)
    (hg : g < c.length)
    (hreadI :
      (c.getD g GATE_DEFAULT).lhs = Wire.inp i ∨
      (c.getD g GATE_DEFAULT).rhs = Wire.inp i)
    (hreadJ :
      (c.getD g GATE_DEFAULT).lhs = Wire.inp j ∨
      (c.getD g GATE_DEFAULT).rhs = Wire.inp j)
    (hdi : inpOutDeg c i = 1)
    {w : Wire} (h : PrivateXorPath c i w) :
    PrivateXorPath c j w ∨ w = Wire.inp i := by
  induction h with
  | input =>
      exact Or.inr rfl
  | gate_l p b hfn hprivate hpath ih =>
      have hplt : p < c.length :=
        lt_of_gateOutDeg_pos c hwf p (by omega)
      rcases ih with hj | hi'
      · exact Or.inl (PrivateXorPath.gate_l p b hfn hprivate hj)
      · have hpg : p = g :=
          inp_reader_unique_of_outDeg_one c i p g hdi hplt hg
            (Or.inl hi') hreadI
        subst hpg
        exact Or.inl (privateXorPath_swap_tail c j p b hfn hprivate hreadJ)
  | gate_r p b hfn hprivate hpath ih =>
      have hplt : p < c.length :=
        lt_of_gateOutDeg_pos c hwf p (by omega)
      rcases ih with hj | hi'
      · exact Or.inl (PrivateXorPath.gate_r p b hfn hprivate hj)
      · have hpg : p = g :=
          inp_reader_unique_of_outDeg_one c i p g hdi hplt hg
            (Or.inr hi') hreadI
        subst hpg
        exact Or.inl (privateXorPath_swap_tail c j p b hfn hprivate hreadJ)

/-- A good branch of `i` transfers to `j` at the SAME branching position. -/
theorem hasGoodBranch_swap
    (c : Circuit) (hwf : WFFrom 0 c)
    (i j g : Nat)
    (hg : g < c.length)
    (hreadI :
      (c.getD g GATE_DEFAULT).lhs = Wire.inp i ∨
      (c.getD g GATE_DEFAULT).rhs = Wire.inp i)
    (hreadJ :
      (c.getD g GATE_DEFAULT).lhs = Wire.inp j ∨
      (c.getD g GATE_DEFAULT).rhs = Wire.inp j)
    (hdi : inpOutDeg c i = 1) (hdj : inpOutDeg c j = 1)
    {p : Nat} {bias : Bool}
    (P : PrivateXorInto c i p)
    (hp : p < c.length)
    (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hbranch : 2 ≤ gateOutDeg c p) :
    ∃ b : Bool, ∃ _P : PrivateXorInto c j p,
      p < c.length ∧
      (c.getD p GATE_DEFAULT).fn = GateFn.xorLike b ∧
      2 ≤ gateOutDeg c p := by
  rcases privateXorPath_swap c hwf i j g hg hreadI hreadJ hdi
      P.carrier_path with hjpath | hcar
  · exact ⟨bias,
      { carrier := P.carrier
        carrier_path := hjpath
        carrier_operand := P.carrier_operand
        input_deg1 := hdj },
      hp, hfn, hbranch⟩
  · have hreadP :
        (c.getD p GATE_DEFAULT).lhs = Wire.inp i ∨
        (c.getD p GATE_DEFAULT).rhs = Wire.inp i := by
      rcases P.carrier_operand with heq | heq
      · exact Or.inl (by rw [heq, hcar])
      · exact Or.inr (by rw [heq, hcar])
    have hpg : p = g :=
      inp_reader_unique_of_outDeg_one c i p g hdi hp hg hreadP hreadI
    subst hpg
    exact ⟨bias,
      { carrier := Wire.inp j
        carrier_path := PrivateXorPath.input
        carrier_operand := hreadJ
        input_deg1 := hdj },
      hp, hfn, hbranch⟩

/-- **No gate reads two distinct degree-one primary inputs.** -/
theorem two_input_gate_degree_one_impossible
    (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 0 4) c)
    (g i j : Nat)
    (hg : g < c.length)
    (hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (hreadI :
      (c.getD g GATE_DEFAULT).lhs = Wire.inp i ∨
      (c.getD g GATE_DEFAULT).rhs = Wire.inp i)
    (hreadJ :
      (c.getD g GATE_DEFAULT).lhs = Wire.inp j ∨
      (c.getD g GATE_DEFAULT).rhs = Wire.inp j)
    (hdi : inpOutDeg c i = 1) (hdj : inpOutDeg c j = 1) :
    False := by
  have hwf : WFFrom 0 c := hmin.wf
  have hcomp : ∀ x : Nat → Bool, circuitOutput c x = MOD 3 0 4 x :=
    hmin.computes
  rcases L4R1Counting.two_degree_one_have_good
      0 (by omega) c hmin hi hj hij hdi hdj with hgood | hgood
  · obtain ⟨p, bias, P, hp, hfnp, hbranchp⟩ := hgood
    have hGj :=
      hasGoodBranch_swap c hwf i j g hg hreadI hreadJ hdi hdj
        P hp hfnp hbranchp
    exact absurd rfl
      (L4R1GoodCollision.good_branch_positions_distinct
        0 (by omega) c hcomp (by simpa [WF] using hwf)
        hi hj hij ⟨bias, P, hp, hfnp, hbranchp⟩ hGj)
  · obtain ⟨p, bias, P, hp, hfnp, hbranchp⟩ := hgood
    have hGi :=
      hasGoodBranch_swap c hwf j i g hg hreadJ hreadI hdj hdi
        P hp hfnp hbranchp
    exact absurd rfl
      (L4R1GoodCollision.good_branch_positions_distinct
        0 (by omega) c hcomp (by simpa [WF] using hwf)
        hj hi (Ne.symm hij) ⟨bias, P, hp, hfnp, hbranchp⟩ hGi)

/-- A valid source before position `0` is a primary input. -/
theorem source4Before_zero_inp
    (w : Wire) (h : Source4Before 0 w) :
    ∃ i : Nat, i < 4 ∧ w = Wire.inp i := by
  cases h with
  | inp i hi => exact ⟨i, hi, rfl⟩
  | gate p hp => omega

/-- Gate `0` of a graph-reduced well-formed circuit reads two distinct
    primary inputs: position `0` admits no earlier gate operand. -/
theorem gate_zero_reads_two_inputs
    (c : Circuit) (hwf : WFFrom 0 c) (hred : GraphReduced 4 c)
    (hlen : 0 < c.length) :
    ∃ i j : Nat, i < 4 ∧ j < 4 ∧ i ≠ j ∧
      (c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∧
      (c.getD 0 GATE_DEFAULT).rhs = Wire.inp j := by
  obtain ⟨hL, hR, hne⟩ :=
    graphReduced4_sources_valid_distinct c hwf hred hlen
  obtain ⟨i, hi, hlhs⟩ := source4Before_zero_inp _ hL
  obtain ⟨j, hj, hrhs⟩ := source4Before_zero_inp _ hR
  refine ⟨i, j, hi, hj, ?_, hlhs, hrhs⟩
  intro heq
  exact hne (by rw [hlhs, hrhs, heq])

/-- A filter that drops nothing holds everywhere. -/
theorem filter_all_of_length_eq
    {α : Type} (p : α → Bool) : ∀ (l : List α),
    (l.filter p).length = l.length → ∀ a ∈ l, p a = true := by
  intro l
  induction l with
  | nil => intro _ a ha; cases ha
  | cons b bs ih =>
      intro h a ha
      cases hb : p b with
      | false =>
          rw [List.filter_cons, hb] at h
          simp only [Bool.false_eq_true, ite_false, List.length_cons] at h
          have hle := List.length_filter_le p bs
          omega
      | true =>
          rw [List.filter_cons, hb] at h
          simp only [ite_true, List.length_cons] at h
          rcases List.mem_cons.mp ha with heq | hmem
          · rw [heq]; exact hb
          · exact ih (by omega) a hmem

/-- **New degree bound: at most three primary inputs have out-degree one.**
    Gate `0` reads two distinct primary inputs; they cannot both be
    degree-one, so `d1` misses at least one of the four inputs. -/
theorem canonical40_d1_le_three
    (c : Circuit) (hcan : Canonical40 c) :
    d1 c ≤ 3 := by
  have hwf : WFFrom 0 c := hcan.1.1
  have hlen6 : c.length = 6 := hcan.1.2.2
  have hmin : LengthMinimalFor (MOD 3 0 4) c :=
    L4SixGateActualSlack.lengthMinimalFor_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨i, j, hi, hj, hij, hlhs, hrhs⟩ :=
    gate_zero_reads_two_inputs c hwf hred (by omega)
  rcases Nat.lt_or_ge (d1 c) 4 with hlt | hd4
  · omega
  · exfalso
    have hlenF :
        ((List.range 4).filter
          (fun k => decide (inpOutDeg c k = 1))).length =
          (List.range 4).length := by
      unfold d1 at hd4
      have hle :
          ((List.range 4).filter
            (fun k => decide (inpOutDeg c k = 1))).length ≤
            (List.range 4).length :=
        List.length_filter_le _ _
      simp only [List.length_range] at hle ⊢
      omega
    have hall : ∀ k : Nat, k < 4 → inpOutDeg c k = 1 := by
      intro k hk
      have hpass :=
        filter_all_of_length_eq
          (fun k => decide (inpOutDeg c k = 1))
          (List.range 4) hlenF k (List.mem_range.mpr hk)
      simpa using hpass
    exact
      two_input_gate_degree_one_impossible c hmin 0 i j
        (by omega) hi hj hij (Or.inl hlhs) (Or.inr hrhs)
        (hall i hi) (hall j hj)

/-- With the zero-slack equality `d1 = BX + 1`, the bound above caps the
    number of branching XOR gates: the `BX = 3` configuration (all four
    inputs degree-one, every XOR branching) is impossible. -/
theorem canonical40_BX_le_two
    (c : Circuit) (hcan : Canonical40 c) :
    BX c ≤ 2 := by
  have heq :=
    L4R4ThreeLeafDegreeOneBound.canonical40_d1_eq_BX_add_one c hcan
  have hle := canonical40_d1_le_three c hcan
  omega

end L4R4TwoInputGate
