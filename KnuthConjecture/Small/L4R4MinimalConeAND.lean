import KnuthConjecture.Small.L4R4ConeANDSemanticEscape

set_option autoImplicit false
namespace L4R4MinimalConeAND
open L4Canonical
open L4Parity
open L4R4PrimaryTree
open L4R4ConeANDLocalization
open L4R4ConeANDSemanticEscape
open L4ActualGraphCounts
open L4FormulaUnrollBridge

/-- Every complete primary parity branch contains a primary leaf. -/
theorem primary_branch_length_pos
    {c : Circuit} {w : Wire} {leaves : List Nat}
    (h : PrimaryParityBranch c w leaves) :
    0 < leaves.length := by
  induction h with
  | leaf i hi =>
      simp
  | node k hk a hfn hprivate hL hR ihL ihR =>
      simp only [List.length_append]
      omega

/-- A complete primary parity branch with one leaf is an input wire. -/
theorem primary_branch_one_leaf_is_input
    {c : Circuit} {w : Wire} {leaves : List Nat}
    (h : PrimaryParityBranch c w leaves)
    (hone : leaves.length = 1) :
    ∃ i : Nat, w = .inp i := by
  cases h with
  | leaf i hi =>
      exact ⟨i, rfl⟩
  | node k hk a hfn hprivate hL hR =>
      have hposL := primary_branch_length_pos hL
      have hposR := primary_branch_length_pos hR
      simp only [List.length_append] at hone
      omega

/-- Below the least AND in a fixed cone, every source has a complete
    private-XOR unrolling. The continuation transports any encountered
    earlier AND into that same fixed cone, contradicting leastness. -/
theorem primary_branch_below_minimal_cone_and
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced 4 c)
    (root m : Nat)
    (hmroot : m < root)
    (hrootC : root < c.length)
    (hfirst :
      ∀ k : Nat, ∀ a : Bool, k < root →
        (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
        gateOutDeg c k = 1)
    (w : Wire)
    (hminimal :
      ∀ t : Nat,
        (t < root ∧
          ∃ a b cc : Bool,
            (c.getD t GATE_DEFAULT).fn = GateFn.andLike a b cc ∧
            GateInBackwardCone c t w) →
        m ≤ t) :
    ∀ q : Nat, q ≤ m →
      ∀ v : Wire, Source4Before q v →
        (∀ t : Nat,
          GateInBackwardCone c t v → GateInBackwardCone c t w) →
        ∃ leaves : List Nat, PrimaryParityBranch c v leaves := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
      intro hqm v hsrc hroute
      cases hsrc with
      | inp i hi =>
          exact ⟨[i], PrimaryParityBranch.leaf i hi⟩
      | gate p hp =>
          have hpC : p < c.length := by omega
          cases hfn : (c.getD p GATE_DEFAULT).fn with
          | andLike a b cc =>
              have hpP :
                  p < root ∧
                  ∃ a b cc : Bool,
                    (c.getD p GATE_DEFAULT).fn =
                        GateFn.andLike a b cc ∧
                    GateInBackwardCone c p w :=
                ⟨by omega, a, b, cc, hfn,
                  hroute p GateInBackwardCone.here⟩
              have hmp : m ≤ p := hminimal p hpP
              omega
          | xorLike a =>
              have hprivate : gateOutDeg c p = 1 :=
                hfirst p a (by omega) hfn
              obtain ⟨hLsrc, hRsrc, _⟩ :=
                graphReduced4_sources_valid_distinct c hwf hred hpC
              have hrouteL :
                  ∀ t : Nat,
                    GateInBackwardCone c t
                        (c.getD p GATE_DEFAULT).lhs →
                    GateInBackwardCone c t w := by
                intro t ht
                exact hroute t (GateInBackwardCone.gate_l p ht)
              have hrouteR :
                  ∀ t : Nat,
                    GateInBackwardCone c t
                        (c.getD p GATE_DEFAULT).rhs →
                    GateInBackwardCone c t w := by
                intro t ht
                exact hroute t (GateInBackwardCone.gate_r p ht)
              obtain ⟨left, hL⟩ :=
                ih p hp (by omega) _ hLsrc hrouteL
              obtain ⟨right, hR⟩ :=
                ih p hp (by omega) _ hRsrc hrouteR
              exact ⟨left ++ right,
                PrimaryParityBranch.node p hpC a hfn hprivate hL hR⟩

/-- The earliest AND in the selected backward cone has two completely
    primary/private-XOR operands. NoInputAND forces one operand to
    contribute at least two leaves. -/
theorem minimal_cone_and_has_primary_operands
    (c : Circuit)
    (hcan : L4Canonical.Canonical40 c)
    (hnoAnd : L4Parity.NoInputAND c)
    (root : Nat)
    (hroot : root < c.length)
    (hfirst :
      ∀ k : Nat, ∀ a : Bool, k < root →
        (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
        gateOutDeg c k = 1)
    (w : Wire)
    (_hsrc : Source4Before root w)
    (hcone :
      ∃ k : Nat, ∃ a b cc : Bool,
        k < root ∧
        (c.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc ∧
        GateInBackwardCone c k w) :
    ∃ k : Nat, ∃ a b cc : Bool,
      ∃ left right : List Nat,
        k < root ∧
        (c.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc ∧
        gateOutDeg c k = 1 ∧
        GateInBackwardCone c k w ∧
        PrimaryParityBranch c
          (c.getD k GATE_DEFAULT).lhs left ∧
        PrimaryParityBranch c
          (c.getD k GATE_DEFAULT).rhs right ∧
        (2 ≤ left.length ∨ 2 ≤ right.length) := by
  let P : Nat → Prop := fun t =>
    t < root ∧
    ∃ a b cc : Bool,
      (c.getD t GATE_DEFAULT).fn = GateFn.andLike a b cc ∧
      GateInBackwardCone c t w
  obtain ⟨k, a, b, cc, hk, hfnk, hconek⟩ := hcone
  obtain ⟨m, hmP, hminimal⟩ :=
    L4Canonical.exists_min_of_witness P k
      ⟨hk, a, b, cc, hfnk, hconek⟩
  obtain ⟨hmroot, a, b, cc, hfnm, hmcone⟩ := hmP
  have hwf : WFFrom 0 c := hcan.1.1
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hmC : m < c.length := by omega
  obtain ⟨hLsrc, hRsrc, _⟩ :=
    graphReduced4_sources_valid_distinct c hwf hred hmC
  have hrouteL :
      ∀ t : Nat,
        GateInBackwardCone c t (c.getD m GATE_DEFAULT).lhs →
        GateInBackwardCone c t w := by
    intro t ht
    exact cone_through_gate c t m w
      (GateInBackwardCone.gate_l m ht) hmcone
  have hrouteR :
      ∀ t : Nat,
        GateInBackwardCone c t (c.getD m GATE_DEFAULT).rhs →
        GateInBackwardCone c t w := by
    intro t ht
    exact cone_through_gate c t m w
      (GateInBackwardCone.gate_r m ht) hmcone
  obtain ⟨left, hL⟩ :=
    primary_branch_below_minimal_cone_and
      c hwf hred root m hmroot hroot hfirst w hminimal
      m (by omega) _ hLsrc hrouteL
  obtain ⟨right, hR⟩ :=
    primary_branch_below_minimal_cone_and
      c hwf hred root m hmroot hroot hfirst w hminimal
      m (by omega) _ hRsrc hrouteR
  have hm1C : m + 1 < c.length := by omega
  have hprivate : gateOutDeg c m = 1 :=
    L4SixGateActualSlack.canonical40_internal_and_outDeg_eq_one
      c hcan hm1C hfnm
  have hlen : 2 ≤ left.length ∨ 2 ≤ right.length := by
    by_cases hl : 2 ≤ left.length
    · exact Or.inl hl
    · by_cases hr : 2 ≤ right.length
      · exact Or.inr hr
      · have hposL := primary_branch_length_pos hL
        have hposR := primary_branch_length_pos hR
        have honeL : left.length = 1 := by omega
        have honeR : right.length = 1 := by omega
        obtain ⟨i, hLi⟩ := primary_branch_one_leaf_is_input hL honeL
        obtain ⟨j, hRj⟩ := primary_branch_one_leaf_is_input hR honeR
        have hbad :
            isInputANDGateB (c.getD m GATE_DEFAULT) = true := by
          unfold isInputANDGateB
          rw [hfnm, hLi, hRj]
        have hgood := no_input_and_at c hnoAnd m hmC
        rw [hbad] at hgood
        cases hgood
  exact ⟨m, a, b, cc, left, right,
    hmroot, hfnm, hprivate, hmcone, hL, hR, hlen⟩

end L4R4MinimalConeAND
