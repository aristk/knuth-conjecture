import KnuthConjecture.Small.L4R4MinimalConeAND
import KnuthConjecture.Small.L4R4ThreeLeafMixedProgress

set_option autoImplicit false
namespace L4R4PrimaryExtractionProgress
open L4Canonical
open L4Parity
open L4R4PrimaryTree
open L4R4PrimaryExtraction
open L4R4ConeANDLocalization
open L4R4ConeANDSemanticEscape
open L4R4MinimalConeAND

open L4R4ThreeLeafMixedProgress
open L4R3ReplaceGateAt
open L4ActualGraphCounts
open L4FormulaUnrollBridge
open R1Star
open CircuitTwoBadBridge

/-- Public copy of the value-preserving AND-to-XOR replacement argument used
    privately in `L4R4MinimalConeANDNonconstant`. -/
theorem canonical40_no_affine_and_at_exported
    (c : Circuit) (hcan : Canonical40 c)
    (k : Nat) (hk : k < c.length)
    {a b cc : Bool}
    (hfn : (c.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (reuse : Wire) (hreuse : wireRefOk k reuse) (bias : Bool)
    (haffine :
      ∀ x : Nat → Bool,
        evalGate (c.getD k GATE_DEFAULT).fn
          (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs)
          (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) =
        xor (computedWireFrom x [] c reuse) bias) : False := by
  let gd' : GateDef := ⟨GateFn.xorLike bias, reuse, Wire.const false⟩
  let d : Circuit := replaceGateAt k gd' c
  have hnewL : wireRefOk k gd'.lhs := by
    simpa [gd'] using hreuse
  have hnewR : wireRefOk k gd'.rhs := by
    simp [gd', wireRefOk]
  have hlocal :
      ∀ x : Nat → Bool,
        evalGate gd'.fn
            (computedWireFrom x [] c gd'.lhs)
            (computedWireFrom x [] c gd'.rhs) =
          evalGate (c.getD k GATE_DEFAULT).fn
            (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs)
            (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) := by
    intro x
    change
      xor (xor (computedWireFrom x [] c reuse) false) bias =
        evalGate (c.getD k GATE_DEFAULT).fn
          (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs)
          (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs)
    cases hv : computedWireFrom x [] c reuse with
    | false =>
        simpa [hv] using (haffine x).symm
    | true =>
        simpa [hv] using (haffine x).symm
  have hwfD : WFFrom 0 d :=
    WF_replaceGateAt c hcan.1.1 k gd' hnewL hnewR
  have hcompD :
      ∀ x : Nat → Bool, circuitOutput d x = MOD 3 0 4 x := by
    intro x
    calc
      circuitOutput d x = circuitOutput c x :=
        circuitOutput_replaceGateAt
          c hcan.1.1 k hk gd' hnewL hnewR hlocal x
      _ = MOD 3 0 4 x := hcan.1.2.1 x
  have hlenD : d.length = 6 := by
    calc
      d.length = c.length := replaceGateAt_length c k gd'
      _ = 6 := hcan.1.2.2
  have hcount : Acount d + 1 = Acount c := by
    exact Acount_replaceGateAt_and_to_xor c k hk gd' hfn rfl
  have hminimal : Acount c ≤ Acount d :=
    hcan.2 d ⟨hwfD, hcompD, hlenD⟩
  omega

/-- If one input of an `andLike` is fixed, the resulting unary Boolean
    function is either affine in the other input or constant. -/
theorem and_left_constant_affine
    (v a b cc : Bool) :
    (∃ bias : Bool, ∀ r : Bool,
      xor (and (xor v a) (xor r b)) cc = xor r bias) ∨
    (∃ bias : Bool, ∀ r : Bool,
      xor (and (xor v a) (xor r b)) cc = bias) := by
  cases h : xor v a
  · exact Or.inr ⟨cc, fun r => by simp⟩
  · exact Or.inl ⟨xor b cc, fun r => by simp⟩

theorem and_right_constant_affine
    (v a b cc : Bool) :
    (∃ bias : Bool, ∀ l : Bool,
      xor (and (xor l a) (xor v b)) cc = xor l bias) ∨
    (∃ bias : Bool, ∀ l : Bool,
      xor (and (xor l a) (xor v b)) cc = bias) := by
  cases h : xor v b
  · exact Or.inr ⟨cc, fun l => by simp⟩
  · exact Or.inl ⟨xor a cc, fun l => by simp⟩

/-- Rebase two biased copies of the same Boolean signal. -/
theorem xor_rebase
    (p bl br : Bool) :
    xor p br = xor (xor p bl) (xor bl br) := by simp

/-- The AND of two biased copies of one Boolean signal is unary, hence affine
    in that signal or constant. -/
theorem and_same_source_affine
    (d a b cc : Bool) :
    (∃ bias : Bool, ∀ z : Bool,
      xor (and (xor z a) (xor (xor z d) b)) cc = xor z bias) ∨
    (∃ bias : Bool, ∀ z : Bool,
      xor (and (xor z a) (xor (xor z d) b)) cc = bias) := by
  cases h : xor a (xor d b)
  · apply Or.inl
    refine ⟨xor a cc, fun z => ?_⟩
    have hr : xor (xor z d) b = xor z a := by
      rw [Bool.xor_assoc]
      have hadb : xor d b = a := by
        have := congrArg (fun q => xor a q) h
        simpa [Bool.xor_assoc] using this
      rw [hadb]
    simp [hr]
  · apply Or.inr
    refine ⟨cc, fun z => ?_⟩
    have hr : xor (xor z d) b = !(xor z a) := by
      rw [Bool.xor_assoc]
      have hadb : xor d b = !a := by
        have := congrArg (fun q => xor a q) h
        simpa [Bool.xor_assoc] using this
      rw [hadb]
      simp
    simp [hr]

/-- A canonical AND with a primary-parity left operand cannot have that
    homogeneous parity be input-independent. -/
theorem canonical40_primary_and_left_nonconstant
    (c : Circuit) (hcan : Canonical40 c)
    (k : Nat) (hk : k < c.length)
    {a b cc : Bool}
    (hfn : (c.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc)
    {left : List Nat}
    (hL : PrimaryParityBranch c (c.getD k GATE_DEFAULT).lhs left) :
    ¬ ∃ v : Bool, ∀ x : Nat → Bool, primaryParityValue x left = v := by
  intro hconst
  obtain ⟨v, hv⟩ := hconst
  obtain ⟨biasL, hsemL⟩ :=
    PrimaryParityBranch.computes_parity hcan.1.1 hL
  have hconstWire :
      ∀ x : Nat → Bool,
        computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs =
          xor v biasL := by
    intro x
    have hx := hsemL x
    rw [hv x] at hx
    simpa [computedWireFrom, R1Star.computedWire] using hx
  obtain ⟨bias, haff⟩ | ⟨bias, hconstOut⟩ :=
    and_left_constant_affine (xor v biasL) a b cc
  · have hvalid : wireRefOk k (c.getD k GATE_DEFAULT).rhs := by
      simpa using (WFFrom_getD_local 0 c hcan.1.1 k hk).2
    have haffine :
        ∀ x : Nat → Bool,
          evalGate (c.getD k GATE_DEFAULT).fn
            (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs)
            (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) =
          xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) bias := by
      intro x
      rw [hfn]
      change
        xor
            (and
              (xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs) a)
              (xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) b)) cc =
          xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) bias
      rw [hconstWire x]
      exact haff (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs)
    exact canonical40_no_affine_and_at_exported
      c hcan k hk hfn (c.getD k GATE_DEFAULT).rhs hvalid bias haffine
  · have haffine :
        ∀ x : Nat → Bool,
          evalGate (c.getD k GATE_DEFAULT).fn
            (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs)
            (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) =
          xor (computedWireFrom x [] c (Wire.const false)) bias := by
      intro x
      rw [hfn]
      change
        xor
            (and
              (xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs) a)
              (xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) b)) cc =
          xor false bias
      rw [hconstWire x]
      simpa using hconstOut (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs)
    exact canonical40_no_affine_and_at_exported
      c hcan k hk hfn (Wire.const false) (by trivial) bias haffine

/-- Symmetric nonconstancy for a primary-parity right operand. -/
theorem canonical40_primary_and_right_nonconstant
    (c : Circuit) (hcan : Canonical40 c)
    (k : Nat) (hk : k < c.length)
    {a b cc : Bool}
    (hfn : (c.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc)
    {right : List Nat}
    (hR : PrimaryParityBranch c (c.getD k GATE_DEFAULT).rhs right) :
    ¬ ∃ v : Bool, ∀ x : Nat → Bool, primaryParityValue x right = v := by
  intro hconst
  obtain ⟨v, hv⟩ := hconst
  obtain ⟨biasR, hsemR⟩ :=
    PrimaryParityBranch.computes_parity hcan.1.1 hR
  have hconstWire :
      ∀ x : Nat → Bool,
        computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs =
          xor v biasR := by
    intro x
    have hx := hsemR x
    rw [hv x] at hx
    simpa [computedWireFrom, R1Star.computedWire] using hx
  obtain ⟨bias, haff⟩ | ⟨bias, hconstOut⟩ :=
    and_right_constant_affine (xor v biasR) a b cc
  · have hvalid : wireRefOk k (c.getD k GATE_DEFAULT).lhs := by
      simpa using (WFFrom_getD_local 0 c hcan.1.1 k hk).1
    have haffine :
        ∀ x : Nat → Bool,
          evalGate (c.getD k GATE_DEFAULT).fn
            (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs)
            (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) =
          xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs) bias := by
      intro x
      rw [hfn]
      change
        xor
            (and
              (xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs) a)
              (xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) b)) cc =
          xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs) bias
      rw [hconstWire x]
      exact haff (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs)
    exact canonical40_no_affine_and_at_exported
      c hcan k hk hfn (c.getD k GATE_DEFAULT).lhs hvalid bias haffine
  · have haffine :
        ∀ x : Nat → Bool,
          evalGate (c.getD k GATE_DEFAULT).fn
            (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs)
            (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) =
          xor (computedWireFrom x [] c (Wire.const false)) bias := by
      intro x
      rw [hfn]
      change
        xor
            (and
              (xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs) a)
              (xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) b)) cc =
          xor false bias
      rw [hconstWire x]
      simpa using hconstOut (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs)
    exact canonical40_no_affine_and_at_exported
      c hcan k hk hfn (Wire.const false) (by trivial) bias haffine

/-- In a canonical circuit, two primary-parity operands of one AND cannot
    have the same homogeneous parity function. Otherwise the AND is a unary
    function of one computed operand and can be replaced by an XOR/constant. -/
theorem canonical40_primary_and_parities_ne
    (c : Circuit) (hcan : Canonical40 c)
    (k : Nat) (hk : k < c.length)
    {a b cc : Bool}
    (hfn : (c.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc)
    {left right : List Nat}
    (hL : PrimaryParityBranch c (c.getD k GATE_DEFAULT).lhs left)
    (hR : PrimaryParityBranch c (c.getD k GATE_DEFAULT).rhs right) :
    ¬ ∀ x : Nat → Bool,
      primaryParityValue x left = primaryParityValue x right := by
  intro heq
  obtain ⟨biasL, hsemL⟩ :=
    PrimaryParityBranch.computes_parity hcan.1.1 hL
  obtain ⟨biasR, hsemR⟩ :=
    PrimaryParityBranch.computes_parity hcan.1.1 hR
  let d : Bool := xor biasL biasR
  have hrebase :
      ∀ x : Nat → Bool,
        computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs =
          xor
            (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs)
            d := by
    intro x
    have hLx :
        computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs =
          xor (primaryParityValue x left) biasL := by
      simpa [computedWireFrom, R1Star.computedWire] using hsemL x
    have hRx :
        computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs =
          xor (primaryParityValue x right) biasR := by
      simpa [computedWireFrom, R1Star.computedWire] using hsemR x
    calc
      computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs =
          xor (primaryParityValue x right) biasR := hRx
      _ = xor (primaryParityValue x left) biasR := by rw [← heq x]
      _ = xor (xor (primaryParityValue x left) biasL) d := by
        unfold d
        exact xor_rebase (primaryParityValue x left) biasL biasR
      _ = xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs) d := by
        rw [hLx]
  obtain ⟨bias, haff⟩ | ⟨bias, hconstOut⟩ :=
    and_same_source_affine d a b cc
  · have hvalid : wireRefOk k (c.getD k GATE_DEFAULT).lhs := by
      simpa using (WFFrom_getD_local 0 c hcan.1.1 k hk).1
    have haffine :
        ∀ x : Nat → Bool,
          evalGate (c.getD k GATE_DEFAULT).fn
            (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs)
            (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) =
          xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs) bias := by
      intro x
      rw [hfn]
      change
        xor
            (and
              (xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs) a)
              (xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) b)) cc =
          xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs) bias
      rw [hrebase x]
      exact haff (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs)
    exact canonical40_no_affine_and_at_exported
      c hcan k hk hfn (c.getD k GATE_DEFAULT).lhs hvalid bias haffine
  · have haffine :
        ∀ x : Nat → Bool,
          evalGate (c.getD k GATE_DEFAULT).fn
            (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs)
            (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) =
          xor (computedWireFrom x [] c (Wire.const false)) bias := by
      intro x
      rw [hfn]
      change
        xor
            (and
              (xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs) a)
              (xor (computedWireFrom x [] c (c.getD k GATE_DEFAULT).rhs) b)) cc =
          xor false bias
      rw [hrebase x]
      simpa using hconstOut (computedWireFrom x [] c (c.getD k GATE_DEFAULT).lhs)
    exact canonical40_no_affine_and_at_exported
      c hcan k hk hfn (Wire.const false) (by trivial) bias haffine

/-- Stronger public semantic witness for the least AND in a selected root
    operand cone. The two homogeneous parity operands are nonconstant and
    pointwise distinct; over F2 this is exactly the surviving two-dimensional
    nonlinear case. -/
theorem minimal_cone_and_semantic_independent_operands
    (c : Circuit)
    (hcan : Canonical40 c)
    (hnoAnd : NoInputAND c)
    (root : Nat)
    (hroot : root < c.length)
    (hfirst :
      ∀ k : Nat, ∀ a : Bool, k < root →
        (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
        gateOutDeg c k = 1)
    (w : Wire)
    (hsrc : Source4Before root w)
    (hcone :
      ∃ k : Nat, ∃ a b cc : Bool,
        k < root ∧
        (c.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc ∧
        GateInBackwardCone c k w) :
    ∃ k : Nat, ∃ a b cc : Bool,
      ∃ left right : List Nat, ∃ deltaL deltaR outBias : Bool,
        k < root ∧
        (c.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc ∧
        gateOutDeg c k = 1 ∧
        GateInBackwardCone c k w ∧
        PrimaryParityBranch c (c.getD k GATE_DEFAULT).lhs left ∧
        PrimaryParityBranch c (c.getD k GATE_DEFAULT).rhs right ∧
        (2 ≤ left.length ∨ 2 ≤ right.length) ∧
        (∀ x : Nat → Bool,
          computedWire c x (.gate k) =
            xor
              (and
                (xor (primaryParityValue x left) deltaL)
                (xor (primaryParityValue x right) deltaR))
              outBias) ∧
        (¬ ∃ v : Bool, ∀ x : Nat → Bool,
          primaryParityValue x left = v) ∧
        (¬ ∃ v : Bool, ∀ x : Nat → Bool,
          primaryParityValue x right = v) ∧
        (¬ ∀ x : Nat → Bool,
          primaryParityValue x left = primaryParityValue x right) := by
  obtain ⟨k, a, b, cc, left, right,
    hk, hfnk, hprivate, hconek, hL, hR, hlen⟩ :=
    minimal_cone_and_has_primary_operands
      c hcan hnoAnd root hroot hfirst w hsrc hcone
  have hkC : k < c.length := by omega
  obtain ⟨biasL, hsemL⟩ :=
    PrimaryParityBranch.computes_parity hcan.1.1 hL
  obtain ⟨biasR, hsemR⟩ :=
    PrimaryParityBranch.computes_parity hcan.1.1 hR
  have hgate :
      ∀ x : Nat → Bool,
        computedWire c x (.gate k) =
          xor
            (and
              (xor (primaryParityValue x left) (xor biasL a))
              (xor (primaryParityValue x right) (xor biasR b)))
            cc := by
    intro x
    rw [CircuitTwoBadBridge.computedWire_gate]
    rw [gateValue_eval c (by simpa [WF] using hcan.1.1) x hkC]
    rw [hfnk]
    change
      xor
          (and
            (xor (computedWire c x (c.getD k GATE_DEFAULT).lhs) a)
            (xor (computedWire c x (c.getD k GATE_DEFAULT).rhs) b)) cc =
        xor
          (and
            (xor (primaryParityValue x left) (xor biasL a))
            (xor (primaryParityValue x right) (xor biasR b))) cc
    rw [hsemL x, hsemR x]
    rw [xor_assoc4 (primaryParityValue x left) biasL a]
    rw [xor_assoc4 (primaryParityValue x right) biasR b]
  have hnotL :=
    canonical40_primary_and_left_nonconstant c hcan k hkC hfnk hL
  have hnotR :=
    canonical40_primary_and_right_nonconstant c hcan k hkC hfnk hR
  have hne :=
    canonical40_primary_and_parities_ne c hcan k hkC hfnk hL hR
  exact ⟨k, a, b, cc, left, right, xor biasL a, xor biasR b, cc,
    hk, hfnk, hprivate, hconek, hL, hR, hlen, hgate, hnotL, hnotR, hne⟩

/-- One-leaf primary branches are genuine inputs among 0,1,2,3. -/
theorem primary_branch_one_leaf_is_primary_input
    {c : Circuit} {w : Wire} {leaves : List Nat}
    (h : PrimaryParityBranch c w leaves)
    (hone : leaves.length = 1) :
    ∃ i : Nat, i < 4 ∧ w = .inp i := by
  cases h with
  | leaf i hi =>
      exact ⟨i, hi, rfl⟩
  | node k hk a hfn hprivate hL hR =>
      have hposL := primary_branch_length_pos hL
      have hposR := primary_branch_length_pos hR
      simp only [List.length_append] at hone
      omega

/-- An exactly-two-leaf primary tree is a branching XOR directly on two
    primary inputs. -/
theorem primary_tree_two_leaf_input_shape
    {c : Circuit} {root : Nat} {leaves : List Nat}
    (h : PrimaryParityTree c root leaves)
    (hlen : leaves.length = 2) :
    ∃ i j : Nat,
      i < 4 ∧ j < 4 ∧
      (c.getD root GATE_DEFAULT).lhs = .inp i ∧
      (c.getD root GATE_DEFAULT).rhs = .inp j := by
  cases h with
  | root hk a hfn hbranch hL hR =>
      have hposL := primary_branch_length_pos hL
      have hposR := primary_branch_length_pos hR
      simp only [List.length_append] at hlen
      obtain ⟨i, hi, hLi⟩ :=
        primary_branch_one_leaf_is_primary_input hL (by omega)
      obtain ⟨j, hj, hRj⟩ :=
        primary_branch_one_leaf_is_primary_input hR (by omega)
      exact ⟨i, j, hi, hj, hLi, hRj⟩

/-- Exported version of the private localization recursion, retained here only
    so that the `hfirst` certificate is not lost at the existential boundary. -/
theorem primary_branch_or_cone_private_and_for_extraction
    (c : Circuit)
    (hcan : Canonical40 c)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced 4 c)
    (root : Nat)
    (hroot : root < c.length)
    (hfirst :
      ∀ k : Nat, ∀ a : Bool, k < root →
        (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
        gateOutDeg c k = 1) :
    ∀ q : Nat, q ≤ root →
      ∀ w : Wire, Source4Before q w →
        (∃ leaves : List Nat, PrimaryParityBranch c w leaves) ∨
        (∃ k : Nat, ∃ a b cc : Bool,
          k < root ∧
          (c.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc ∧
          gateOutDeg c k = 1 ∧
          GateInBackwardCone c k w) := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
      intro hq w hsrc
      cases hsrc with
      | inp i hi =>
          exact Or.inl ⟨[i], PrimaryParityBranch.leaf i hi⟩
      | gate p hp =>
          have hproot : p < root := by omega
          have hpC : p < c.length := by omega
          cases hfn : (c.getD p GATE_DEFAULT).fn with
          | andLike a b cc =>
              have hprivate : gateOutDeg c p = 1 :=
                L4SixGateActualSlack.canonical40_internal_and_outDeg_eq_one
                  c hcan (by omega) hfn
              exact Or.inr
                ⟨p, a, b, cc, hproot, hfn, hprivate,
                  GateInBackwardCone.here⟩
          | xorLike a =>
              have hprivate : gateOutDeg c p = 1 :=
                hfirst p a hproot hfn
              obtain ⟨hLsrc, hRsrc, _⟩ :=
                graphReduced4_sources_valid_distinct c hwf hred hpC
              have hL := ih p hp (by omega) _ hLsrc
              have hR := ih p hp (by omega) _ hRsrc
              rcases hL with
                ⟨left, hleft⟩ |
                ⟨k, x, y, z, hk, hfnk, hdegk, hconek⟩
              · rcases hR with
                  ⟨right, hright⟩ |
                  ⟨k, x, y, z, hk, hfnk, hdegk, hconek⟩
                · exact Or.inl
                    ⟨left ++ right,
                      PrimaryParityBranch.node p hpC a hfn hprivate
                        hleft hright⟩
                · exact Or.inr
                    ⟨k, x, y, z, hk, hfnk, hdegk,
                      GateInBackwardCone.gate_r p hconek⟩
              · exact Or.inr
                  ⟨k, x, y, z, hk, hfnk, hdegk,
                    GateInBackwardCone.gate_l p hconek⟩

/-- The certified first-branching-root statement, but with `hfirst` retained. -/
theorem canonical40_first_root_tree_or_cone_private_and
    (c : Circuit) (hcan : Canonical40 c) :
    ∃ root : Nat, ∃ bias : Bool,
      root + 1 < c.length ∧
      (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias ∧
      gateOutDeg c root = 2 ∧
      (∀ k : Nat, ∀ a : Bool, k < root →
        (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
        gateOutDeg c k = 1) ∧
      ((∃ leaves : List Nat, PrimaryParityTree c root leaves) ∨
       (∃ k : Nat, ∃ a b cc : Bool,
         k < root ∧
         (c.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc ∧
         gateOutDeg c k = 1 ∧
         (GateInBackwardCone c k (c.getD root GATE_DEFAULT).lhs ∨
          GateInBackwardCone c k (c.getD root GATE_DEFAULT).rhs))) := by
  obtain ⟨root, bias, hroot, hfnroot, hdegroot, hfirst⟩ :=
    L4R4PrimaryTreeExistencePartial.canonical40_has_first_branching_xor
      c hcan
  have hwf : WFFrom 0 c := hcan.1.1
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hrootC : root < c.length := by omega
  obtain ⟨hLsrc, hRsrc, _⟩ :=
    graphReduced4_sources_valid_distinct c hwf hred hrootC
  have hL :=
    primary_branch_or_cone_private_and_for_extraction
      c hcan hwf hred root hrootC hfirst
      root (by omega) (c.getD root GATE_DEFAULT).lhs hLsrc
  have hR :=
    primary_branch_or_cone_private_and_for_extraction
      c hcan hwf hred root hrootC hfirst
      root (by omega) (c.getD root GATE_DEFAULT).rhs hRsrc
  refine ⟨root, bias, hroot, hfnroot, hdegroot, hfirst, ?_⟩
  rcases hL with
    ⟨left, hleft⟩ |
    ⟨k, a, b, cc, hk, hfnk, hdegk, hconek⟩
  · rcases hR with
      ⟨right, hright⟩ |
      ⟨k, a, b, cc, hk, hfnk, hdegk, hconek⟩
    · exact Or.inl
        ⟨left ++ right,
          PrimaryParityTree.root root hrootC bias hfnroot
            (by omega) hleft hright⟩
    · exact Or.inr
        ⟨k, a, b, cc, hk, hfnk, hdegk, Or.inr hconek⟩
  · exact Or.inr
      ⟨k, a, b, cc, hk, hfnk, hdegk, Or.inl hconek⟩

/-- The small residual if the clean first-root tree has only two leaves. -/
def R4TwoLeafFirstRootResidual40 (c : Circuit) : Prop :=
  ∃ root : Nat, ∃ bias : Bool, ∃ i j : Nat,
    root + 1 < c.length ∧
    (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias ∧
    gateOutDeg c root = 2 ∧
    (∀ k : Nat, ∀ a : Bool, k < root →
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
      gateOutDeg c k = 1) ∧
    i < 4 ∧ j < 4 ∧ i ≠ j ∧
    (c.getD root GATE_DEFAULT).lhs = .inp i ∧
    (c.getD root GATE_DEFAULT).rhs = .inp j

/-- The substantial residual: the first branching root has an operand cone
    containing a private AND of two nonconstant, pointwise-distinct primary
    parity signals. -/
def R4IndependentConeANDResidual40 (c : Circuit) : Prop :=
  ∃ root : Nat, ∃ bias : Bool, ∃ w : Wire,
    root + 1 < c.length ∧
    (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias ∧
    gateOutDeg c root = 2 ∧
    Source4Before root w ∧
    (w = (c.getD root GATE_DEFAULT).lhs ∨
     w = (c.getD root GATE_DEFAULT).rhs) ∧
    ∃ k : Nat, ∃ a b cc : Bool,
      ∃ left right : List Nat, ∃ deltaL deltaR outBias : Bool,
        k < root ∧
        (c.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc ∧
        gateOutDeg c k = 1 ∧
        GateInBackwardCone c k w ∧
        PrimaryParityBranch c (c.getD k GATE_DEFAULT).lhs left ∧
        PrimaryParityBranch c (c.getD k GATE_DEFAULT).rhs right ∧
        (2 ≤ left.length ∨ 2 ≤ right.length) ∧
        (∀ x : Nat → Bool,
          computedWire c x (.gate k) =
            xor
              (and
                (xor (primaryParityValue x left) deltaL)
                (xor (primaryParityValue x right) deltaR))
              outBias) ∧
        (¬ ∃ v : Bool, ∀ x : Nat → Bool,
          primaryParityValue x left = v) ∧
        (¬ ∃ v : Bool, ∀ x : Nat → Bool,
          primaryParityValue x right = v) ∧
        (¬ ∀ x : Nat → Bool,
          primaryParityValue x left = primaryParityValue x right)

/-- Main reduction for primary extraction. A canonical no-input-AND circuit
    either already supplies the requested >=3-leaf selected tree, or lands in
    one of the two explicit residual shapes above. -/
theorem canonical40_primary_extraction_or_two_residuals
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c) :
    (∃ T : SelectedPrimaryParityTree c, 3 ≤ T.leaves.length) ∨
    R4TwoLeafFirstRootResidual40 c ∨
    R4IndependentConeANDResidual40 c := by
  obtain ⟨root, bias, hroot, hfnroot, hdegroot, hfirst, hcases⟩ :=
    canonical40_first_root_tree_or_cone_private_and c hcan
  have hrootC : root < c.length := by omega
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨hLsrc, hRsrc, hdistinct⟩ :=
    graphReduced4_sources_valid_distinct c hcan.1.1 hred hrootC
  rcases hcases with ⟨leaves, htree⟩ | hcone
  · have htwo : 2 ≤ leaves.length := by
      cases htree with
      | root hk a hfn hbranch hL hR =>
          have hposL := primary_branch_length_pos hL
          have hposR := primary_branch_length_pos hR
          simp only [List.length_append]
          omega
    by_cases hthree : 3 ≤ leaves.length
    · exact Or.inl ⟨⟨root, leaves, htree⟩, hthree⟩
    · have hlen2 : leaves.length = 2 := by omega
      obtain ⟨i, j, hi, hj, hLi, hRj⟩ :=
        primary_tree_two_leaf_input_shape htree hlen2
      have hij : i ≠ j := by
        intro heq
        apply hdistinct
        rw [hLi, hRj, heq]
      exact Or.inr (Or.inl
        ⟨root, bias, i, j, hroot, hfnroot, hdegroot, hfirst,
          hi, hj, hij, hLi, hRj⟩)
  · rcases hcone with
      ⟨k0, a0, b0, cc0, hk0, hfn0, hdeg0, hside⟩
    rcases hside with hleftcone | hrightcone
    · obtain ⟨k, a, b, cc, left, right, deltaL, deltaR, outBias,
        hk, hfnk, hdegk, hconek, hL, hR, hlen, hsem,
        hnotL, hnotR, hne⟩ :=
        minimal_cone_and_semantic_independent_operands
          c hcan hnoAnd root hrootC hfirst
          (c.getD root GATE_DEFAULT).lhs hLsrc
          ⟨k0, a0, b0, cc0, hk0, hfn0, hleftcone⟩
      exact Or.inr (Or.inr
        ⟨root, bias, (c.getD root GATE_DEFAULT).lhs,
          hroot, hfnroot, hdegroot, hLsrc, Or.inl rfl,
          k, a, b, cc, left, right, deltaL, deltaR, outBias,
          hk, hfnk, hdegk, hconek, hL, hR, hlen, hsem,
          hnotL, hnotR, hne⟩)
    · obtain ⟨k, a, b, cc, left, right, deltaL, deltaR, outBias,
        hk, hfnk, hdegk, hconek, hL, hR, hlen, hsem,
        hnotL, hnotR, hne⟩ :=
        minimal_cone_and_semantic_independent_operands
          c hcan hnoAnd root hrootC hfirst
          (c.getD root GATE_DEFAULT).rhs hRsrc
          ⟨k0, a0, b0, cc0, hk0, hfn0, hrightcone⟩
      exact Or.inr (Or.inr
        ⟨root, bias, (c.getD root GATE_DEFAULT).rhs,
          hroot, hfnroot, hdegroot, hRsrc, Or.inr rfl,
          k, a, b, cc, left, right, deltaL, deltaR, outBias,
          hk, hfnk, hdegk, hconek, hL, hR, hlen, hsem,
          hnotL, hnotR, hne⟩)

end L4R4PrimaryExtractionProgress
