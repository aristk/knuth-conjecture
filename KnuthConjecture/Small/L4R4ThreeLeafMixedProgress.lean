import KnuthConjecture.Small.L4R4ThreeLeafRoot

set_option autoImplicit false
namespace L4R4ThreeLeafMixedProgress
open R1Star
open CircuitTwoBadBridge
open L4Parity
open L4Canonical
open L4R4PrimaryTree

open L4R4ThreeLeafRoot

def primaryParityValue
    (x : Nat → Bool) : List Nat → Bool
  | [] => false
  | i :: rest =>
      xor (x i) (primaryParityValue x rest)

theorem xor_assoc4
    (a b c : Bool) :
    xor (xor a b) c =
      xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem primaryParityValue_append
    (x : Nat → Bool)
    (xs ys : List Nat) :
    primaryParityValue x (xs ++ ys) =
      xor
        (primaryParityValue x xs)
        (primaryParityValue x ys) := by
  induction xs with
  | nil =>
      simp [primaryParityValue]
  | cons a rest ih =>
      simp only [List.cons_append, primaryParityValue]
      rw [ih]
      exact
        (xor_assoc4
          (x a)
          (primaryParityValue x rest)
          (primaryParityValue x ys)).symm

theorem xor_node_normalize
    (l r bl br a : Bool) :
    xor
        (xor (xor l bl) (xor r br))
        a =
      xor
        (xor l r)
        (xor (xor bl br) a) := by
  cases l <;> cases r <;>
    cases bl <;> cases br <;>
    cases a <;> rfl

/-- Shared gate-unfolding step behind both `PrimaryParityBranch.computes_parity`'s
    node case and `PrimaryParityTree.computes_parity`'s root case: combining two
    already-known child parities across one XOR-like gate. -/
private theorem gate_parity_combine
    {c : Circuit}
    (hwf : WFFrom 0 c)
    {k : Nat} (hk : k < c.length)
    {a : Bool}
    (hfn : (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a)
    {leavesL leavesR : List Nat} {biasL biasR : Bool}
    (hsemL :
      ∀ x : Nat → Bool,
        computedWire c x (c.getD k GATE_DEFAULT).lhs =
          xor (primaryParityValue x leavesL) biasL)
    (hsemR :
      ∀ x : Nat → Bool,
        computedWire c x (c.getD k GATE_DEFAULT).rhs =
          xor (primaryParityValue x leavesR) biasR) :
    ∀ x : Nat → Bool,
      computedWire c x (.gate k) =
        xor
          (primaryParityValue x (leavesL ++ leavesR))
          (xor (xor biasL biasR) a) := by
  intro x
  rw [CircuitTwoBadBridge.computedWire_gate]
  rw [gateValue_eval c (by simpa [WF] using hwf) x hk]
  rw [hfn]
  change
    xor
        (xor
          (computedWire c x
            (c.getD k GATE_DEFAULT).lhs)
          (computedWire c x
            (c.getD k GATE_DEFAULT).rhs))
        a =
      xor
        (primaryParityValue x
          (_ ++ _))
        (xor (xor biasL biasR) a)
  rw [hsemL x, hsemR x,
      primaryParityValue_append]
  exact
    xor_node_normalize
      (primaryParityValue x _)
      (primaryParityValue x _)
      biasL biasR a

theorem PrimaryParityBranch.computes_parity
    {c : Circuit}
    (hwf : WFFrom 0 c)
    {w : Wire}
    {leaves : List Nat}
    (h : PrimaryParityBranch c w leaves) :
    ∃ bias : Bool,
      ∀ x : Nat → Bool,
        computedWire c x w =
          xor
            (primaryParityValue x leaves)
            bias := by
  induction h with
  | leaf i hi =>
      refine ⟨false, ?_⟩
      intro x
      simp [primaryParityValue, computedWire, getWire]
  | node k hk a hfn hprivate hL hR ihL ihR =>
      rcases ihL with ⟨biasL, hsemL⟩
      rcases ihR with ⟨biasR, hsemR⟩
      exact
        ⟨xor (xor biasL biasR) a,
          gate_parity_combine hwf hk hfn hsemL hsemR⟩

def oneAgainst4
    (j : Nat) (bj t : Bool) :
    Nat → Bool :=
  fun k =>
    if k = j then bj else t

theorem MOD40_oneAgainst_flip
    (j : Nat)
    (hj : j < 4)
  (t : Bool) :
    MOD 3 0 4 (oneAgainst4 j false t) ≠
      MOD 3 0 4 (oneAgainst4 j true t) := by
  cases j with
  | zero =>
      cases t <;>
        simp [oneAgainst4, MOD, popcountBelow, List.range_succ,
          List.countP_nil]
  | succ j =>
      cases j with
      | zero =>
          cases t <;>
            simp [oneAgainst4, MOD, popcountBelow, List.range_succ,
              List.countP_nil]
      | succ j =>
          cases j with
          | zero =>
              cases t <;>
                simp [oneAgainst4, MOD, popcountBelow, List.range_succ,
                  List.countP_nil]
          | succ j =>
              cases j with
              | zero =>
                  cases t <;>
                    simp [oneAgainst4, MOD, popcountBelow, List.range_succ,
                      List.countP_nil]
              | succ j =>
                  exfalso
                  omega

end L4R4ThreeLeafMixedProgress
