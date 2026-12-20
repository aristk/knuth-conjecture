import KnuthConjecture.Small.L4R3Antichain
import KnuthConjecture.Small.L4R4ConeANDLocalization

set_option autoImplicit false
namespace L4R4ConeANDSemanticEscape
open L4Canonical
open L4Parity
open L4R4PrimaryTree
open L4R4ConeANDLocalization
open L4ActualGraphCounts
open L4FormulaUnrollBridge

/-- A Boolean `all` property holds at each member of the list. -/
theorem all_true_at_member
    {α : Type} (xs : List α) (f : α → Bool) (a : α)
    (hall : xs.all f = true) (ha : a ∈ xs) : f a = true := by
  induction xs with
  | nil =>
      cases ha
  | cons b bs ih =>
      have hb : f b = true := by
        cases hfb : f b with
        | false =>
            simp [List.all, hfb] at hall
        | true =>
            rfl
      have hbs : bs.all f = true := by
        simpa [List.all, hb] using hall
      rcases List.mem_cons.mp ha with heq | hmem
      · simpa [heq] using hb
      · exact ih hbs hmem

/-- At every actual gate position, `NoInputAND` excludes the direct
    input-input AND configuration. -/
theorem no_input_and_at
    (c : Circuit) (hnoAnd : NoInputAND c)
    (k : Nat) (hk : k < c.length) :
    isInputANDGateB (c.getD k GATE_DEFAULT) = false := by
  have hmem : k ∈ List.range c.length := by
    simp [hk]
  have hall :
      (List.range c.length).all
        (fun p => !(isInputANDGateB (c.getD p GATE_DEFAULT))) = true :=
    hnoAnd
  have hgood := all_true_at_member
    (List.range c.length)
    (fun p => !(isInputANDGateB (c.getD p GATE_DEFAULT)))
    k hall hmem
  cases hflag : isInputANDGateB (c.getD k GATE_DEFAULT) with
  | false =>
      rfl
  | true =>
      rw [hflag] at hgood
      simp at hgood

/-- A valid source is either an input among the first four, or an
    earlier gate. In particular it cannot be a constant or a future gate. -/
theorem source4Before_shape
    (q : Nat) (w : Wire) (h : Source4Before q w) :
    (∃ i : Nat, i < 4 ∧ w = .inp i) ∨
    (∃ p : Nat, p < q ∧ w = .gate p) := by
  cases h with
  | inp i hi =>
      exact Or.inl ⟨i, hi, rfl⟩
  | gate p hp =>
      exact Or.inr ⟨p, hp, rfl⟩

/-- An actual, graph-reduced AND gate has an earlier gate among its
    immediate operands when direct input-input ANDs are forbidden. -/
theorem no_input_and_has_gate_operand
    (c : Circuit) (hnoAnd : NoInputAND c)
    (k : Nat) (hk : k < c.length)
    (hfn : ∃ a b cc : Bool,
      (c.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hL : Source4Before k (c.getD k GATE_DEFAULT).lhs)
    (hR : Source4Before k (c.getD k GATE_DEFAULT).rhs) :
    (∃ p : Nat, p < k ∧
      (c.getD k GATE_DEFAULT).lhs = .gate p) ∨
    (∃ p : Nat, p < k ∧
      (c.getD k GATE_DEFAULT).rhs = .gate p) := by
  obtain ⟨a, b, cc, hfn⟩ := hfn
  rcases source4Before_shape k _ hL with
    ⟨i, hi, hLi⟩ | ⟨p, hp, hLp⟩
  · rcases source4Before_shape k _ hR with
      ⟨j, hj, hRj⟩ | ⟨p, hp, hRp⟩
    · have hbad : isInputANDGateB (c.getD k GATE_DEFAULT) = true := by
        unfold isInputANDGateB
        rw [hfn, hLi, hRj]
      have hgood := no_input_and_at c hnoAnd k hk
      rw [hbad] at hgood
      cases hgood
    · exact Or.inr ⟨p, hp, hRp⟩
  · exact Or.inl ⟨p, hp, hLp⟩

/-- Transitivity of the syntactic backward-cone relation, through an
    intermediate gate output. -/
theorem cone_through_gate
    (c : Circuit) (p m : Nat) (w : Wire)
    (hpm : GateInBackwardCone c p (.gate m))
    (hmw : GateInBackwardCone c m w) :
    GateInBackwardCone c p w := by
  induction hmw with
  | here =>
      exact hpm
  | gate_l q _ ih =>
      exact GateInBackwardCone.gate_l q ih
  | gate_r q _ ih =>
      exact GateInBackwardCone.gate_r q ih

end L4R4ConeANDSemanticEscape
