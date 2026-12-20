import KnuthConjecture.Small.L4Canonical
import KnuthConjecture.Small.L4GraphReducedMinimal
import KnuthConjecture.Small.R1Star

set_option autoImplicit false
namespace L4Parity
open R1Star
open L4R3ReplaceGateAt
open L4GraphReducedMinimal

/-- If `N` reads input `k` and a gate `g` whose value is always the enabling
    value `!b`, then `N` is an affine copy of input `k`. -/
theorem enabling_operand_forces_degenerate
    (c : Circuit)
    (hwf : WFFrom 0 c)
    {n g k : Nat} {a b cc : Bool}
    (hn : n < c.length)
    (hnFn :
      (c.getD n GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hnL :
      (c.getD n GATE_DEFAULT).lhs = Wire.inp k)
    (hnR :
      (c.getD n GATE_DEFAULT).rhs = Wire.gate g)
    (hG :
      ∀ x : Nat → Bool, gateValue c x g = !b) :
    DegenAllX c n := by

  have hand_eval :
      ∀ v : Bool,
        evalGate (.andLike a b cc) v (!b) =
          xor v (xor a cc) := by
    intro v
    cases a <;> cases b <;> cases cc <;>
      cases v <;> rfl

  unfold DegenAllX
  right
  refine ⟨Wire.inp k, xor a cc, ?_, ?_, ?_⟩

  · intro q h
    cases h

  · intro h
    cases h

  · intro x

    have hlocal :
        (runCircuitAux x [] c).getD n false =
          evalGate (.andLike a b cc)
            (x k) (gateValue c x g) := by
      simpa only [
        hnFn, hnL, hnR,
        computedWireFrom,
        List.nil_append,
        getWire,
        gateValue
      ] using
        (L4R3ReplaceGateAt.runCircuitAux_getD_local
          x [] c hwf hn)

    calc
      (runCircuitAux x [] c).getD n false =
          evalGate (.andLike a b cc)
            (x k) (gateValue c x g) := hlocal
      _ = xor (x k) (xor a cc) := by
        rw [hG x]
        exact hand_eval (x k)
      _ = xor
            (getWire x (runCircuitAux x [] c)
              (Wire.inp k))
            (xor a cc) := rfl

/-- The enabling value cannot hold at every input in a length-minimal
    circuit whose `N` is internal. -/
theorem enabling_operand_everywhere_impossible
    (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 0 4) c)
    {n g k : Nat} {a b cc : Bool}
    (hn : n < c.length)
    (hnInternal : n + 1 < c.length)
    (hnFn :
      (c.getD n GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hnL :
      (c.getD n GATE_DEFAULT).lhs = Wire.inp k)
    (hnR :
      (c.getD n GATE_DEFAULT).rhs = Wire.gate g)
    (hG :
      ∀ x : Nat → Bool, gateValue c x g = !b) :
    False := by

  have hdeg : DegenAllX c n :=
    enabling_operand_forces_degenerate
      c hmin.wf hn hnFn hnL hnR hG

  exact L4GraphReducedMinimal.internal_degenerate_shortens
    hmin hn hnInternal hdeg

/-- Symmetric form: when the first operand is constantly enabling, an
    `andLike` gate reading input `k` on the right is an affine copy of `k`. -/
theorem enabling_left_operand_forces_degenerate
    (c : Circuit)
    (hwf : WFFrom 0 c)
    {n g k : Nat} {a b cc : Bool}
    (hn : n < c.length)
    (hnFn :
      (c.getD n GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hnL :
      (c.getD n GATE_DEFAULT).lhs = Wire.gate g)
    (hnR :
      (c.getD n GATE_DEFAULT).rhs = Wire.inp k)
    (hG :
      ∀ x : Nat → Bool, gateValue c x g = !a) :
    DegenAllX c n := by

  have hand_eval :
      ∀ v : Bool,
        evalGate (.andLike a b cc) (!a) v =
          xor v (xor b cc) := by
    intro v
    cases a <;> cases b <;> cases cc <;> cases v <;> rfl

  unfold DegenAllX
  right
  refine ⟨Wire.inp k, xor b cc, ?_, ?_, ?_⟩

  · intro q h
    cases h

  · intro h
    cases h

  · intro x

    have hlocal :
        (runCircuitAux x [] c).getD n false =
          evalGate (.andLike a b cc)
            (gateValue c x g) (x k) := by
      simpa only [
        hnFn, hnL, hnR,
        computedWireFrom,
        List.nil_append,
        getWire,
        gateValue
      ] using
        (L4R3ReplaceGateAt.runCircuitAux_getD_local
          x [] c hwf hn)

    calc
      (runCircuitAux x [] c).getD n false =
          evalGate (.andLike a b cc)
            (gateValue c x g) (x k) := hlocal
      _ = xor (x k) (xor b cc) := by
        rw [hG x]
        exact hand_eval (x k)
      _ = xor
            (getWire x (runCircuitAux x [] c)
              (Wire.inp k))
            (xor b cc) := rfl

/-- The left-operand version of the enabling condition also makes an
    internal degree-one AND consumer degenerate, contradicting minimality. -/
theorem enabling_left_operand_everywhere_impossible
    (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 0 4) c)
    {n g k : Nat} {a b cc : Bool}
    (hn : n < c.length)
    (hnInternal : n + 1 < c.length)
    (hnFn :
      (c.getD n GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hnL :
      (c.getD n GATE_DEFAULT).lhs = Wire.gate g)
    (hnR :
      (c.getD n GATE_DEFAULT).rhs = Wire.inp k)
    (hG :
      ∀ x : Nat → Bool, gateValue c x g = !a) :
    False := by

  have hdeg : DegenAllX c n :=
    enabling_left_operand_forces_degenerate
      c hmin.wf hn hnFn hnL hnR hG

  exact L4GraphReducedMinimal.internal_degenerate_shortens
    hmin hn hnInternal hdeg

end L4Parity
