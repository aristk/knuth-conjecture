import KnuthConjecture.Charts.FixInputDegenerate
import KnuthConjecture.Foundations.GateEliminationStep

open ValidateWeightedGENormalization

/-- **A gate reading ONE wire twice is degenerate.** A summation gate is
    then the constant `a` (`v ⊕ v ⊕ a`); a multiplication gate is the
    constant `s` when its two biases differ (the operands are
    complementary, so the `and` is `false`) and the signed copy
    `v ⊕ (p ⊕ s)` when they agree. Same dichotomy as
    `evalGate_degenerate`, so the same two eliminators serve. -/
theorem evalGate_diag_degenerate (g : GateFn) :
    (∃ b, ∀ v, evalGate g v v = b) ∨ (∃ s, ∀ v, evalGate g v v = xor v s) := by
  cases g with
  | xorLike a => exact Or.inl ⟨a, fun v => by cases v <;> cases a <;> rfl⟩
  | andLike p q s =>
    by_cases hpq : p = q
    · subst hpq
      exact Or.inr ⟨xor p s, fun v => by cases v <;> cases p <;> cases s <;> rfl⟩
    · have hq : q = !p := by cases p <;> cases q <;> simp_all
      subst hq
      exact Or.inl ⟨s, fun v => by cases v <;> cases p <;> cases s <;> rfl⟩

/-- Clause 1's trigger, either side, fed to the eliminator above. -/
theorem degenerate_of_const_operand (c : Circuit) (hwf : WF c) (p : Nat) (hp : p < c.length)
    (b : Bool) (hside : (c.get ⟨p, hp⟩).lhs = Wire.const b ∨ (c.get ⟨p, hp⟩).rhs = Wire.const b) :
    ∃ z : Wire, ((c.get ⟨p, hp⟩).lhs = z ∨ (c.get ⟨p, hp⟩).rhs = z) ∧
      ((∃ b', ∀ x, (runCircuitAux x [] c).getD p false = b') ∨
       (∃ sgn, ∀ x, (runCircuitAux x [] c).getD p false
          = xor (getWire x (runCircuitAux x [] c) z) sgn)) := by
  rcases hside with h | h
  · refine ⟨(c.get ⟨p, hp⟩).rhs, Or.inr rfl, ?_⟩
    have hval : ∀ x, (runCircuitAux x [] c).getD p false
        = evalGate (c.get ⟨p, hp⟩).fn b (getWire x (runCircuitAux x [] c) (c.get ⟨p, hp⟩).rhs) := by
      intro x
      have hv := runCircuitAux_getD_eq_evalGate c hwf x p hp
      rw [h] at hv
      simpa only [getWire] using hv
    rcases evalGate_degenerate (c.get ⟨p, hp⟩).fn b with ⟨b', hb'⟩ | ⟨sgn, hsgn⟩
    · exact Or.inl ⟨b', fun x => by rw [hval x]; exact hb' _⟩
    · exact Or.inr ⟨sgn, fun x => by rw [hval x]; exact hsgn _⟩
  · refine ⟨(c.get ⟨p, hp⟩).lhs, Or.inl rfl, ?_⟩
    have hval : ∀ x, (runCircuitAux x [] c).getD p false
        = evalGate (c.get ⟨p, hp⟩).fn (getWire x (runCircuitAux x [] c) (c.get ⟨p, hp⟩).lhs) b := by
      intro x
      have hv := runCircuitAux_getD_eq_evalGate c hwf x p hp
      rw [h] at hv
      simpa only [getWire] using hv
    rcases evalGate_degenerate_second (c.get ⟨p, hp⟩).fn b with ⟨b', hb'⟩ | ⟨sgn, hsgn⟩
    · exact Or.inl ⟨b', fun x => by rw [hval x]; exact hb' _⟩
    · exact Or.inr ⟨sgn, fun x => by rw [hval x]; exact hsgn _⟩

/-- Clause 2's trigger, fed to the same eliminator. -/
theorem degenerate_of_diag (c : Circuit) (hwf : WF c) (p : Nat) (hp : p < c.length)
    (hdiag : (c.get ⟨p, hp⟩).lhs = (c.get ⟨p, hp⟩).rhs) :
    ∃ z : Wire, ((c.get ⟨p, hp⟩).lhs = z ∨ (c.get ⟨p, hp⟩).rhs = z) ∧
      ((∃ b', ∀ x, (runCircuitAux x [] c).getD p false = b') ∨
       (∃ sgn, ∀ x, (runCircuitAux x [] c).getD p false
          = xor (getWire x (runCircuitAux x [] c) z) sgn)) := by
  refine ⟨(c.get ⟨p, hp⟩).rhs, Or.inr rfl, ?_⟩
  have hval : ∀ x, (runCircuitAux x [] c).getD p false
      = evalGate (c.get ⟨p, hp⟩).fn (getWire x (runCircuitAux x [] c) (c.get ⟨p, hp⟩).rhs)
          (getWire x (runCircuitAux x [] c) (c.get ⟨p, hp⟩).rhs) := by
    intro x
    have hv := runCircuitAux_getD_eq_evalGate c hwf x p hp
    rw [hdiag] at hv
    exact hv
  rcases evalGate_diag_degenerate (c.get ⟨p, hp⟩).fn with ⟨b', hb'⟩ | ⟨sgn, hsgn⟩
  · exact Or.inl ⟨b', fun x => by rw [hval x]; exact hb' _⟩
  · exact Or.inr ⟨sgn, fun x => by rw [hval x]; exact hsgn _⟩
