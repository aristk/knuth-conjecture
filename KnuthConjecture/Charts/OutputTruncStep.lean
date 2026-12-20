import KnuthConjecture.Charts.InvariantRecursionBelow
import KnuthConjecture.Foundations.GateEliminationOutputXor

open ValidateWeightedGENormalization

/-- Truncation never revives an input: every surviving gate is either a
    gate of the kept prefix or the re-pointed gate, whose wires are the
    original's. -/
theorem referencesInput_truncBias_imp (c : Circuit) (z : Nat) (hz : z < c.length) (t : Bool)
    (k : Nat) (hk : referencesInput (truncBias z t (c.get ⟨z, hz⟩) c) k = true) :
    referencesInput c k = true := by
  unfold referencesInput at hk
  unfold truncBias at hk
  rw [List.any_eq_true] at hk
  obtain ⟨gd, hmem, hgd⟩ := hk
  rw [List.mem_append] at hmem
  rcases hmem with hmem | hmem
  · exact List.any_eq_true.mpr ⟨gd, List.mem_of_mem_take hmem, hgd⟩
  · have hgd' : gd = biasGate t (c.get ⟨z, hz⟩) := by
      simpa using hmem
    refine List.any_eq_true.mpr ⟨c.get ⟨z, hz⟩, List.get_mem c ⟨z, hz⟩, ?_⟩
    rw [hgd'] at hgd
    exact hgd

/-- **Exhaustive over `B_2`.** With its first operand pinned, a gate is
    either a biased pass-through of its second operand or a constant --
    the dichotomy the whole handle rests on. `xorLike` is always the
    former; `andLike a b c` is the former when `xor b a = true` (the
    gate's own arm is enabled) and the constant `c` otherwise. -/
theorem evalGate_const_fst_dichotomy (g : GateFn) (b : Bool) :
    (∃ t, ∀ u, evalGate g b u = xor u t) ∨ (∃ k, ∀ u, evalGate g b u = k) := by
  cases g with
  | xorLike a => exact Or.inl ⟨xor b a, by intro u; cases a <;> cases b <;> cases u <;> rfl⟩
  | andLike a b' c =>
    by_cases hb : xor b a = true
    · refine Or.inl ⟨xor b' c, ?_⟩
      intro u
      cases a <;> cases b <;> cases b' <;> cases c <;> cases u <;> simp_all <;> rfl
    · refine Or.inr ⟨c, ?_⟩
      intro u
      cases a <;> cases b <;> cases b' <;> cases c <;> cases u <;> simp_all <;> rfl

/-- The same with the operands swapped. -/
theorem evalGate_const_snd_dichotomy (g : GateFn) (b : Bool) :
    (∃ t, ∀ u, evalGate g u b = xor u t) ∨ (∃ k, ∀ u, evalGate g u b = k) := by
  cases g with
  | xorLike a => exact Or.inl ⟨xor b a, by intro u; cases a <;> cases b <;> cases u <;> rfl⟩
  | andLike a b' c =>
    by_cases hb : xor b b' = true
    · refine Or.inl ⟨xor a c, ?_⟩
      intro u
      cases a <;> cases b <;> cases b' <;> cases c <;> cases u <;> simp_all <;> rfl
    · refine Or.inr ⟨c, ?_⟩
      intro u
      cases a <;> cases b <;> cases b' <;> cases c <;> cases u <;> simp_all <;> rfl
