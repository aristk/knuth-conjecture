import KnuthConjecture.Small.InputWeight
import KnuthConjecture.Foundations.GateEliminationFunctional
import KnuthConjecture.Small.L3

open L3

/-- The collapse map: identity on `{0,1,2}`, everything else to `0`. -/
def clampIn (i : Nat) : Nat := if i < 3 then i else 0

theorem clampIn_id {m : Nat} (h : m < 3) : clampIn m = m := by
  unfold clampIn; rw [ite_eq_left h]

/-- `MOD 3 r 3` is unchanged by the collapse: it reads only `x 0, x 1, x 2`,
    and `clampIn` fixes those. -/
theorem mod3_3_clampIn (r : Nat) (x : Nat → Bool) :
    MOD 3 r 3 (fun m => x (clampIn m)) = MOD 3 r 3 x := by
  refine mod3_3_hindep r _ x (fun k hk => ?_)
  have hi : k < 3 := List.mem_range.mp hk
  exact congrArg x (clampIn_id hi)

/-- A gate one of whose operands is `Wire.const` computes a function of its
    OTHER operand alone, hence is either constant or `xor` of that operand --
    which is exactly `DegenAllX`, the hypothesis
    `eliminate_degenerate_full_allX` consumes.

    The side conditions of `DegenAllX`'s second disjunct come free from
    well-formedness: `wireRefOk p` says a `Wire.gate k` operand of gate `p`
    has `k < p`, giving both `k <= p` and `z ≠ Wire.gate p`. -/
theorem const_operand_degenAllX {c : Circuit} (hwf : WFFrom 0 c) (p : Nat)
    (hp : p < c.length)
    (hconst : (∃ b, (c.get ⟨p, hp⟩).lhs = Wire.const b) ∨
              (∃ b, (c.get ⟨p, hp⟩).rhs = Wire.const b)) :
    DegenAllX c p := by
  obtain ⟨hl, hr⟩ := WFFrom_get 0 c hwf p hp
  have side : ∀ (z : Wire), wireRefOk p z →
      (∀ k, z = Wire.gate k → k ≤ p) ∧ z ≠ Wire.gate p := by
    intro z hz
    cases z with
    | inp i =>
        refine ⟨?_, ?_⟩
        · intro k hk; cases hk
        · intro hk; cases hk
    | const b =>
        refine ⟨?_, ?_⟩
        · intro k hk; cases hk
        · intro hk; cases hk
    | gate k =>
        have hk : k < p := hz
        refine ⟨?_, ?_⟩
        · intro k' hk'; cases hk'; omega
        · intro hk'; cases hk'; omega
  simp only [Nat.zero_add] at hl hr
  rcases hconst with ⟨b, hb⟩ | ⟨b, hb⟩
  · -- lhs is the constant: fix it and vary the rhs
    rcases evalGate_degenerate (c.get ⟨p, hp⟩).fn b with ⟨v, hv⟩ | ⟨s, hs⟩
    · exact Or.inl ⟨v, fun x => by
        rw [runCircuitAux_getD_self x c hwf p hp, hb]; exact hv _⟩
    · obtain ⟨hle, hne⟩ := side _ hr
      exact Or.inr ⟨(c.get ⟨p, hp⟩).rhs, s, hle, hne, fun x => by
        rw [runCircuitAux_getD_self x c hwf p hp, hb]; exact hs _⟩
  · -- rhs is the constant: fix it and vary the lhs
    rcases evalGate_degenerate_second (c.get ⟨p, hp⟩).fn b with ⟨v, hv⟩ | ⟨s, hs⟩
    · exact Or.inl ⟨v, fun x => by
        rw [runCircuitAux_getD_self x c hwf p hp, hb]; exact hv _⟩
    · obtain ⟨hle, hne⟩ := side _ hl
      exact Or.inr ⟨(c.get ⟨p, hp⟩).lhs, s, hle, hne, fun x => by
        rw [runCircuitAux_getD_self x c hwf p hp, hb]; exact hs _⟩

/-- Changing another coordinate separates MOD 3 from any literal,
even if the literal names a coordinate outside the first three. -/
theorem mod3_3_not_proj_any (r : Nat) (_hr : r < 3) (i : Nat) (s : Bool) :
    ∃ x : Nat → Bool, MOD 3 r 3 x ≠ xor (x i) s :=
  KnuthMenuLemmas.MOD3_not_proj r 3 (by decide) i s

theorem mod3_3_not_const_nor_proj (r : Nat) (hr : r < 3) :
    (∀ b : Bool, ∃ x : Nat → Bool, MOD 3 r 3 x ≠ b) ∧
    (∀ (i : Nat) (s : Bool), i < 3 →
      ∃ x : Nat → Bool, MOD 3 r 3 x ≠ xor (x i) s) :=
  ⟨KnuthMenuLemmas.MOD3_not_const r 3 (by decide), fun i s _ => mod3_3_not_proj_any r hr i s⟩
