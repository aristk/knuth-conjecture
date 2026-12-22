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
  have : k < 3 := by
    rcases List.mem_cons.mp hk with rfl | hk
    · omega
    rcases List.mem_cons.mp hk with rfl | hk
    · omega
    rcases List.mem_cons.mp hk with rfl | hk
    · omega
    · cases hk
  show x (clampIn k) = x k
  rw [clampIn_id this]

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

/-- A property holding at some `input3` triple holds at some `Nat → Bool`. -/
theorem exists_of_input3 {P : (Nat → Bool) → Prop}
    (h : ∃ a b c : Bool, P (input3 a b c)) : ∃ x, P x := by
  obtain ⟨a, b, c, hp⟩ := h
  exact ⟨input3 a b c, hp⟩

/-- `MOD 3 r 3` is neither constant nor a projection `±x_i` for `i < 3`.
    Both halves of the output-gate argument reduce to this. -/
theorem mod3_3_not_const_nor_proj (r : Nat) (hr : r < 3) :
    (∀ b : Bool, ∃ x : Nat → Bool, MOD 3 r 3 x ≠ b) ∧
    (∀ (i : Nat) (s : Bool), i < 3 →
      ∃ x : Nat → Bool, MOD 3 r 3 x ≠ xor (x i) s) := by
  -- `r` and `i` have to be made CONCRETE before `decide`: quantified over
  -- all of `Nat` the statement carries no `Decidable` instance, even though
  -- every instance of it is a finite check on eight points.
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  constructor
  · intro b
    rcases hr' with rfl | rfl | rfl <;>
      exact exists_of_input3 (by cases b <;> decide)
  · intro i s hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hr' with rfl | rfl | rfl <;> rcases hi' with rfl | rfl | rfl <;>
      exact exists_of_input3 (by cases s <;> decide)

/-- **Step 1, the output gate.**  A constant operand on the LAST gate also
    shortens the circuit -- but by truncation, not deletion.

    Correcting an earlier guess: no `repolarizeAt` is needed here.  The worry
    was that flipping the surviving gate's bias would break its OTHER
    readers; truncation DISCARDS those readers, since they all sit above it.
    `truncBias` does both at once. -/
theorem mod3_3_not_proj_any (r : Nat) (hr : r < 3) (i : Nat) (s : Bool) :
    ∃ x : Nat → Bool, MOD 3 r 3 x ≠ xor (x i) s := by
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  by_cases hi : i < 3
  · have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hr' with rfl | rfl | rfl <;> rcases hi' with rfl | rfl | rfl <;>
      exact exists_of_input3 (by cases s <;> decide)
  · -- `input3` is false past position 2, so the projection degenerates to the
    -- constant `s`, and non-constancy finishes it.  This is why the output
    -- case needs NO hypothesis bounding the input indices.
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩
    -- `input3 _ _ _ (m+3)` IS `false`, but only after an explicit rewrite:
    -- the elaborator will not unfold it inside the goal, so `decide` sees a
    -- free `m` and refuses.
    have hf : ∀ a b c : Bool, input3 a b c (m + 3) = false := fun _ _ _ => rfl
    rcases hr' with rfl | rfl | rfl <;>
      refine exists_of_input3 ?_ <;>
      simp only [hf] <;>
      cases s <;> decide
