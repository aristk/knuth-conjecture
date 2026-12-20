import KnuthConjecture.Small.L3PairFix

/-- `C` computes `MOD 3 r n` and no circuit for it is shorter. -/
def OptimalFor (n r : Nat) (C : B2Circuit) : Prop :=
  C.WF ∧ (∀ x, C.output x = MOD 3 r n x) ∧
    ∀ D : B2Circuit, D.WF → (∀ x, D.output x = MOD 3 r n x) →
      C.gates.length ≤ D.gates.length

/-- `push_neg` by hand: failing to be optimal produces a strictly shorter
    circuit.  Both `Classical.byContradiction`s are needed -- one to get the
    witness out of the negated `forall`, one to turn `not (<=)` into `<`. -/
theorem exists_shorter_of_not_optimal (n r : Nat) (C : B2Circuit)
    (h : ¬ ∀ D : B2Circuit, D.WF → (∀ x, D.output x = MOD 3 r n x) →
      C.gates.length ≤ D.gates.length) :
    ∃ D : B2Circuit, D.WF ∧ (∀ x, D.output x = MOD 3 r n x) ∧
      D.gates.length < C.gates.length := by
  apply Classical.byContradiction
  intro hcon
  refine h (fun D hwfD hcD => ?_)
  apply Classical.byContradiction
  intro hle
  exact hcon ⟨D, hwfD, hcD, by omega⟩

theorem exists_optimal_le_aux (n r : Nat) :
    ∀ (fuel : Nat) (C : B2Circuit), C.gates.length ≤ fuel → C.WF →
      (∀ x, C.output x = MOD 3 r n x) →
      ∃ C₀ : B2Circuit, OptimalFor n r C₀ ∧ C₀.gates.length ≤ C.gates.length
  | 0, C, hf, hwf, hc =>
      ⟨C, ⟨hwf, hc, fun _ _ _ => by omega⟩, Nat.le_refl _⟩
  | fuel + 1, C, hf, hwf, hc => by
      by_cases hopt : ∀ D : B2Circuit, D.WF → (∀ x, D.output x = MOD 3 r n x) →
          C.gates.length ≤ D.gates.length
      · exact ⟨C, ⟨hwf, hc, hopt⟩, Nat.le_refl _⟩
      · obtain ⟨D, hwfD, hcD, hlt⟩ := exists_shorter_of_not_optimal n r C hopt
        obtain ⟨C₀, hopt₀, hle₀⟩ :=
          exists_optimal_le_aux n r fuel D (by omega) hwfD hcD
        exact ⟨C₀, hopt₀, by omega⟩

/-- **Optima exist.**  Any circuit for `MOD 3 r n` dominates an optimal
    one.  This is the fact that makes the weak contract a genuine
    weakening: a hypothesis about one chosen optimum still says something
    about every circuit. -/
theorem exists_optimal_le (n r : Nat) (C : B2Circuit) (hwf : C.WF)
    (hc : ∀ x, C.output x = MOD 3 r n x) :
    ∃ C₀ : B2Circuit, OptimalFor n r C₀ ∧ C₀.gates.length ≤ C.gates.length :=
  exists_optimal_le_aux n r C.gates.length C (Nat.le_refl _) hwf hc
