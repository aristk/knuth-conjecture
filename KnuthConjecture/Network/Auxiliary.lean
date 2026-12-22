import KnuthConjecture.LowerBound.Marks

set_option autoImplicit false

namespace KnuthChart

open ValidateWeightedGENormalization (referencesInput)

/-- Grouping after a cut preserves the circuit on the restricted domain. -/
theorem cut_output {σ : State145} (h : Inst11 σ) (l : Signal11) {p : Nat}
    (hp : p ∈ σ.Fp) (b : Bool) {x : Nat → Bool} (hx : (cut11 σ l p b).Dom x) :
    circuitOutput (cut11 σ l p b).c x = circuitOutput σ.c x :=
  output_clean145 (sect145_pre h.pre l hp b) hx

#print axioms cut_output

/-- Prefer the phase of an accepting point. If that phase costs anything,
the opposite phase raises the potential past the affine bound. -/
theorem aux_phase {σ : State145} (h : Inst11 σ) (ha : σ.Accepting) (hq : 10 ≤ phi11 σ)
    {i p : Nat} (hi : i ∈ σ.S) (hr : i ∉ σ.Re) (hp : p ∈ σ.Fp) (ho : σ.dir p i = true) :
    ∃ b, phi11 σ ≤ phi11 (cut11 σ (input11 i) p b) ∧ (cut11 σ (input11 i) p b).Accepting := by
  obtain ⟨x, hx, hc⟩ := σ.accepting_dom.mp ha
  have hl : BoolLinearForm (input11 i) := coordinateEvaluation_boolLinear i
  by_cases good : phi11 σ ≤ phi11 (cut11 σ (input11 i) p (x i))
  · have hd := (cut_dom11 h hl hp ho (x i) x).mpr ⟨hx, rfl⟩
    exact ⟨x i, good, (State145.accepting_dom _).mpr
      ⟨x, hd, (cut_output h _ hp _ hd).trans hc⟩⟩
  · have hav := cost_input11 h hi hp ho (x i)
    rw [ite_eq_right hr] at hav
    unfold cost11 at hav
    exact ⟨!(x i), by omega, (cut_inst11 h _ hp _).accepts (by omega)⟩

#print axioms aux_phase

/-- Fixing a read coordinate removes at least one read in either phase. -/
theorem cut_read_weight {σ : State145} (h : Inst11 σ) {i p : Nat}
    (hp : p ∈ σ.Fp) (ho : σ.dir p i = true) (b : Bool) :
    vWeight37 (cut11 σ (input11 i) p b) + (if referencesInput σ.c i = true then 1 else 0)
      ≤ vWeight37 σ := by
  split
  · rename_i hread
    have hs := sect145_pre h.pre (input11 i) hp b
    exact (clean11 hs [i] (by simp) (by
      intro j hj
      rw [List.mem_singleton.mp hj]
      exact hread) (by
      intro j hj
      rw [List.mem_singleton.mp hj]
      exact cut_zero11 ho)).2.2
  · exact cut_weight11 h _ hp _

#print axioms cut_read_weight

/-- One dimension can be removed at the chosen auxiliary coordinate. -/
theorem aux_step {σ : State145} (h : Inst11 σ) (ha : σ.Accepting) (hq : 10 ≤ phi11 σ)
    {i : Nat} (hi : i ∈ σ.S) (hr : i ∉ σ.Re) :
    ∃ τ : State145, Inst11 τ ∧ τ.Accepting ∧ τ.Fp.length + 1 = σ.Fp.length ∧
      phi11 σ ≤ phi11 τ ∧
      vWeight37 τ + (if referencesInput σ.c i = true then 1 else 0) ≤ vWeight37 σ ∧
      τ.c.length = σ.c.length ∧
      (∀ x, τ.Dom x → σ.Dom x ∧ circuitOutput τ.c x = circuitOutput σ.c x) := by
  obtain ⟨p, hp, ho⟩ := h.nonzero i hi
  obtain ⟨b, hphi, hb⟩ := aux_phase h ha hq hi hr hp ho
  have hl : BoolLinearForm (input11 i) := coordinateEvaluation_boolLinear i
  refine ⟨cut11 σ (input11 i) p b, cut_inst11 h _ hp b, hb, cut_dim11 _ hp b,
    hphi, cut_read_weight h hp ho b, subCircuit_length145 _ _, ?_⟩
  exact fun x hx => ⟨((cut_dom11 h hl hp ho b x).mp hx).1, cut_output h _ hp b hx⟩

#print axioms aux_step

/-- Choose a read auxiliary coordinate first whenever one exists. -/
theorem preferred_aux {σ : State145} (hs : ¬ ∀ i ∈ σ.S, i ∈ σ.Re) :
    ∃ i ∈ σ.S, i ∉ σ.Re ∧
      ((∃ j ∈ σ.S, j ∉ σ.Re ∧ referencesInput σ.c j = true) → referencesInput σ.c i = true) := by
  by_cases hread : ∃ j ∈ σ.S, j ∉ σ.Re ∧ referencesInput σ.c j = true
  · obtain ⟨i, hi, hr, hu⟩ := hread
    exact ⟨i, hi, hr, fun _ => hu⟩
  · apply Classical.byContradiction
    intro hn
    apply hs
    intro i hi
    exact Classical.byContradiction fun hr => hn ⟨i, hi, hr, fun he => (hread he).elim⟩

#print axioms preferred_aux

/-- Remove all auxiliary coordinates while preserving acceptance, the gate
count and the output on the remaining domain. -/
theorem clean_aux {σ : State145} (h : Inst11 σ) (ha : σ.Accepting) (hq : 10 ≤ phi11 σ) :
    ∃ τ : State145, Inst37 τ ∧ τ.Fp.length + (if aux145 σ = 0 then 0 else 1) ≤ σ.Fp.length ∧
      phi11 σ ≤ phi11 τ ∧
      vWeight37 τ + (if ∃ i ∈ σ.S, i ∉ σ.Re ∧ referencesInput σ.c i = true then 1 else 0)
        ≤ vWeight37 σ ∧
      τ.c.length = σ.c.length ∧
      (∀ x, τ.Dom x → σ.Dom x ∧ circuitOutput τ.c x = circuitOutput σ.c x) := by
  by_cases hs : ∀ i ∈ σ.S, i ∈ σ.Re
  · have h0 : aux145 σ = 0 := Nat.sub_eq_zero_of_le (nodup_length_le145 _ _ h.pre.Snodup hs)
    have hn : ¬ ∃ i ∈ σ.S, i ∉ σ.Re ∧ referencesInput σ.c i = true := by
      rintro ⟨i, hi, hr, _⟩
      exact hr (hs i hi)
    exact ⟨σ, inst37_of_inst11 h ha h0, by simp [h0], Int.le_refl _, by simp [hn],
      rfl, fun _ hx => ⟨hx, rfl⟩⟩
  obtain ⟨i, hi, hr, hu⟩ := preferred_aux hs
  obtain ⟨ρ, hρ, haρ, hd, hphi, hw, hl, hsub⟩ := aux_step h ha hq hi hr
  obtain ⟨τ, hτ, hf, hp, hv, hc, hdom⟩ := clean_aux hρ haρ (Int.le_trans hq hphi)
  refine ⟨τ, hτ, ?_, Int.le_trans hphi hp, ?_, hc.trans hl, ?_⟩
  · split <;> omega
  · split
    · rename_i hread
      rw [ite_eq_left (hu hread)] at hw
      omega
    · omega
  · intro x hx
    obtain ⟨hy, hxy⟩ := hdom x hx
    obtain ⟨hz, hyz⟩ := hsub x hy
    exact ⟨hz, hxy.trans hyz⟩
termination_by σ.Fp.length
decreasing_by omega

#print axioms clean_aux

end KnuthChart
