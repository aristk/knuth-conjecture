import KnuthConjecture.Network.Depend

set_option autoImplicit false

namespace KnuthNet

/-- An unread dependent zero group can be forgotten at the same rank,
    keeping the network and its domain unchanged. -/
theorem Fit.refund {σ : State145} {n : Net} (h : Fit σ n) {i : Nat} (hi : i ∈ σ.S)
    (hr : i ∉ σ.Re) (hn : ∀ j ∈ n.X, ¬ Same σ.Dom (n.port j) (coord i))
    (hd : ∀ z, CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z → z i = true →
      (∀ j ∈ σ.S, j ≠ i → z j = false) → False) :
    ∃ τ : State145, Fit τ n ∧ τ.Fp.length = σ.Fp.length ∧ τ.Re = σ.Re ∧ τ.S = σ.S.erase i ∧
      τ.Dom = σ.Dom ∧ target τ = target σ ∧ phi11 τ = phi11 σ + 6 := by
  obtain ⟨_, hw, hc, he⟩ := KnuthChart.witness σ.sign σ.r σ.Re
  rcases KnuthChart.forget h.inst hi hr hw hc he with
    ⟨z, hz, hu, hg⟩ | ⟨τ, ht, hs, hR, hF, hx, hsign, hr', hdom⟩
  · exact (hd z hz hu hg).elim
  have ed : τ.Dom = σ.Dom := by
    funext x
    unfold State145.Dom
    rw [hx]
    exact propext (hdom _ x)
  have et : target τ = target σ := by rw [target, target, hsign, hr', hR]
  refine ⟨τ, ⟨ht, ?_, ?_⟩, hF, hR, hs, ed, et, ?_⟩
  · rw [ed, et]
    exact h.run
  · intro j hj
    rw [atom_iff, ed, hs]
    rcases atom_iff.mp (h.atoms j hj) with hf | ⟨k, hk, ha⟩
    · exact Or.inl hf
    have hki : k ≠ i := fun e => hn j hj (e ▸ ha)
    exact Or.inr ⟨k, (List.mem_erase_of_ne hki).mpr hk, ha⟩
  · have hsub : ∀ k ∈ σ.Re, k ∈ σ.S.erase i := fun k hk =>
      (List.mem_erase_of_ne (fun e : k = i => hr (e ▸ hk))).mpr (h.inst.pre.realSub k hk)
    have hl := nodup_length_le145 _ _ h.inst.pre.Renodup hsub
    have he := List.length_erase_of_mem hi
    have hp := List.length_pos_of_mem hi
    unfold phi11 aux145
    rw [hF, hR, hs]
    omega

#print axioms Fit.refund

end KnuthNet

namespace KnuthNet

/-- A zero group can be fixed without lowering the potential, retaining acceptance. -/
theorem zero_section {σ : State145} (h : Inst11 σ) (ha : σ.Accepting) (hp : 10 ≤ phi11 σ)
    {i : Nat} (hi : i ∈ σ.S) (hr : i ∉ σ.Re) :
    ∃ τ : State145, Sub σ τ ∧ τ.Accepting ∧ phi11 σ ≤ phi11 τ ∧
      τ.Fp.length + 1 = σ.Fp.length ∧ Fixed τ.Dom (coord i) := by
  obtain ⟨p, hp', ho⟩ := h.nonzero i hi
  obtain ⟨b, hq, hb⟩ := KnuthChart.aux_phase h ha hp hi hr hp' ho
  have hl : BoolLinearForm (input11 i) := coordinateEvaluation_boolLinear i
  exact ⟨_, X11.netCutSub h hl hp' ho b, hb, hq, cut_dim11 _ hp' b,
    b, fun x hx => ((cut_dom11 h hl hp' ho b x).mp hx).2⟩

#print axioms zero_section

theorem Fit.clean {σ : State145} {n : Net} (h : Fit σ n) (ha : σ.Accepting) (hp : 10 ≤ phi11 σ) :
    ∃ τ : State145, Sub σ τ ∧ Inst37 τ ∧ phi11 σ ≤ phi11 τ ∧ Fit τ n := by
  by_cases hs : ∀ i ∈ σ.S, i ∈ σ.Re
  · have h0 : aux145 σ = 0 := Nat.sub_eq_zero_of_le
      (nodup_length_le145 _ _ h.inst.pre.Snodup hs)
    exact ⟨σ, sub_refl h.inst, inst37_of_inst11 h.inst ha h0, Int.le_refl _, h⟩
  obtain ⟨i, hi, hr, _⟩ := KnuthChart.preferred_aux hs
  obtain ⟨ρ, hk, ha', hq, hd, _⟩ := zero_section h.inst ha hp hi hr
  obtain ⟨τ, ht, ht', hu, hm⟩ := (h.sub hk).clean ha' (Int.le_trans hp hq)
  exact ⟨τ, sub_trans hk ht, ht', Int.le_trans hq hu, hm⟩
termination_by σ.Fp.length
decreasing_by omega

#print axioms Fit.clean

/-- Fix the zero group read at j first. In addition to the name itself,
    every occurrence of j pays one unit. -/
theorem Fit.clean_gain {σ : State145} {n : Net} (h : Fit σ n) (hb : Basic n)
    (ha : σ.Accepting) (hp : 10 ≤ phi11 σ) {i j : Nat} (hi : i ∈ σ.S) (hr : i ∉ σ.Re)
    (hj : j ∈ n.X) (he : Same σ.Dom (n.port j) (coord i)) :
    ∃ τ m, Sub σ τ ∧ Inst37 τ ∧ phi11 σ ≤ phi11 τ ∧ Fit τ m ∧ m.price + 1 + n.d j ≤ n.price := by
  obtain ⟨ρ, hk, ha', hq, _, hf⟩ := zero_section h.inst ha hp hi hr
  have ho := varies hk.inst ha' (by omega)
  have hρ := h.sub hk
  obtain ⟨m, _, hm, _, hc⟩ := hρ.run.fix_input hb ho hj ((he.restrict hk.dom).fixed hf)
  obtain ⟨τ, ht, ht', hu, hm'⟩ := (hρ.rebuilt hm).clean ha' (Int.le_trans hp hq)
  exact ⟨τ, m, sub_trans hk ht, ht', Int.le_trans hq hu, hm', by omega⟩

#print axioms Fit.clean_gain

end KnuthNet
