import KnuthConjecture.Network.TightCuts

set_option autoImplicit false

/-! # The two phases of a collision at equality -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {l : Signal11} {b : Bool} {i j p : Nat}

theorem mem_cancel_iff (hi : Inst37 σ) (hp : p ∈ σ.Fp) :
    i ∈ pairZ145 (sect145 σ l p b) ↔ i ∈ (cut11 σ l p b).S ∧ i ∉ (cut11 σ l p b).Re := by
  constructor
  · intro hm
    obtain ⟨hs, hc⟩ := List.mem_filter.mp hm
    have := (of_decide_eq_true hc).2
    exact ⟨hs, fun e => of_decide_eq_true (List.mem_filter.mp e).2 this⟩
  rintro ⟨hs, hr⟩
  exact List.mem_filter.mpr ⟨hs, decide_eq_true ⟨cancelled_length hi hp hs hr,
    Classical.byContradiction fun e => hr (List.mem_filter.mpr ⟨hs, decide_eq_true e⟩)⟩⟩

namespace Equality

theorem cheap (h : Equality σ n a) (hq : 18 ≤ phi11 σ)
    (hl : BoolLinearForm l) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true)
    (he : ¬DistinctInputs (cut11 σ l p b).Dom n.v n.X)
    (hc : cost11 σ l p b ≤ 2) : pairZ145 (sect145 σ l p b) = [] := by
  have sub := X11.netCutSub h.fit.inst hl hp ho b
  have hd := cut_dim11 l hp b
  unfold cost11 at hc
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨hi, hr⟩ := (mem_cancel_iff h.inst hp).mp hi
  exact hr (h.cheap_clean (h.fit.sub sub) (by omega) (h.applies sub) (by omega) (by omega) he i hi)

/-- If both sections identify original inputs and each has a
    cancellation, every cancelling class has a read. -/
theorem cancel_read (h : Equality σ n a) (hq : 18 ≤ phi11 σ)
    (hl : BoolLinearForm l) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true)
    (he : ∀ c, ¬DistinctInputs (cut11 σ l p c).Dom n.v n.X)
    (hi : i ∈ pairZ145 (sect145 σ l p b))
    (hj : j ∈ pairZ145 (sect145 σ l p (!b))) :
    ∃ q ∈ n.X, Same (cut11 σ l p b).Dom (n.port q) (coord i) := by
  have hc : 2 < cost11 σ l p (!b) := by
    apply Int.lt_of_not_ge
    intro ht
    rw [h.cheap hq hl hp ho (he _) ht] at hj
    contradiction
  have hh := cost_avg11 h.fit.inst l hp b
  have := cost_even11 σ l p b
  have hu : cost11 σ l p b ≤ 8 := by omega
  apply Classical.byContradiction
  intro hn
  let τ := cut11 σ l p b
  have sub : Sub σ τ := X11.netCutSub h.fit.inst hl hp ho b
  obtain ⟨hi', hr⟩ := (mem_cancel_iff h.inst hp).mp hi
  obtain ⟨ρ, hm, hf, hr', hs, hd, _, hphi⟩ := h.refund sub hi' hr
    (fun q hq h => hn ⟨q, hq, h⟩)
  have he' : ¬DistinctInputs ρ.Dom n.v n.X := hd.symm ▸ he b
  have hd' : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ hp b
  change phi11 σ - phi11 τ ≤ 8 at hu
  have hv := h.price
  have hp' : 14 < phi11 ρ := by omega
  have hl' : ρ.Fp.length < σ.Fp.length := by omega
  have hm' := h.cheap_clean hm hl' (hd.symm ▸ h.applies sub) hp' (by omega) he'
  have hz : (pairZ145 (sect145 σ l p b)).length ≤ 1 := by
    have nd : (pairZ145 (sect145 σ l p b)).Nodup := sub.inst.pre.Snodup.filter _
    have hs' (k) (hk : k ∈ pairZ145 (sect145 σ l p b)) : k ∈ [i] := by
      obtain ⟨hk, hnk⟩ := (mem_cancel_iff h.inst hp).mp hk
      apply List.mem_singleton.mpr
      apply Classical.byContradiction
      intro hne
      exact hnk (hr' ▸ hm' k (by rw [hs]; exact (List.mem_erase_of_ne hne).mpr hk))
    exact nodup_length_le145 _ _ nd hs'
  rw [pairZ_swap_distinct145 h.fit.inst.pre h.fit.inst.distinct l hp b] at hj
  have := List.length_pos_of_mem hj
  have hc' : phi11 σ - phi11 τ ≤ 6 := by
    have H := cost_exact11 h.fit.inst l hp b
    dsimp only at H
    change cost11 σ l p b ≤ 6
    omega
  exact he' ((h.paid hm hp' hl' (by omega)).2.inputs (varies_large hm.inst (by omega)))

#print axioms cancel_read

end Equality
end KnuthNet
