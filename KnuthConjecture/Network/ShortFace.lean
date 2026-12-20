import KnuthConjecture.Network.BlockedCost

set_option autoImplicit false

/-! # The exceptional price on a primary face -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {i j q p : Nat} {b : Bool} {z : Bits}

/-- At rank at most four, a potential of fourteen leaves no room
    for an auxiliary coordinate. -/
theorem clean_four (hi : Inst11 τ) (hp : 14 ≤ phi11 τ) (hd : τ.Fp.length ≤ 4) : Inst37 τ := by
  have ha := hi.accepts (by omega)
  apply inst37_of_inst11 hi ha
  apply Nat.sub_eq_zero_of_le
  apply nodup_length_le145 _ _ hi.pre.Snodup
  intro i hi'
  apply Classical.byContradiction
  intro hn
  obtain ⟨ρ, hs, _, he, hl, _⟩ := zero_section hi ha (by omega) hi' hn
  have := phi_le hs.inst
  omega

theorem Below.seven (ih : Below Lower σ) (h : Fit τ n) (hp : 14 ≤ phi11 τ)
    (hd : τ.Fp.length < σ.Fp.length) (hv : n.price ≤ 7) (hi : Inst37 τ) :
    Exceptional τ := by
  rcases ih τ hi hd n h with hl | ⟨e, _⟩
  · omega
  exact e

/-- At the exceptional price, any zero group remaining before
    normalization has its own independent direction. -/
theorem Below.free_seven (ih : Below Lower σ) (h : Fit τ n) (hp : 14 ≤ phi11 τ)
    (hd : τ.Fp.length < σ.Fp.length) (hv : n.price ≤ 7) (hi : i ∈ τ.S) (hr : i ∉ τ.Re) :
    ∃ z, Shift τ z ∧ z i = true ∧ ∀ j ∈ τ.S, j ≠ i → z j = false := by
  have hn : ∀ j ∈ n.X, ¬ Same τ.Dom (n.port j) (coord i) := by
    intro j hj hs
    obtain ⟨ρ, hk, ha, hp', hl, hf⟩ := zero_section h.inst
      (h.inst.accepts (by omega)) (by omega) hi hr
    have ht := varies_large hk.inst (by omega)
    have ho := (h.sub hk).opt_of_low ht (by
      intro t hfit
      have := ih.bound hfit ha (by omega) (by omega)
      omega)
    exact ho.nonconstant ht _ hj ((hs.restrict hk.dom).fixed hf)
  apply Classical.byContradiction
  intro he
  obtain ⟨ρ, hm, hl, _, _, _, _, he'⟩ := h.refund hi hr hn
    (fun z hz h1 h0 => he ⟨z, hz, h1, h0⟩)
  have := ih.large hm (by omega) (by omega)
  omega

theorem Exceptional.no_unit (e : Exceptional τ) (hi : Inst37 τ)
    (hz : Shift τ z) (hj : j ∈ τ.S) (hu : z j = true)
    (hf : ∀ k ∈ τ.S, k ≠ j → z k = false) : False := by
  have hr : Relates τ τ.Re := ⟨hi.normal.Renodup, fun _ h => h, e.relation⟩
  have he : parityOver τ.Re z = parityOver τ.Re (unitDir j) := by
    apply par_congr
    intro k hk
    by_cases h : k = j
    · simp [h, hu, unitDir]
    simp [hf k (hi.normal.realSub _ hk) h, unitDir, h]
  rw [hr.direction hz, count_unit, count_once hr.nd (real_of_mem hi hj)] at he
  contradiction

/-- An unrelated cut preserves a coordinate which has its own direction. -/
theorem Exceptional.no_unit_after {l : Signal11} (e : Exceptional (cut11 ρ l p b))
    (hi : Inst37 (cut11 ρ l p b)) (hz : Shift (cut11 ρ l p b) z) (hj : j ∈ ρ.S)
    (hu : z j = true) (hf : ∀ k ∈ ρ.S, k ≠ j → z k = false) : False := by
  let P := sect145 ρ l p b
  have hn : zeroCol145 P.Fp P.dir j = false := by
    cases h : zeroCol145 P.Fp P.dir j
    · rfl
    exact (Bool.false_ne_true ((hz.zero_col h).symm.trans hu)).elim
  obtain ⟨hs, hc⟩ := rep_colEq145 P hj
  have he : rep145 P j = j := by
    apply Classical.byContradiction
    intro h
    exact Bool.false_ne_true ((hf _ hs h).symm.trans ((hz.col hc).symm.trans hu))
  exact e.no_unit hi hz ((mem_reps145 P j).mpr ⟨(mem_nz145 P j).mpr ⟨hj, hn⟩, he⟩)
    hu (fun k hk => hf _ ((mem_nz145 P k).mp ((mem_reps145 P k).mp hk).1).1)

/-- A rank-five blocking face of price seven would have a free zero
    group. The opposite face needs a different zero group, necessarily
    read. Cutting that read gives an exceptional list with a free sign. -/
theorem Primary.not_seven (h : Primary σ n q i p) (ih : Below Lower σ)
    (hd : σ.Fp.length = 6) (hv : n.price ≤ 11)
    (ht : Fit (cut11 σ (input11 i) p b) m) (hm : m.price ≤ 7)
    (hp : phi11 (cut11 σ (input11 i) p b) = 14)
    (hp' : phi11 (cut11 σ (input11 i) p (!b)) = 14) : False := by
  let τ := cut11 σ (input11 i) p b
  let ρ := cut11 σ (input11 i) p (!b)
  change Fit τ m at ht
  change phi11 τ = 14 at hp
  change phi11 ρ = 14 at hp'
  have hc := inst11_of_inst37 h.inst
  have hl := coordinateEvaluation_boolLinear i
  have st : Sub σ τ := X11.netCutSub hc hl h.pivot h.odd b
  have su : Sub σ ρ := X11.netCutSub hc hl h.pivot h.odd (!b)
  have he : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ h.pivot b
  have he' : ρ.Fp.length = τ.Fp.length := rfl
  have hs : ρ.S = τ.S := rfl
  have hn : ¬ τ.S.length ≤ τ.Re.length := by
    intro hle
    have hi := inst37_of_inst11 st.inst (st.inst.accepts (by omega)) (Nat.sub_eq_zero_of_le hle)
    have := (ih.seven ht (by omega) (by omega) hm hi).rank
    omega
  obtain ⟨j, hj, hj'⟩ : ∃ j ∈ τ.S, j ∉ τ.Re := by
    apply Classical.byContradiction
    intro hno
    exact hn (nodup_length_le145 _ _ st.inst.pre.Snodup (fun t ht =>
      Classical.byContradiction (fun hr => hno ⟨t, ht, hr⟩)))
  obtain ⟨z, hz, hu, hf⟩ := ih.free_seven ht (by omega) (by omega) hm hj hj'
  have hjr : j ∈ ρ.Re := opposite_real h.inst h.pivot hj hj'
  obtain ⟨s, hs', hsr⟩ : ∃ s ∈ ρ.S, s ∉ ρ.Re := by
    apply Classical.byContradiction
    intro hno
    have aux : ρ.S.length ≤ ρ.Re.length := nodup_length_le145 _ _ su.inst.pre.Snodup (fun t ht =>
      Classical.byContradiction (fun hr => hno ⟨t, ht, hr⟩))
    have le := nodup_length_le145 _ _ su.inst.pre.Renodup su.inst.pre.realSub
    have := congrArg List.length hs
    unfold phi11 aux145 at hp hp'
    omega
  have hfit := h.opt.fit hc
  obtain ⟨k, hk, ha⟩ : ∃ k ∈ n.X, Same ρ.Dom (n.port k) (coord s) := by
    apply Classical.byContradiction
    intro hno
    have unread : ∀ k ∈ n.X, ¬ Same ρ.Dom (n.port k) (coord s) :=
      fun k hk e => hno ⟨k, hk, e⟩
    have hr : s ∈ τ.Re := by
      simpa only [Bool.not_not] using opposite_real h.inst h.pivot hs' hsr
    obtain ⟨_, hm', hd', _, _, _, _, heq⟩ := (hfit.sub su).refund hs' hsr unread
      (hfit.parallel_dependent su st rfl rfl (.inr (by omega)) hr unread)
    have := ih.large hm' (by omega) (by omega)
    omega
  have fq : Fixed ρ.Dom (n.port q) := (h.same.restrict su.dom).fixed
    ⟨!b, fun x hx => ((cut_dom11 hc hl h.pivot h.odd (!b) x).mp hx).2⟩
  have hne : q ≠ k := fun eq => coord_varies su.inst hs' (ha.symm.fixed (eq ▸ fq))
  obtain ⟨r, hr, ho⟩ := su.inst.nonzero s hs'
  obtain ⟨d, hg, _⟩ := aux_phase su.inst (su.inst.accepts (by omega)) (by omega) hs' hsr hr ho
  have lin : BoolLinearForm (input11 s) := coordinateEvaluation_boolLinear s
  have cut := X11.netCutSub su.inst lin hr ho d
  have len := cut_dim11 (input11 s) hr d
  have fixed : Fixed (cut11 ρ (input11 s) r d).Dom (n.port k) := (ha.restrict cut.dom).fixed
    ⟨d, fun x hx => ((cut_dom11 su.inst lin hr ho d x).mp hx).2⟩
  obtain ⟨u, hfit', cost⟩ := (hfit.sub (sub_trans su cut)).two_fixed h.basic (by omega)
    h.input hk hne (fq.restrict cut.dom) fixed
  have hi := clean_four cut.inst (by omega) (by omega)
  have e := ih.seven hfit' (by omega) (by omega) (by omega) hi
  have hz' : Shift ρ z := hz
  exact e.no_unit_after hi (hz'.restrict su.inst lin hr ho d
    (hf s hs' (fun eq => hsr (eq.symm ▸ hjr)))) hj hu hf

#print axioms Primary.not_seven

end KnuthNet
