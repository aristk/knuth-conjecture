import KnuthConjecture.Network.EqualTriple

set_option autoImplicit false

/-! # The inexpensive phase of a triangle

Fixing a read of a direct triangle costs at most two on the side
where the other signs agree. For a new triangle obtained by fixing a
primary, either value of the second read can be made inexpensive.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ : State145} {i j k p u t : Nat} {b : Bool} {x : Bits}

theorem primary_sign (h : Inst37 σ) (ht : TriangleFree σ) (hi : i ∈ σ.Re)
    (ho : σ.dir p i = true) (b : Bool) (hj : j ∈ (cut11 σ (input11 i) p b).Re) :
    (cut11 σ (input11 i) p b).sign j = σ.sign j := by
  let P := sect145 σ (input11 i) p b
  have hm := (mem_reps145 P j).mp (List.mem_filter.mp hj).1
  obtain ⟨hj',hz⟩ := (mem_nz145 P j).mp hm.1
  have he := hm.2
  have ht' : mem145 P j = [j] := by
    apply filter_single37 _ _ j h.normal.Renodup (real_of_mem h hj') (by simp [hz,he])
    intro k hk hn
    obtain ⟨hr,hh⟩ := rep_colEq145 P (h.normal.realSub _ hk)
    have := primary_injective h ht hi ho (h.normal.realSub _ hk) hr hh
    simp [← this,hn]
  change decide (mcoef145 P j % 3 = 2) = _
  rw [mcoef145,ht']
  simp [gam145,kappa145,he,coeff145,show P.sign = σ.sign from rfl]
  cases σ.sign j <;> decide

theorem PairAt.exclusive (h : PairAt σ (input11 i) j u) (hi : Inst37 σ)
    (hf : FlipPair σ i u) (hm : PairAt σ (input11 i) k t) :
    (k = j ∧ t = u) ∨ (k = u ∧ t = j) := by
  by_cases hk : k = u
  · subst k
    exact .inr ⟨rfl,hm.unique hi h.swap⟩
  by_cases ht : t = u
  · subst t
    exact .inl ⟨hm.swap.unique hi h.swap,rfl⟩
  obtain ⟨z,hz,he,_,hr⟩ := hf
  have eq := hm.dir (coordinateEvaluation_boolLinear _) hz
  simp [input11,he,hr _ hm.left (hm.primary_ne hi) hk,hr _ hm.right (hm.swap.primary_ne hi) ht] at eq

theorem PairAt.light (h : PairAt σ (input11 i) j u) (hi : Inst37 σ)
    (hf : FlipPair σ i u) (hm : i ∈ σ.Re) (hp : p ∈ σ.Fp) (ho : σ.dir p i = true)
    (hx : (cut11 σ (input11 i) p b).Dom x) (he : signBit σ x j = signBit σ x u) :
    cost11 σ (input11 i) p b ≤ 2 := by
  let P := sect145 σ (input11 i) p b
  have hz : pairZ145 P = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have hr := real_of_mem hi ((mem_nz145 P _).mp
      ((mem_reps145 P _).mp (List.mem_filter.mp hk).1).1).1
    obtain ⟨t,ht,ht'⟩ := PairAt.of_cancel hi (l := input11 i) ho hk hr (colEq_refl145 _ _ _)
    have hn := (ht.cancels hi hp ho hx).mp (by rwa [ht'])
    rcases h.exclusive hi hf ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hn he
    exact hn he.symm
  have hc := cost_exact11 (inst11_of_inst37 hi) (input11 i) hp b
  dsimp only at hc
  have h1 : 0 < hOne145 P := List.length_pos_of_mem (List.mem_filter.mpr ⟨hm,cut_zero11 ho⟩)
  have ht := (h.other hi hp ho (b := b)).mpr (by rw [hz]; simp)
  have h2 := List.length_pos_of_mem ht
  rw [pairZ_swap_distinct145 hi.normal.pre (inst11_of_inst37 hi).distinct _ hp b] at h2
  unfold P at *
  rw [hz,List.length_nil] at hc
  omega

#print axioms PairAt.light

theorem Face.outside (h : Face σ τ (input11 k) b) (hi : i ∈ τ.Re) : i ≠ k := by
  intro e
  subst i
  obtain ⟨p,hp,ho⟩ := h.clean.normal.nonzero _ (h.clean.normal.realSub _ hi)
  exact Bool.false_ne_true ((h.zero (generator τ hp)).symm.trans ho)

theorem Face.align (h : Face σ τ (input11 k) b) (hg : Direct τ u i j) (d : Bool) :
    ∃ x, σ.Dom x ∧ x i = d ∧ signBit σ x j = signBit σ x u := by
  have hm := h.mobile hg
  have hy := (h.dom _).mp (base τ)
  obtain ⟨x,hx,hb,he,_⟩ := hm.align h.linear hy.1 hy.2
  by_cases hd : x i = d
  · exact ⟨_,hx,hd,he⟩
  obtain ⟨w,hw,hw'⟩ := h.other hg.rel
  obtain ⟨y,hy,hc,hf,_⟩ := hm.align h.linear hw hw'
  have := h.phase hg.rel ((h.dom _).mpr ⟨hx,hb⟩) hy hc he hf
  exact ⟨_,hy,by rw [Bool.eq_not_of_ne this,Bool.eq_not_of_ne hd,Bool.not_not],hf⟩

/-- Each value of i has a matching value of k. Both may be fixed for six. -/
theorem Face.pair_price (h : Face σ τ (input11 k) b) (hg : Direct τ u i j)
    (hk : k ∈ σ.Re) (hp : 16 < phi11 σ) (d : Bool) :
    ∃ ρ, Sub σ ρ ∧ ρ.Fp.length + 2 = σ.Fp.length ∧ phi11 σ ≤ phi11 ρ + 6 ∧
      Fixed ρ.Dom (coord k) ∧ ∀ x, ρ.Dom x → x i = d := by
  obtain ⟨x,hx,hxi,hxj⟩ := h.align hg d
  obtain ⟨p,hp',ho⟩ := h.inst.normal.nonzero _ (h.inst.normal.realSub _ hk)
  let η := cut11 σ (input11 k) p (x k)
  have σ0 := inst11_of_inst37 h.inst
  have hs : Sub σ η := X11.netCutSub σ0 h.linear hp' ho _
  have hx' : η.Dom x := (cut_dom11 σ0 h.linear hp' ho _ _).mpr ⟨hx,rfl⟩
  obtain ⟨mem,hz,hc⟩ := primary_forms h.inst h.free hk hp' ho (x k)
  change phi11 η = phi11 σ - 4 at hc
  have hi := inst37_of_inst11 hs.inst (hs.inst.accepts (by omega)) hz
  have real (t) (ht : t ∈ τ.Re) : t ∈ η.Re :=
    (mem t).mpr ((List.mem_erase_of_ne (h.outside ht)).mpr
      (h.inst.normal.realSub _ (h.old _ ht)))
  have a := hg.rel.pair.left
  have a' := hg.rel.pair.right
  have au := hg.rel.real u (by simp)
  have fixed (y) (hy : η.Dom y) : y k = x k := ((cut_dom11 σ0 h.linear hp' ho _ _).mp hy).2
  have he (z) (hz : Shift η z) : Shift τ z := by
    apply h.on_plane (hz.lift hs.dom)
    have hv := (fixed _ (dom_translate hx' hz)).trans (fixed _ hx').symm
    change z k = false
    cases e : x k <;> simpa [xorDir,e] using hv
  have pair : PairAt η (input11 i) j u := by
    refine ⟨real _ a',real _ au,fun t ht => ?_⟩
    exact (hg.rel.pair.turn au).swap.dir (coordinateEvaluation_boolLinear _) (he _ (generator η ht))
  have flip : FlipPair η i u := by
    obtain ⟨z,hd⟩ := (h.mobile hg).left
    exact ⟨z, hd.shift.restrict σ0 h.linear hp' ho _ hd.fixed, hd.first,hd.second,
      fun t ht => hd.rest t (real_of_mem h.inst (List.mem_of_mem_erase ((mem t).mp ht)))⟩
  have agree : signBit η x j = signBit η x u := by
    unfold signBit xorDir
    rw [primary_sign h.inst h.free hk ho (x k) (real _ a'),
      primary_sign h.inst h.free hk ho (x k) (real _ au)]
    exact hxj
  obtain ⟨r,hr,hr'⟩ := hi.normal.nonzero i (hi.normal.realSub _ (real _ a))
  have hl := coordinateEvaluation_boolLinear i
  have hcut := cut_dom11 hs.inst hl hr hr' d
  let ρ := cut11 η (input11 i) r d
  have hf : Sub η ρ := X11.netCutSub hs.inst hl hr hr' _
  have he' : phi11 η - phi11 ρ ≤ 2 :=
    pair.light hi flip (real _ a) hr hr' ((hcut x).mpr ⟨hx',hxi⟩) agree
  have h1 : η.Fp.length + 1 = σ.Fp.length := cut_dim11 _ hp' _
  have h2 : ρ.Fp.length + 1 = η.Fp.length := cut_dim11 _ hr _
  exact ⟨ρ,sub_trans hs hf,by omega,by omega,⟨x k,fun y hy => fixed _ (hf.dom y hy)⟩,
    fun y hy => ((hcut y).mp hy).2⟩

#print axioms Face.pair_price

end KnuthChart
