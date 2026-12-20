import KnuthConjecture.Network.ShortPeriod
import KnuthConjecture.Network.Cherry

set_option autoImplicit false

/-! # Read-once networks and simultaneous complementation -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {x : Bits}

theorem complement (hi : Inst11 σ) (hb : Balanced σ) (hx : σ.Dom x) :
    ∃ y, σ.Dom y ∧ target σ x = target σ y ∧ ∀ i ∈ σ.Re, y i = !(x i) := by
  obtain ⟨hc, v, hv, hf⟩ := hb
  obtain ⟨u, hu⟩ := hx
  obtain ⟨t, hl, he⟩ := exists_len_mask37 (chartDirs σ.Fp σ.dir) u
  have ht : t ∈ allMasks σ.Fp.length := mem_allMasks_iff145.mpr (by simpa [chartDirs] using hl)
  have ex : x = σ.point t := by funext k; simp only [hu, State145.point, he]
  rw [ex]
  refine ⟨σ.point (xorM145 t v), ⟨_, rfl⟩, ?_, ?_⟩
  · have hz : spec145 σ.Fp.length (fixPart37 v (spec σ)) t % 3 = 0 := by
      rw [spec_emod145 _ _ (fun _ => 0) ?_ t]
      · simp [spec145, sum_map_zero_int]
      intro w hw
      by_cases hw0 : w = zerosM145 σ.Fp.length
      · simp [hw0, fixPart37, dotB_zerosM145, hc]
      by_cases hn : spec σ w % 3 = 0
      · unfold fixPart37; split <;> simp [hn]
      have := hf w ((mem_freqs37 _ _ _).mpr ⟨mem_allMasks_iff145.mp hw, hw0, hn⟩)
      simp [fixPart37, this]
    rw [Bool.eq_iff_iff, point_spec, point_spec, spec_translate37 _ _ _ hv _ ht,
      spec_fix_add_flip37 _ v (spec σ) t]
    omega
  intro i hi'
  have := hf _ ((mem_freq hi _).mpr (List.mem_map.mpr ⟨i, hi', rfl⟩))
  simp only [State145.point, spanShift_chart37]
  rw [dotB_xorM_right145 _ t v ((mem_allMasks_iff145.mp ht).trans (mem_allMasks_iff145.mp hv).symm)
    ((length_form37 _ _ _).trans (mem_allMasks_iff145.mp ht).symm), this]
  simp

/-- Under complementation symmetry any two-leaf subtree either ignores a
    leaf or is invariant under flipping both leaves. -/
theorem Reads.cherry_period (ha : Reads σ n a) (hi : Inst37 σ) (hb : Balanced σ)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hu : Basic n)
    (hp : 4 < phi11 σ) (hs : n.surplus = 0) :
    ∃ i ∈ n.X, ∃ j ∈ n.X, ∀ x, σ.Dom x → ∀ y, σ.Dom y →
      (∀ k ∈ n.X, xor (x (a k)) (y (a k)) = decide (k = i ∨ k = j)) →
      target σ x = target σ y := by
  have ht := nonconstant hi (by omega)
  have hc := inst11_of_inst37 hi
  obtain ⟨i, hi', j, hj', hn, f, hf⟩ := ho.run.cherry hu (ho.no_pair ht hu.normal)
    ho ht ((ho.fit hc).two_inputs hi hp) hs
  have symm (x) (hx : σ.Dom x) (b : Bool) :
      ∃ y, σ.Dom y ∧ target σ x = target σ y ∧ ∀ k ∈ n.X, n.v y k = xor (n.v x k) b := by
    cases b
    · exact ⟨x, hx, rfl, by simp⟩
    obtain ⟨y, hy, he, hu'⟩ := complement hc hb hx
    refine ⟨y, hy, he, fun k hk => ?_⟩
    have e : xor (n.v x k) (n.v y k) = true := by
      rw [show xor (n.v x k) (n.v y k) = xor (x (a k)) (y (a k)) from (ha k hk).2.diff hx hy,
        hu' _ (real_of_mem hi (ha k hk).1)]
      simp
    rw [← e]
    simp
  have step (s t : Nat) (hs' : s ∈ n.X) (ht' : t ∈ n.X)
      (hle : s = i ∨ s = j) (hre : t = i ∨ t = j)
      (hpair : ∀ u v : Bool, ∃ b, f (xor u b) (xor v b) =
        f (xor (xor u (decide (i = s ∨ i = t))) b) (xor (xor v (decide (j = s ∨ j = t))) b)) :
      ∃ i ∈ n.X, ∃ j ∈ n.X, ∀ x, σ.Dom x → ∀ y, σ.Dom y →
        (∀ k ∈ n.X, xor (x (a k)) (y (a k)) = decide (k = i ∨ k = j)) →
        target σ x = target σ y := by
    refine ⟨s, hs', t, ht', ?_⟩
    intro x hx y hy he
    have e (k) (hk : k ∈ n.X) : n.v y k = xor (n.v x k) (decide (k = s ∨ k = t)) := by
      rw [← he k hk, ← (show xor (n.v x k) (n.v y k) = xor (x (a k)) (y (a k)) from
        (ha k hk).2.diff hx hy)]
      simp
    obtain ⟨b, hb'⟩ := hpair (n.v x i) (n.v x j)
    obtain ⟨u, hu', hx', hxu⟩ := symm x hx b
    obtain ⟨v, hv, hy', hyv⟩ := symm y hy b
    rw [hx', hy']
    apply hf u hu' v hv
    · intro k hk hki hkj
      have hks : k ≠ s := fun h => (h ▸ hki : s ≠ i) (hle.resolve_right (h ▸ hkj))
      have hkt : k ≠ t := fun h => (h ▸ hki : t ≠ i) (hre.resolve_right (h ▸ hkj))
      simp [hxu k hk, hyv k hk, e k hk, hks, hkt]
    rw [hxu i hi', hxu j hj', hyv i hi', hyv j hj', e i hi', e j hj']
    exact hb'
  by_cases hcol : ∃ v, f false v = f true v
  · obtain ⟨w, hw⟩ := hcol
    apply step i i hi' hi' (.inl rfl) (.inl rfl)
    intro u v
    refine ⟨xor v w, ?_⟩
    simp [Ne.symm hn]
    cases u <;> cases v <;> cases w <;> simp_all only [Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true]
  by_cases hrow : ∃ u, f u false = f u true
  · obtain ⟨w, hw⟩ := hrow
    apply step j j hj' hj' (.inr rfl) (.inr rfl)
    intro u v
    refine ⟨xor u w, ?_⟩
    simp [hn]
    cases u <;> cases v <;> cases w <;> simp_all only [Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true]
  apply step i j hi' hj' (.inl rfl) (.inr rfl)
  intro u v
  refine ⟨false, ?_⟩
  have h1 : f u v ≠ f (!u) v := by
    cases u
    · exact fun e => hcol ⟨v, e⟩
    exact fun e => hcol ⟨v, e.symm⟩
  have h2 : f (!u) v ≠ f (!u) (!v) := by
    cases v
    · exact fun e => hrow ⟨_, e⟩
    exact fun e => hrow ⟨_, e.symm⟩
  simpa using (Bool.eq_not_of_ne h1).trans (Bool.eq_not_of_ne h2.symm).symm

#print axioms Reads.cherry_period

end KnuthNet

namespace KnuthNet.Violation

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {t : Nat}

theorem extend (h : Violation σ n a) (ht : t ∈ σ.Re) (hu : t ∉ n.X.map a) :
    Ann0_145 σ.Fp.length (form σ t :: n.X.map fun i => form σ (a i)) := by
  intro v hv he
  let z := spanShift (chartDirs σ.Fp σ.dir) v
  have hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z :=
    ⟨v, by funext j; simp [z]⟩
  have read (k) (hk : k ∈ n.X) : z (a k) = false := by
    rw [show z (a k) = dotB (form σ (a k)) v from spanShift_chart37 _ _ _ _]
    exact he _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, hk, rfl⟩))
  have per (u) (hu' : σ.Dom u) : target σ u = target σ (xorDir u z) :=
    h.reads.agree h.opt.run hu' (dom_translate hu' hz) (fun k hk => by simp [xorDir, read k hk])
  apply full h.fit.inst h.inst.noAux _ hv
  intro w hw
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ((mem_freq h.fit.inst _).mp hw)
  rw [← show z k = dotB (form σ k) v from spanShift_chart37 _ _ _ _]
  by_cases hm : k ∈ n.X.map a
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    exact read q hq
  rw [h.uniform hz per hk ht hm hu, show z t = dotB (form σ t) v from spanShift_chart37 _ _ _ _]
  exact he _ List.mem_cons_self

theorem span (h : Violation σ n a) : Spans σ n a := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨t, ht, hu⟩ : ∃ t ∈ σ.Re, t ∉ n.X.map a := by
    apply Classical.byContradiction
    intro hall
    apply hn
    intro v hv he
    apply full h.fit.inst h.inst.noAux _ hv
    intro w hw
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ((mem_freq h.fit.inst _).mp hw)
    have hm : k ∈ n.X.map a := Classical.byContradiction fun h => hall ⟨k, hk, h⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    exact he _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
  let B := form σ t :: n.X.map fun i => form σ (a i)
  have hl : ∀ w ∈ B, w.length = σ.Fp.length := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact length_form37 _ _ _
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact length_form37 _ _ _
  have he := h.extend ht hu
  have hr := length_ge_of_ann0_145 _ B hl he
  have hx : B.length = n.X.length + 1 := by simp [B]
  have hp := h.large
  have hv := h.bad
  have hp' : phi11 σ = 6 * (σ.Fp.length : Int) - 2 * σ.Re.length := by
    simp [phi11, h.inst.noAux]
  have := h.opt.run.surplus h.basic
  have hb := (h.reads.span_or h.opt.run h.inst (by omega)).resolve_left hn (by omega)
  have hd : B.length = σ.Fp.length := by omega
  obtain ⟨i, hi, j, hj, hf⟩ := h.reads.cherry_period h.inst hb.2 h.opt h.basic (by omega) (by omega)
  let bits := n.X.map (fun k => decide (k = i ∨ k = j))
  obtain ⟨v, _, heq⟩ := phi_surj145 _ B hl he hd (y' := false :: bits)
    (mem_allMasks_iff145.mpr (by simp [bits]; omega))
  let z := spanShift (chartDirs σ.Fp σ.dir) v
  have hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z :=
    ⟨v, by funext k; simp [z]⟩
  simp only [phi145, B, bits, List.map_cons, List.map_map, List.cons.injEq,
    List.map_inj_left, Function.comp_def] at heq
  have read (k) (hk : k ∈ n.X) : z (a k) = decide (k = i ∨ k = j) :=
    (spanShift_chart37 _ _ _ _).trans (heq.2 k hk)
  have per (x) (hx : σ.Dom x) : target σ x = target σ (xorDir x z) := by
    apply hf x hx _ (dom_translate hx hz)
    intro k hk
    simp [xorDir, read k hk]
  have real (k) (hk : k ∈ n.X) := real_of_mem h.inst (h.reads k hk).1
  apply h.fit.no_short_period h.inst h.below hp (by omega) hz per (real i hi) (real j hj)
    (by simp [read i hi])
  intro k hk hki hkj
  by_cases hm : k ∈ n.X.map a
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    simp [read q hq, show q ≠ i from fun e => hki (congrArg a e),
      show q ≠ j from fun e => hkj (congrArg a e)]
  exact (h.uniform hz per hk ht hm hu).trans ((spanShift_chart37 _ _ _ _).trans heq.1)

#print axioms span

end KnuthNet.Violation
