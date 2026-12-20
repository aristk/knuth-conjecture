import KnuthConjecture.Network.ShortPeriod
import KnuthConjecture.Network.Determines
import KnuthConjecture.Network.Cherry

set_option autoImplicit false

/-! # Read-once networks and simultaneous complementation -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {x : Bits}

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

variable {t : Nat}

theorem Uniform.extend (h : Uniform σ n a) (hi : Inst37 σ) (hm : Fit σ n)
    (ha : Reads σ n a) (ht : t ∈ σ.Re) (hu : t ∉ n.X.map a) :
    Ann0_145 σ.Fp.length (form σ t :: n.X.map fun i => form σ (a i)) := by
  intro v hv he
  let z := spanShift (chartDirs σ.Fp σ.dir) v
  have hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z :=
    ⟨v, by funext j; simp [z]⟩
  have read (k) (hk : k ∈ n.X) : z (a k) = false := by
    rw [show z (a k) = dotB (form σ (a k)) v from spanShift_chart37 _ _ _ _]
    exact he _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, hk, rfl⟩))
  have per (u) (hu' : σ.Dom u) : target σ u = target σ (xorDir u z) :=
    ha.agree hm.run hu' (dom_translate hu' hz) (fun k hk => by simp [xorDir, read k hk])
  apply full hm.inst hi.noAux _ hv
  intro w hw
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ((mem_freq hm.inst _).mp hw)
  rw [← show z k = dotB (form σ k) v from spanShift_chart37 _ _ _ _]
  by_cases hm : k ∈ n.X.map a
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    exact read q hq
  rw [h hz per hk ht hm hu, show z t = dotB (form σ t) v from spanShift_chart37 _ _ _ _]
  exact he _ List.mem_cons_self

theorem Uniform.basis (h : Uniform σ n a) (hi : Inst37 σ) (hm : Fit σ n)
    (ha : Reads σ n a) (hn : ¬Spans σ n a) :
    σ.Fp.length ≤ n.X.length + 1 ∧ ∃ t ∈ σ.Re, t ∉ n.X.map a ∧
      Ann0_145 σ.Fp.length (form σ t :: n.X.map fun i => form σ (a i)) := by
  obtain ⟨t, ht, hu⟩ : ∃ t ∈ σ.Re, t ∉ n.X.map a := by
    apply Classical.byContradiction
    intro hall
    apply hn
    intro v hv he
    apply full hm.inst hi.noAux _ hv
    intro w hw
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ((mem_freq hm.inst _).mp hw)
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
  have he := h.extend hi hm ha ht hu
  have hr := length_ge_of_ann0_145 _ B hl he
  have hx : B.length = n.X.length + 1 := by simp [B]
  exact ⟨by omega, t, ht, hu, he⟩

end KnuthNet

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat}

/-- If the read coordinates and one unread coordinate form a basis, every
    nonempty proper subset of the reads has a nonzero derivative. -/
theorem Uniform.rigid (h : Uniform σ n a) (hi : Inst37 σ) (hm : Fit σ n)
    (ha : Reads σ n a) (hn : ¬Spans σ n a) (hd : n.X.length + 1 = σ.Fp.length)
    (hb : Balanced σ) {w : Nat → Bool} (hw : ReadPeriod σ n a w)
    {i j : Nat} (hi' : i ∈ n.X) (hj : j ∈ n.X) (hwi : w i = false) (hwj : w j = true) :
    False := by
  obtain ⟨_, t, ht, hu, he⟩ := h.basis hi hm ha hn
  let B := form σ t :: n.X.map fun i => form σ (a i)
  have hl : ∀ q ∈ B, q.length = σ.Fp.length := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact length_form37 _ _ _
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
    exact length_form37 _ _ _
  have make (c : Bool) (f : Nat → Bool) :
      ∃ v ∈ allMasks σ.Fp.length, dotB (form σ t) v = c ∧
        ∀ k ∈ n.X, dotB (form σ (a k)) v = f k := by
    obtain ⟨v, hv, heq⟩ := phi_surj145 _ B hl he (by simp [B, hd]) (y' := c :: n.X.map f)
      (mem_allMasks_iff145.mpr (by simp [hd]))
    simp only [phi145, B, List.map_cons, List.map_map, List.cons.injEq, List.map_inj_left,
      Function.comp_def] at heq
    exact ⟨v, hv, heq⟩
  have acts {v : List Bool} (hv : v ∈ allMasks σ.Fp.length) {f : Nat → Bool}
      (hf : ReadPeriod σ n a f) (hr : ∀ k ∈ n.X, dotB (form σ (a k)) v = f k) :
      IsPeriod37 σ.Fp.length (spec σ) v ∧
      ∀ k ∈ σ.Re, k ∉ n.X.map a → dotB (form σ k) v = dotB (form σ t) v := by
    let z := spanShift (chartDirs σ.Fp σ.dir) v
    have hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z :=
      ⟨v, by funext k; simp [z]⟩
    have per (x) (hx : σ.Dom x) : target σ x = target σ (xorDir x z) := by
      apply hf x hx _ (dom_translate hx hz)
      intro k hk
      simp [xorDir, z, spanShift_chart37, ← hr k hk, form]
    constructor
    · intro y hy
      rw [← point_spec, ← point_spec, per (σ.point y) ⟨_, rfl⟩]
      have eq : σ.point (xorM145 y v) = xorDir (σ.point y) z := by
        funext k
        simp only [State145.point, xorDir, z, spanShift_chart37]
        rw [dotB_xorM_right145 _ y v ((mem_allMasks_iff145.mp hy).trans (mem_allMasks_iff145.mp hv).symm)
          ((length_form37 _ _ _).trans (mem_allMasks_iff145.mp hy).symm), Bool.xor_assoc]
      rw [eq]
    intro k hk hk'
    simpa only [z, spanShift_chart37, form] using h hz per hk ht hk' hu
  obtain ⟨v, hv, ht0, hv'⟩ := make false w
  obtain ⟨hp, hvu⟩ := acts hv hw hv'
  have real (k) (hk : k ∈ n.X) := real_of_mem hi (ha k hk).1
  obtain ⟨k, hk, s, hs, hne, _, hkv, hsv, eq⟩ := period_pair hm.inst hb hv hp
    (real i hi') (real j hj) ((hv' i hi').trans hwi) ((hv' j hj).trans hwj)
  have hsr : s ∈ n.X.map a := Classical.byContradiction fun hu' =>
    Bool.noConfusion (hsv.symm.trans ((hvu s hs hu').trans ht0))
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hsr
  obtain ⟨u, hu', ht1, hr'⟩ := make true (fun _ => false)
  have hz : ReadPeriod σ n a (fun _ => false) :=
    fun _ hx _ hy e => ha.agree hm.run hx hy (fun q hq => bxor_false145 (e q hq))
  have hkr : k ∈ n.X.map a := by
    apply Classical.byContradiction
    intro hnr
    have hh := eq u
    rw [hr' _ hr, hr' _ hi', hr' _ hj, (acts hu' hz hr').2 _ hk hnr, ht1] at hh
    contradiction
  obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hkr
  obtain ⟨e, _, _, he'⟩ := make false (fun k => decide (k = i))
  have hli : l ≠ i := fun e => hne (congrArg _ e)
  have hri : r ≠ i := by
    intro e
    rw [e, hv' i hi', hwi] at hsv
    contradiction
  have hji : j ≠ i := fun e => Bool.noConfusion (hwj.symm.trans (e.symm ▸ hwi))
  have hh := eq e
  simp [he' _ hl', he' _ hr, he' _ hi', he' _ hj, hli, hri, hji] at hh

#print axioms Uniform.rigid

end KnuthNet

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat}

/-- A counterexample to A with uniform unread names must read a basis.
    This also covers the range from ten to eighteen. -/
theorem Uniform.span (h : Uniform σ n a) (hi : Inst37 σ)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n) (ha : Reads σ n a)
    (hp : 8 < phi11 σ) (hv : (n.price : Int) + 7 ≤ phi11 σ) : Spans σ n a := by
  apply Classical.byContradiction
  intro hn
  have hm := ho.fit (inst11_of_inst37 hi)
  have hl := (h.basis hi hm ha hn).1
  have hq : phi11 σ = 6 * (σ.Fp.length : Int) - 2 * σ.Re.length := by
    simp [phi11, hi.noAux]
  have := ho.run.surplus hb
  have := hm.two_inputs hi (by omega)
  have he := (ha.span_or ho.run hi (by omega)).resolve_left hn (by omega)
  have hc := (ha.determines hm hi).three hi he.2 hp
  obtain ⟨i, hi', j, hj, hf⟩ := ha.cherry_period hi he.2 ho hb (by omega) (by omega)
  obtain ⟨k, hk, hki, hkj⟩ := third_name ho.run.lin.inputs hc i j
  exact h.rigid hi hm ha hn (by omega) he.2 (w := fun q => decide (q = i ∨ q = j))
    hf hk hi' (by simp [hki, hkj]) (by simp)

theorem Violation.span (h : Violation σ n a) : Spans σ n a :=
  Uniform.span h.uniform h.inst h.opt h.basic h.reads (by have := h.large; omega) h.bad

#print axioms Uniform.span
#print axioms Violation.span

end KnuthNet
