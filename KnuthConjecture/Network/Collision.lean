import KnuthConjecture.Network.PrimaryStep

set_option autoImplicit false

/-! # Cancelling pairs on parallel sections (Chapter 6, §§1–3) -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n : Net} {q i j p : Nat} {b : Bool}

/-- If a group is real on the opposite section and unread on this one,
    it cannot have a free direction here. The same translation would
    preserve all reads on the opposite section, contradicting sensitivity. -/
theorem Fit.parallel_dependent (h : Fit σ n) (ht : Sub σ τ) (hu : Sub σ ρ)
    (hs : ρ.S = τ.S) (hd : chartDirs ρ.Fp ρ.dir = chartDirs τ.Fp τ.dir)
    (hp : ρ.Accepting ∨ 4 < phi11 ρ) (hr : j ∈ ρ.Re)
    (hn : ∀ k ∈ n.X, ¬ Same τ.Dom (n.port k) (coord j))
    (z : Bits) (hz : CosetPts (fun _ => false) (chartDirs τ.Fp τ.dir) z) (hj : z j = true)
    (hf : ∀ k ∈ τ.S, k ≠ j → z k = false) : False := by
  obtain ⟨x, hx, hx', he⟩ := free_sensitive_of_accept_or_large hu.inst hp hr (z := z) (hd.symm ▸ hz) hj
    (fun k hk => hf k (hs ▸ hu.inst.pre.realSub k hk))
  have hy : τ.Dom τ.x0 := by
    refine ⟨[], ?_⟩
    funext k
    simp [spanShift_nil_right37]
  have hy' := dom_translate hy hz
  apply he
  apply (h.sub hu).run.agree hx hx'
  intro k hk
  have eq : n.port k τ.x0 = n.port k (xorDir τ.x0 z) := by
    rcases atom_iff.mp ((h.sub ht).atoms k hk) with hc | ⟨t, hm, ha⟩
    · exact hc.eq hy hy'
    apply ha.agree hy hy'
    simp [coord, xorDir, hf t hm (fun e => hn k hk (e ▸ ha))]
  rcases atom_iff.mp (h.atoms k hk) with hc | ⟨t, _, ha⟩
  · exact hc.eq (hu.dom _ hx) (hu.dom _ hx')
  have e : τ.x0 t = xor (τ.x0 t) (z t) := ha.symm.agree (ht.dom _ hy) (ht.dom _ hy') eq
  have he' : z t = false := by
    cases hu : τ.x0 t <;> cases hv : z t <;> simp [hu, hv] at e ⊢
  exact ha.agree (hu.dom _ hx) (hu.dom _ hx') (by simp [coord, xorDir, he'])

/-- A cancelling representative comes from exactly two real terms. -/
theorem cancelled_length (h : Inst37 σ) {l : Signal11} (hp : p ∈ σ.Fp)
    (hj : j ∈ (cut11 σ l p b).S) (hz : j ∉ (cut11 σ l p b).Re) :
    (mem145 (sect145 σ l p b) j).length = 2 := by
  let P := sect145 σ l p b
  have hk : j ∈ reps145 P := hj
  have he : mcoef145 P j % 3 = 0 := by
    apply Classical.byContradiction
    exact fun hn => hz (List.mem_filter.mpr ⟨hk, decide_eq_true hn⟩)
  have hi := inst11_of_inst37 h
  obtain ⟨_, hl, hm, _, h1⟩ := section_class_distinct145 hi.pre hi.distinct hp b hk
  obtain ⟨hnz, hr⟩ := (mem_reps145 P _).mp hk
  obtain ⟨hjS, hne⟩ := (mem_nz145 P _).mp hnz
  have hjm : j ∈ mem145 P j := by
    have hm := mem_mem145 P (i := j) (real_of_mem h hjS) hne
    rwa [hr] at hm
  have := List.length_pos_of_mem hjm
  have ha : (mem145 P j).length ≠ 1 := fun e => h1 e he
  change (mem145 P j).length ≤ (cls145 P j).length at hm
  change (cls145 P j).length ≤ 2 at hl
  change (mem145 P j).length = 2
  omega

theorem opposite_real (h : Inst37 σ) {l : Signal11} (hp : p ∈ σ.Fp)
    (hj : j ∈ (cut11 σ l p b).S) (hz : j ∉ (cut11 σ l p b).Re) :
    j ∈ (cut11 σ l p (!b)).Re := by
  have hi := inst11_of_inst37 h
  have hs := phase_swap_distinct145 hi.pre hi.distinct hp b hj (cancelled_length h hp hj hz)
  exact List.mem_filter.mpr ⟨hj, decide_eq_true (fun hh =>
    hz (List.mem_filter.mpr ⟨hj, decide_eq_true (hs.mp hh)⟩))⟩

theorem coord_varies {s : Nat} (h : Inst11 σ) (hi : s ∈ σ.S) : ¬Fixed σ.Dom (coord s) := by
  intro he
  obtain ⟨p, hp, ho⟩ := h.nonzero s hi
  have hit (b : Bool) : ∃ x, σ.Dom x ∧ x s = b := by
    let τ := cut11 σ (input11 s) p b
    have hx : τ.Dom τ.x0 := ⟨[], by funext l; simp [spanShift_nil_right37]⟩
    exact ⟨_, (cut_dom11 h (coordinateEvaluation_boolLinear s) hp ho b _).mp hx⟩
  obtain ⟨x, hx, h0⟩ := hit false
  obtain ⟨y, hy, h1⟩ := hit true
  exact Bool.false_ne_true (h0.symm.trans ((he.eq hx hy).trans h1))

theorem Fit.two_fixed_of_varies (h : Fit σ n) (hb : Basic n) (hv : ¬Fixed σ.Dom (target σ))
    (hq : q ∈ n.X) (hj : j ∈ n.X) (hne : q ≠ j)
    (fq : Fixed σ.Dom (n.port q)) (fj : Fixed σ.Dom (n.port j)) :
    ∃ m, Fit σ m ∧ m.price + 4 ≤ n.price := by
  obtain ⟨_, _, hm, hc⟩ := h.run.lin.fix_pair h.run.holds hq hj hne fq fj
  obtain ⟨m, _, hr, _, he⟩ := h.run.move hb hv hm
  have h1 : 0 < (n.R.flatten ++ n.P).count q := List.count_pos_iff.mpr (hb.used q hq)
  have h2 : 0 < (n.R.flatten ++ n.P).count j := List.count_pos_iff.mpr (hb.used j hj)
  unfold Net.linearCost at he
  exact ⟨m, h.rebuilt hr, by omega⟩

theorem Fit.two_fixed (h : Fit σ n) (hb : Basic n) (hv : 10 < phi11 σ)
    (hq : q ∈ n.X) (hj : j ∈ n.X) (hne : q ≠ j)
    (fq : Fixed σ.Dom (n.port q)) (fj : Fixed σ.Dom (n.port j)) :
    ∃ m, Fit σ m ∧ m.price + 4 ≤ n.price :=
  h.two_fixed_of_varies hb (varies_large h.inst hv) hq hj hne fq fj

namespace Primary

theorem cost_four (h : Primary σ n q i p) (ih : Below Lower σ) (hp : 20 ≤ phi11 σ)
    (hv : (n.price : Int) + 7 ≤ phi11 σ) (b : Bool) :
    cost11 σ (input11 i) p b = 4 := by
  have hd : 0 < n.d q := List.count_pos_iff.mpr (h.basic.used _ h.input)
  have hav := cost_input11 (inst11_of_inst37 h.inst) (h.inst.normal.realSub i h.real)
    h.pivot h.odd b
  rw [ite_eq_left h.real] at hav
  have h0 := h.cost_bound ih hp b
  have h1 := h.cost_bound ih hp (!b)
  have := cost_even11 σ (input11 i) p b
  omega

/-- A cancelling pair on an accepting phase of cost four would
    either pay for two input fixations or refund six units. -/
theorem no_zero_on (h : Primary σ n q i p) (ih : Below Lower σ)
    (hp : 14 ≤ phi11 σ) (hx : phi11 σ ≠ 18) (hv : (n.price : Int) + 7 ≤ phi11 σ)
    (cost : ∀ b, cost11 σ (input11 i) p b = 4) (b : Bool)
    (ha : (cut11 σ (input11 i) p b).Accepting) :
    let τ := cut11 σ (input11 i) p b
    ∀ j ∈ τ.S, j ∈ τ.Re := by
  intro τ j hj
  apply Classical.byContradiction
  intro hr
  let ρ := cut11 σ (input11 i) p (!b)
  have hi := inst11_of_inst37 h.inst
  have hl := coordinateEvaluation_boolLinear i
  have ht : Sub σ τ := X11.netCutSub hi hl h.pivot h.odd b
  have hu : Sub σ ρ := X11.netCutSub hi hl h.pivot h.odd (!b)
  have hc : phi11 σ - phi11 τ = 4 := cost b
  have hc' : phi11 σ - phi11 ρ = 4 := cost (!b)
  have hd : τ.Fp.length < σ.Fp.length := Nat.le_of_eq (cut_dim11 _ h.pivot b)
  have hf := h.opt.fit hi
  have fq : Fixed τ.Dom (n.port q) := (h.same.restrict ht.dom).fixed
    ⟨b, fun x hx => ((cut_dom11 hi hl h.pivot h.odd b x).mp hx).2⟩
  have hn : ∀ k ∈ n.X, ¬ Same τ.Dom (n.port k) (coord j) := by
    intro k hk he
    have hne : q ≠ k := by
      intro e
      subst k
      exact coord_varies ht.inst hj (he.symm.fixed fq)
    obtain ⟨u, hs, ha', he', hd', fj⟩ := zero_section ht.inst ha (by omega) hj hr
    obtain ⟨m, hm, hlen⟩ := (hf.sub (sub_trans ht hs)).two_fixed_of_varies h.basic
      (varies hs.inst ha' (by omega)) h.input hk hne (fq.restrict hs.dom) ((he.restrict hs.dom).fixed fj)
    have := ih.bound hm ha' (by omega) (by omega)
    omega
  have hj' : j ∈ ρ.Re := opposite_real h.inst h.pivot hj hr
  obtain ⟨u, hm, hd', _, _, _, _, he⟩ := (hf.sub ht).refund hj hr hn
    (hf.parallel_dependent ht hu rfl rfl (.inr (by omega)) hj' hn)
  have := ih.large hm (by omega) (by omega)
  omega

/-- In a violation of A at potential at least twenty, no primary cut
    at a read name can leave a zero group, in either phase. -/
theorem no_zero (h : Primary σ n q i p) (ih : Below Lower σ) (hp : 20 ≤ phi11 σ)
    (hv : (n.price : Int) + 7 ≤ phi11 σ) (b : Bool) :
    let τ := cut11 σ (input11 i) p b
    ∀ j ∈ τ.S, j ∈ τ.Re := by
  have cost := h.cost_four ih hp hv
  have hc := cost b
  unfold cost11 at hc
  exact h.no_zero_on ih (by omega) (by omega) hv cost b
    ((cut_inst11 (inst11_of_inst37 h.inst) _ h.pivot b).accepts (by omega))

#print axioms no_zero

end Primary
end KnuthNet

namespace KnuthChart

variable {σ : State145} {i j p : Nat} {l : Signal11}

/-- A colliding pair is the whole class. In one phase it cancels. -/
theorem cancelling_phase (h : Inst37 σ) (hp : p ∈ σ.Fp) (hi : i ∈ σ.Re) (hj : j ∈ σ.Re)
    (hne : i ≠ j) (hn : zeroCol145 (σ.Fp.erase p) (pivotDirection l σ.dir p) i = false)
    (hc : colEq145 (σ.Fp.erase p) (pivotDirection l σ.dir p) i j = true) :
    let k := rep145 (sect145 σ l p false) i
    ∃ b, k ∈ (cut11 σ l p b).S ∧ k ∉ (cut11 σ l p b).Re ∧
      k ∈ pairZ145 (sect145 σ l p b) ∧
      ∀ t ∈ cls145 (sect145 σ l p b) k, t = i ∨ t = j := by
  intro k
  let P := sect145 σ l p false
  have hh := inst11_of_inst37 h
  have hiS := h.normal.realSub i hi
  have hjS := h.normal.realSub j hj
  have hk : k ∈ reps145 P := rep_mem_reps145 P ((mem_nz145 P i).mpr ⟨hiS, hn⟩)
  have he : rep145 P j = k := rep_congr145 P hjS (colEq_symm145 hc)
  have hsub : ∀ t ∈ [i,j], t ∈ mem145 P k := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact mem_mem145 P hi hn
    · rw [← he]
      exact mem_mem145 P hj ((zeroCol_congr145 _ _ hc).symm.trans hn)
  have hcls : ∀ t ∈ [i,j], t ∈ cls145 P k :=
    fun t ht => (mem_cls_of_mem145 P h.normal.realSub (hsub t ht)).1
  have hnd : [i,j].Nodup := by simp [hne]
  have hu : (cls145 P k).length ≤ 2 :=
    section_cls_le_distinct145 hh.pre hh.distinct l p false k
  have hm : (mem145 P k).length = 2 := by
    have hu' := nodup_length_le145 (mem145 P k) _ (h.normal.Renodup.filter _)
      (fun t (ht : t ∈ mem145 P k) => (mem_cls_of_mem145 P h.normal.realSub ht).1)
    have hl := nodup_length_le145 _ _ hnd hsub
    simp only [List.length_cons, List.length_nil] at hl
    omega
  have hz : ∃ b, mcoef145 (sect145 σ l p b) k % 3 = 0 := by
    by_cases hz : mcoef145 P k % 3 = 0
    · exact ⟨false, hz⟩
    exact ⟨!false, (phase_swap_distinct145 hh.pre hh.distinct hp false hk hm).mpr hz⟩
  obtain ⟨b, hb⟩ := hz
  refine ⟨b, hk, fun he => (of_decide_eq_true (List.mem_filter.mp he).2) hb,
    List.mem_filter.mpr ⟨hk, decide_eq_true ⟨hm, hb⟩⟩, ?_⟩
  intro t ht
  simpa using mem_of_length145 _ _ hnd hcls hu t ht

theorem triangle_collision (h : Inst37 σ) (hi : i ∈ σ.Re) (ep : p ∈ σ.Fp) (ho : σ.dir p i = true)
    {j k : Nat} (hj : j ∈ σ.Re) (hk : k ∈ σ.Re)
    (he : ∀ q ∈ σ.Fp, xor (σ.dir q j) (σ.dir q k) = σ.dir q i) :
    j ≠ k ∧ zeroCol145 (σ.Fp.erase p) (pivotDirection (input11 i) σ.dir p) j = false ∧
      colEq145 (σ.Fp.erase p) (pivotDirection (input11 i) σ.dir p) j k = true := by
  have hiS := h.normal.realSub i hi
  have hjS := h.normal.realSub j hj
  refine ⟨?_, ?_, ?_⟩
  · intro e
    obtain ⟨q, hq, hv⟩ := h.normal.nonzero i hiS
    have := he q hq
    simp [e, hv] at this
  · apply Bool.eq_false_iff.mpr
    intro hz
    have e := (primary_zero (inst11_of_inst37 h) hiS ho hjS).mp hz
    obtain ⟨q, hq, hv⟩ := h.normal.nonzero k (h.normal.realSub k hk)
    have hh := he q hq
    rw [e, hv] at hh
    cases ex : σ.dir q i <;> simp [ex] at hh
  · rw [colEq_true145]
    intro q hq
    have hq' := he q (List.mem_of_mem_erase hq)
    have hp' := (he p ep).trans ho
    unfold pivotDirection input11
    split
    · rename_i hqi
      unfold xorDir
      apply bxor_false145
      rw [KnuthNet.xor_exchange, hq', hqi, hp']
      rfl
    · rename_i hqi
      exact bxor_false145 (hq'.trans (Bool.eq_false_iff.mpr hqi))


end KnuthChart

namespace KnuthNet

open KnuthChart

theorem Primary.no_triangle {σ : State145} {n : Net} {q i p : Nat}
    (h : Primary σ n q i p) (ih : Below Lower σ) (hp : 20 ≤ phi11 σ)
    (hv : (n.price : Int) + 7 ≤ phi11 σ) :
    ∀ j ∈ σ.Re, ∀ k ∈ σ.Re, ∃ t ∈ σ.Fp, xor (σ.dir t j) (σ.dir t k) ≠ σ.dir t i := by
  intro j hj k hk
  apply Classical.byContradiction
  intro hn
  obtain ⟨hne, hz, hc⟩ := triangle_collision h.inst h.real h.pivot h.odd hj hk
    (fun t ht => Classical.byContradiction fun he => hn ⟨t, ht, he⟩)
  obtain ⟨b, hm, hr, _⟩ := cancelling_phase h.inst h.pivot hj hk hne hz hc
  exact hr (h.no_zero ih hp hv b _ hm)

#print axioms Primary.no_triangle

end KnuthNet
