import KnuthConjecture.Network.Collision
import KnuthConjecture.Network.PeriodCost
import KnuthConjecture.LowerBound.Case5Cost

set_option autoImplicit false

/-! # Periods on the unread coordinates (Chapter 6, §2) -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {i j p : Nat}

theorem coord_equal (h : Inst11 σ) (hs : Same σ.Dom (coord i) (coord j)) :
    colEq145 σ.Fp σ.dir i j = true := by
  rw [colEq_true145]
  intro q hq
  have hx : σ.Dom σ.x0 := ⟨[], by funext l; simp [spanShift_nil_right37]⟩
  have hy : σ.Dom (pt145 σ.Fp σ.dir σ.x0 (fun k => decide (k = q))) := pt145_mem _ _ _ _
  have he := hs.diff hx hy
  simpa only [coord, pt145, lin145_unit _ _ h.pre.chart.nodup q _ hq, ← Bool.xor_assoc,
    Bool.xor_self, Bool.false_xor] using he

theorem pair_survives11 (h : Inst11 σ) (hi : i ∈ σ.Re) (hj : j ∈ σ.Re)
    (hu : σ.dir p i ≠ σ.dir p j) :
    zeroCol145 (σ.Fp.erase p) (pivotDirection (xor11 i j) σ.dir p) i = false := by
  apply Bool.eq_false_iff.mpr
  intro hz
  have hz' := (zeroCol_congr145 _ _ (xor11_colEq hu false)).symm.trans hz
  have hu' (k : Nat) (hk : k ∈ σ.Re)
      (he : zeroCol145 (σ.Fp.erase p) (pivotDirection (xor11 i j) σ.dir p) k = true) :
      σ.dir p k = true := by
    obtain ⟨t, ht, ho⟩ := h.nonzero k (h.pre.realSub k hk)
    by_cases e : t = p
    · exact e ▸ ho
    have hh := (zeroCol_true145 _ _ _).mp he t ((List.mem_erase_of_ne e).mpr ht)
    cases hn : σ.dir p k with
    | true => rfl
    | false =>
      unfold pivotDirection at hh
      split at hh <;> simp [xorDir, hn, ho] at hh

  exact hu ((hu' i hi hz).trans (hu' j hj hz').symm)

theorem pair_survives (h : Inst37 σ) (hi : i ∈ σ.Re) (hj : j ∈ σ.Re)
    (hu : σ.dir p i ≠ σ.dir p j) :
    zeroCol145 (σ.Fp.erase p) (pivotDirection (xor11 i j) σ.dir p) i = false :=
  pair_survives11 (inst11_of_inst37 h) hi hj hu

/-- The large-potential part of a putative failure of A. -/
structure Violation (σ : State145) (n : Net) (a : Nat → Nat) : Prop where
  inst : Inst37 σ
  opt : Opt σ.Dom (target σ) (Input σ) n
  basic : Basic n
  reads : Reads σ n a
  large : 20 ≤ phi11 σ
  bad : (n.price : Int) + 7 ≤ phi11 σ
  below : Below Lower σ

namespace Violation

theorem fit (h : Violation σ n a) : Fit σ n := h.opt.fit (inst11_of_inst37 h.inst)

theorem primary (h : Violation σ n a) (hi : i ∈ n.X) : ∃ p, Primary σ n i (a i) p :=
  h.reads.primary h.inst h.opt h.basic hi

theorem decreases (h : Violation σ n a) (hm : Fit τ n) (hd : τ.Fp.length < σ.Fp.length) :
    phi11 τ < phi11 σ := by
  have := h.bad
  have := h.large
  have hl := h.below.large hm
  by_cases hp : 14 < phi11 τ
  · have := hl hp hd
    omega
  omega

end Violation

/-- All unread coordinates have the same value on each period of the test. -/
def Uniform (σ : State145) (n : Net) (a : Nat → Nat) : Prop :=
  ∀ {z : Bits}, CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z →
    (∀ x, σ.Dom x → target σ x = target σ (xorDir x z)) →
    ∀ {i j}, i ∈ σ.Re → j ∈ σ.Re → i ∉ n.X.map a → j ∉ n.X.map a → z i = z j

/-- A restriction which preserves the computation. Even when a zero
    group is discarded, all the old points and answers remain valid. -/
def Restriction (σ τ : State145) : Prop :=
  ∀ x, τ.Dom x → σ.Dom x ∧ target τ x = target σ x

theorem restriction_of_sub (hi : Inst11 σ) (hs : Sub σ τ) : Restriction σ τ :=
  fun x hx => ⟨hs.dom _ hx, (hs.inst.pre.output hx).symm.trans
    ((hs.target x hx).trans (hi.pre.output (hs.dom _ hx)))⟩

/-- For a cut interchanged by a period both phases contain an accepting point. -/
theorem accepts_parallel (hi : Inst37 σ) {l : Signal11} (hl : BoolLinearForm l)
    (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true) {z : Bits}
    (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z) (hu : l z = true)
    (hr : ∀ x, σ.Dom x → target σ x = target σ (xorDir x z)) (b : Bool) :
    (cut11 σ l p b).Accepting := by
  have hc := inst11_of_inst37 hi
  have hs := X11.netCutSub hc hl hp ho b
  obtain ⟨x, hx, ht⟩ := (accepts_point hc).mp hi.accepting
  obtain ⟨y, hy, hb, hv⟩ : ∃ y, σ.Dom y ∧ l y = b ∧ target σ y = true := by
    by_cases he : l x = b
    · exact ⟨x, hx, he, ht⟩
    exact ⟨_, dom_translate hx hz, by rw [hl.map_xor, hu, Bool.xor_true, Bool.eq_not_of_ne he,
      Bool.not_not], (hr x hx).symm.trans ht⟩
  have h := (cut_dom11 hc hl hp ho b y).mpr ⟨hy, hb⟩
  exact (accepts_point hs.inst).mpr ⟨y, h, (restriction_of_sub hc hs y h).2.trans hv⟩

/-- A parallel section, with at most the group of the chosen pair
    forgotten. Its potential is at least the original potential. -/
structure Neutral (σ : State145) (n : Net) (i j p : Nat) (b : Bool) (ρ : State145) : Prop where
  pivot : p ∈ σ.Fp
  odd : σ.dir p i ≠ σ.dir p j
  fit : Fit ρ n
  accepts : ρ.Accepting
  opposite : (cut11 σ (xor11 i j) p (!b)).Accepting
  restriction : Restriction σ ρ
  dim : ρ.Fp.length + 1 = σ.Fp.length
  potential : phi11 σ ≤ phi11 ρ
  domain : ρ.Dom = (cut11 σ (xor11 i j) p b).Dom
  real : ρ.Re = (cut11 σ (xor11 i j) p b).Re
  kept : ∀ t ∈ (cut11 σ (xor11 i j) p b).S, t ≠ rep145 (sc11 σ i j p b) i → t ∈ ρ.S

theorem Reads.neutral (ha : Reads σ n a) (hi' : Inst37 σ) (h : Fit σ n)
    {z : Bits} (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z)
    (hr : ∀ x, σ.Dom x → target σ x = target σ (xorDir x z))
    (hi : i ∈ σ.Re) (hj : j ∈ σ.Re) (hui : i ∉ n.X.map a) (huj : j ∉ n.X.map a)
    (hn : z i ≠ z j) : ∃ p b ρ, Neutral σ n i j p b ρ := by
  have hne : i ≠ j := fun e => hn (congrArg z e)
  have hc := h.inst
  obtain ⟨p, hp, hu⟩ := hc.distinct i (hc.pre.realSub i hi) j (hc.pre.realSub j hj) hne
  let l := xor11 i j
  have hl : BoolLinearForm l := boolLinear_pair114 i j
  have ho : l (σ.dir p) = true := bne_iff_ne.mpr hu
  have sub (b) : Sub σ (cut11 σ l p b) := X11.netCutSub hc hl hp ho b
  have acc (b) := accepts_parallel hi' hl hp ho hz (bne_iff_ne.mpr hn) hr b
  by_cases low : ∃ b, phi11 σ ≤ phi11 (cut11 σ l p b)
  · obtain ⟨b, hb⟩ := low
    exact ⟨p, b, _, hp, hu, h.sub (sub b), acc b, acc (!b), restriction_of_sub hc (sub b),
      cut_dim11 _ hp b, hb, rfl, rfl, fun _ ht _ => ht⟩
  have price (b) : cost11 σ l p b ≤ 6 := by
    apply period_price hc hl hp ho hz (bne_iff_ne.mpr hn) hr b
    exact Int.sub_pos_of_lt (Int.lt_of_not_ge (fun e => low ⟨!b, e⟩))
  obtain ⟨b, hk, hnr, _, hclass⟩ := cancelling_phase hi' hp hi hj hne
    (pair_survives hi' hi hj hu) (xor11_colEq hu false)
  let k := rep145 (sect145 σ l p false) i
  let τ := cut11 σ l p b
  let ρ := cut11 σ l p (!b)
  have unread : ∀ t ∈ n.X, ¬Same τ.Dom (n.port t) (coord k) := by
    intro t ht hs
    have he := ((ha t ht).2.restrict (sub b).dom).symm.trans hs
    have he' := coord_equal (sub b).inst he.symm
    have hm : a t ∈ cls145 (sect145 σ l p b) k :=
      (mem_cls145 _ _ _).mpr ⟨(ha t ht).1, he'⟩
    have hm' : a t ∈ n.X.map a := List.mem_map.mpr ⟨t, ht, rfl⟩
    rcases hclass _ hm with e | e
    · exact hui (e ▸ hm')
    · exact huj (e ▸ hm')
  have hp1 : phi11 σ - phi11 τ ≤ 6 := price b
  have hkr : k ∈ ρ.Re := opposite_real hi' hp hk hnr
  have hd : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ hp b
  obtain ⟨u, hm, he, hR, hS, ed, et, hu'⟩ := (h.sub (sub b)).refund hk hnr unread
    (h.parallel_dependent (sub b) (sub (!b)) rfl rfl (.inl (acc (!b))) hkr unread)
  change u.Fp.length = τ.Fp.length at he
  change phi11 u = phi11 τ + 6 at hu'
  have hac : u.Accepting := by
    rw [accepts_point hm.inst, ed, et]
    exact (accepts_point (sub b).inst).mp (acc b)
  refine ⟨p, b, u, hp, hu, hm, hac, acc (!b), ?_, by omega, by omega, ed, hR, ?_⟩
  · unfold Restriction
    rw [ed, et]
    exact restriction_of_sub hc (sub b)
  intro t ht hn'
  rw [hS]
  exact (List.mem_erase_of_ne hn').mpr ht

#print axioms Reads.neutral

/-- If no proper accepting restriction can keep the potential, any two
    unread names must agree on every period. -/
theorem Reads.uniform_of_descent (ha : Reads σ n a) (hi' : Inst37 σ) (h : Fit σ n)
    (dec : ∀ τ, Fit τ n → τ.Accepting → τ.Fp.length < σ.Fp.length →
      Restriction σ τ → phi11 τ < phi11 σ) : Uniform σ n a := by
  intro z hz hr i j hi hj hui huj
  apply Classical.byContradiction
  intro hn
  obtain ⟨_, _, _, e⟩ := ha.neutral hi' h hz hr hi hj hui huj hn
  exact Int.not_lt_of_ge e.potential
    (dec _ e.fit e.accepts (Nat.le_of_eq e.dim) e.restriction)

#print axioms Reads.uniform_of_descent

namespace Violation

theorem uniform (h : Violation σ n a) : Uniform σ n a :=
  h.reads.uniform_of_descent h.inst h.fit fun _ hm _ hd _ => h.decreases hm hd

#print axioms uniform

end Violation
end KnuthNet

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {i j p : Nat}

theorem difference_direction {x y : Bits} (hx : σ.Dom x) (hy : σ.Dom y) :
    CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) (xorDir x y) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  obtain ⟨w, hw⟩ := spanShift_xor (chartDirs σ.Fp σ.dir) u v
  refine ⟨w, ?_⟩
  funext k
  simp only [xorDir, hu, hv, hw, Bool.false_xor]
  rw [xor_exchange, Bool.xor_self, Bool.false_xor]

def Separates (D : Domain) (n : Net) : Prop :=
  ∀ x, D x → ∀ y, D y → (∀ q ∈ n.X, n.v x q = n.v y q) → x = y

def RealReads (σ : State145) (n : Net) : Prop :=
  ∀ q ∈ n.X, ∃ t ∈ σ.Re, Same σ.Dom (n.port q) (coord t)

/-- If reads distinguish all points and use only real coordinates, refund
    all the zero groups without any further cuts. -/
theorem Fit.refund_all {σ : State145} (h : Fit σ n) (hs : Separates σ.Dom n) (hr : RealReads σ n) :
    ∃ τ : State145, Fit τ n ∧ τ.Fp.length = σ.Fp.length ∧ τ.Re = σ.Re ∧ aux145 τ = 0 := by
  by_cases ha : ∀ i ∈ σ.S, i ∈ σ.Re
  · exact ⟨σ, h, rfl, rfl, Nat.sub_eq_zero_of_le (nodup_length_le145 _ _ h.inst.pre.Snodup ha)⟩
  obtain ⟨i, hi, hh, _⟩ := preferred_aux ha
  have hn : ∀ q ∈ n.X, ¬Same σ.Dom (n.port q) (coord i) := by
    intro q hq he
    obtain ⟨t, ht, ht'⟩ := hr q hq
    have hc := coord_equal h.inst (ht'.symm.trans he)
    obtain ⟨p, hp, hd⟩ := h.inst.distinct t (h.inst.pre.realSub _ ht) i hi (fun e => hh (e ▸ ht))
    exact hd ((colEq_true145 _ _ _ _).mp hc p hp)
  have hd : ∀ z, CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z → z i = true →
      (∀ j ∈ σ.S, j ≠ i → z j = false) → False := by
    intro z hz hu hf
    have hx : σ.Dom σ.x0 := ⟨[], by funext l; simp [spanShift_nil_right37]⟩
    have hy := dom_translate hx hz
    have he := hs _ hx _ hy (by
      intro q hq
      obtain ⟨t, ht, ht'⟩ := hr q hq
      exact ht'.agree hx hy (by
        simp [coord, xorDir, hf t (h.inst.pre.realSub _ ht) (fun e => hh (e ▸ ht))]))
    have := congrFun he i
    cases ex : σ.x0 i <;> simp [xorDir, ex, hu] at this
  obtain ⟨τ, hm, hf, he, ht, hd', _, _⟩ := h.refund hi hh hn hd
  obtain ⟨ρ, hu, hk, hr', hz⟩ := hm.refund_all (by rwa [hd']) (by
    unfold RealReads
    rw [he, hd']
    exact hr)
  exact ⟨ρ, hu, hk.trans hf, hr'.trans he, hz⟩
termination_by σ.S.length
decreasing_by
  rw [ht, List.length_erase_of_mem hi]
  have := List.length_pos_of_mem hi
  omega

namespace Violation

theorem separates_on_unread (h : Violation σ n a) (hs : Sub σ τ) (hi : i ∈ σ.Re)
    (hu : i ∉ n.X.map a) (hf : Fixed τ.Dom (coord i)) : Separates τ.Dom n := by
  intro x hx y hy he
  let z := xorDir x y
  have hz := difference_direction (hs.dom _ hx) (hs.dom _ hy)
  have read (k) (hk : k ∈ n.X) : z (a k) = false := by
    have hh := (h.reads k hk).2.symm.agree (hs.dom _ hx) (hs.dom _ hy) (he k hk)
    change x (a k) = y (a k) at hh
    simp [z, xorDir, hh]
  have per (u) (hu' : σ.Dom u) : target σ u = target σ (xorDir u z) :=
    h.reads.agree h.opt.run hu' (dom_translate hu' hz) (fun k hk => by simp [xorDir, read k hk])
  have hi' : z i = false := by
    have e : x i = y i := hf.eq hx hy
    simp [z, xorDir, e]
  apply coset_unique_a1 _ _ h.inst.normal.chart _ _ _ (hs.dom _ hx) (hs.dom _ hy)
  intro k hk
  apply bxor_false145
  change z k = false
  by_cases hm : k ∈ n.X.map a
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    exact read t ht
  exact (h.uniform hz per (real_of_mem h.inst (h.inst.normal.pivotsSub k hk)) hi hm hu).trans hi'

theorem real_after_unread (h : Violation σ n a) (hi : i ∈ σ.Re) (hu : i ∉ n.X.map a)
    (hp : p ∈ σ.Fp) (ho : σ.dir p i = true) (b : Bool) :
    RealReads (cut11 σ (input11 i) p b) n := by
  intro q hq
  let P := sect145 σ (input11 i) p b
  let j := a q
  have hc := h.fit.inst
  have hjS : j ∈ σ.S := (h.reads q hq).1
  have hj := real_of_mem h.inst hjS
  have hn : zeroCol145 P.Fp P.dir j = false := by
    apply Bool.eq_false_iff.mpr
    intro hz
    have he := (primary_zero hc (hc.pre.realSub _ hi) ho hjS).mp hz
    exact hu (List.mem_map.mpr ⟨q, hq, he⟩)
  have uniq (k) (hk : k ∈ P.S) (he : colEq145 P.Fp P.dir j k = true) : j = k := by
    apply Classical.byContradiction
    intro hne
    have hd := section_pair_distinct145 hc.distinct hjS hk hne he
    have he' := lift_vanishing ho (boolLinear_pair114 j k) (fun t ht => by
      change xor (P.dir t j) (P.dir t k) = false
      rw [(colEq_true145 _ _ _ _).mp he t ht, Bool.xor_self])
    obtain ⟨u, hm⟩ := h.primary hq
    obtain ⟨t, ht, ht'⟩ := hm.no_triangle h.below h.large h.bad i hi k (real_of_mem h.inst hk)
    have hh : xor (σ.dir t j) (σ.dir t k) = σ.dir t i := by
      simpa [show xor (σ.dir p j) (σ.dir p k) = true from bne_iff_ne.mpr hd] using he' t ht
    apply ht'
    change _ = σ.dir t j
    rw [← hh, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hr : rep145 P j = j := (uniq _ (rep_colEq145 P hjS).1 (rep_colEq145 P hjS).2).symm
  have hm : mem145 P j = [j] := by
    apply filter_single37 _ _ j hc.pre.Renodup hj (by simp [hn, hr])
    intro k hk hkj
    have he : rep145 P k ≠ j := by
      intro he
      have ha := (rep_colEq145 P (hc.pre.realSub _ hk)).2
      rw [he] at ha
      exact hkj (uniq k (hc.pre.realSub _ hk) (colEq_symm145 ha)).symm
    simp [he]
  refine ⟨j, List.mem_filter.mpr ⟨(mem_reps145 P j).mpr
    ⟨(mem_nz145 P j).mpr ⟨hjS, hn⟩, hr⟩, decide_eq_true ?_⟩,
    (h.reads q hq).2.restrict (X11.netCutSub hc (coordinateEvaluation_boolLinear i) hp ho b).dom⟩
  change mcoef145 P j % 3 ≠ 0
  simpa [mcoef145, hm] using gam_ne145 P j

end Violation
end KnuthNet

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

/-- On fixing an unread member of a triangle all remaining reads separate
    points. The other two members can cancel, and all zero groups can
    then be refunded. This avoids a separate full-rank hypothesis. -/
theorem Violation.triangleFree {σ : State145} {n : Net} {a : Nat → Nat}
    (h : Violation σ n a) : TriangleFree σ := by
  intro j hj k hk i hi
  apply Classical.byContradiction
  intro hn
  have he : ∀ t ∈ σ.Fp, xor (σ.dir t j) (σ.dir t k) = σ.dir t i :=
    fun t ht => Classical.byContradiction fun hu => hn ⟨t, ht, hu⟩
  have hu : i ∉ n.X.map a := by
    intro hh
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hh
    obtain ⟨p, hp⟩ := h.primary hq
    exact hn (hp.no_triangle h.below h.large h.bad j hj k hk)
  have hc := h.fit.inst
  obtain ⟨p, hp, ho⟩ := h.inst.normal.nonzero i (hc.pre.realSub i hi)
  obtain ⟨hne, hz, hcol⟩ := triangle_collision h.inst hi hp ho hj hk he
  obtain ⟨b, _, _, hpz, _⟩ := cancelling_phase h.inst hp hj hk hne hz hcol
  let τ := cut11 σ (input11 i) p b
  have sub : Sub σ τ := X11.netCutSub hc (coordinateEvaluation_boolLinear i) hp ho b
  have sep := h.separates_on_unread sub hi hu (show Fixed τ.Dom (coord i) from
    ⟨b, fun x hx => ((cut_dom11 hc (coordinateEvaluation_boolLinear i) hp ho b x).mp hx).2⟩)
  obtain ⟨ρ, hm, hd, hr, ha⟩ := (h.fit.sub sub).refund_all sep (h.real_after_unread hi hu hp ho b)
  have dim : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ hp b
  have hl := h.decreases hm (by omega)
  let P := sect145 σ (input11 i) p b
  have h1 : 0 < hOne145 P := List.length_pos_of_mem (List.mem_filter.mpr ⟨hi, cut_zero11 ho⟩)
  have h2 : 0 < (pairZ145 P).length := List.length_pos_of_mem hpz
  have count : σ.Re.length = hOne145 P + τ.Re.length + (pairB145 P).length +
      2 * (pairZ145 P).length := (section_counts_distinct145 hc.pre hc.distinct
        (ell := input11 i) hp b).1
  rw [phi11, phi11, ha, h.inst.noAux, hr, hd] at hl
  omega

#print axioms Violation.triangleFree

end KnuthNet
