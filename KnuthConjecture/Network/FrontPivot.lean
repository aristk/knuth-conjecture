import KnuthConjecture.Network.FiveParity

set_option autoImplicit false

/-! # Charging an auxiliary input to the first AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n m : Net} {a : Nat → Nat} {g : Box} {G : Program}
    {q : Nat} {I J : Rows} {r : Row}

theorem Rebuilt.block {D : Domain} {s : Sig} {f : Wiring} (h : Rebuilt D s n m f)
    (hg : g ∈ n.G) (ha : g.a ∈ n.P) (hb : g.b ∈ n.P) (hd : Fixed D (n.port g.dst))
    (hx : Fixed D (n.port g.a) ↔ ¬Fixed D (n.port g.b)) : 1 ≤ bonus f n.G n.o := by
  apply bonus.block hg
  have step := h.action g hg
  have dest := h.faithful g.dst (List.mem_append_right _ (mem_ids.mpr ⟨g, hg, rfl⟩))
  have copy (i) (hi : i ∈ n.P) (he : f g.dst = f i) : f i = none := by
    rw [he] at dest
    exact (h.marks i hi).mpr ((h.faithful i (List.mem_append_left _ hi)).fixed (dest.symm.fixed hd))
  rw [← h.marks g.a ha, ← h.marks g.b hb] at hx
  cases ea : f g.a <;> cases eb : f g.b <;> simp [ea, eb] at hx
  · simp [Box.step, ea, eb] at step
    rcases step with e | e
    · have := copy _ hb (e.trans eb.symm)
      simp [eb] at this
    simp [blocked, ea, eb, e]
  · simp [Box.step, ea, eb] at step
    rcases step with e | e
    · have := copy _ ha (e.trans ea.symm)
      simp [ea] at this
    simp [blocked, ea, eb, e]

/-- Fix an auxiliary operand of the first AND. The other phase is
    inexpensive whenever the blocking phase costs more than six. -/
theorem front_section (hi : Inst37 σ) (ho : Opt σ.Dom (target σ) (Input σ) n)
    (hb : Basic n) (hp : 20 ≤ phi11 σ) (ih : Below Lower σ) (safe : SafeCut σ (n.port q))
    (hg : n.G = g :: G) (hc : g.conj = true)
    (hq : q ∈ n.Y) (he : g.a = q ∨ g.b = q) :
    ∃ τ, Sub σ τ ∧ τ.Fp.length < σ.Fp.length ∧ Fixed τ.Dom (n.port q) ∧
      phi11 σ - phi11 τ ≤ 6 ∧ (∀ m, Fit τ m → phi11 τ ≤ (m.price : Int) + 6) ∧
      ((Fixed τ.Dom (n.port g.dst) ∧ (Fixed τ.Dom (n.port g.a) ↔ ¬Fixed τ.Dom (n.port g.b))) ∨
        phi11 σ - phi11 τ ≤ 4) := by
  have ht := nonconstant hi (by omega)
  have hh := inst11_of_inst37 hi
  have hm : g ∈ n.G := by rw [hg]; exact List.mem_cons_self
  have chain := ho.run.chain
  rw [hg] at chain
  have vary (k) (hk : k ∈ n.U) : ¬Fixed σ.Dom (n.port k) := by
    rcases List.mem_append.mp hk with hx | hy
    · exact ho.nonconstant ht k hx
    exact ho.aux_varies ht hb hy
  obtain ⟨l, hl, hs⟩ := ho.affine q (List.mem_append_right _ hq)
  obtain ⟨p, hmem, hu⟩ : ∃ p ∈ σ.Fp, l (σ.dir p) = true := by
    apply Classical.byContradiction
    intro hn
    have hz : ∀ d ∈ chartDirs σ.Fp σ.dir, l d = false := by
      intro d hd
      obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp hd
      exact Bool.eq_false_iff.mpr fun e => hn ⟨p, hmem, e⟩
    apply ho.aux_varies ht hb hq
    apply hs.fixed
    refine ⟨l σ.x0, ?_⟩
    rintro x ⟨mask, rfl⟩
    change l (xorDir σ.x0 (spanShift (chartDirs σ.Fp σ.dir) mask)) = _
    rw [hl.map_xor, lin_span_zero11 hl _ hz mask, Bool.xor_false]
  have op := ho.run.sound g hm
  unfold Box.ok at op
  rw [hc] at op
  obtain ⟨u, w, hw⟩ := (show ∃ u w : Bool, Same σ.Dom (n.port g.dst)
    (fun x => (xor u (n.port g.a x)) && (xor w (n.port g.b x))) from op)
  obtain ⟨c, hphase⟩ := hs.phase
  let b := xor c (if g.a = q then u else w)
  obtain ⟨d, hc', hcheap⟩ : ∃ d, cost11 σ l p d ≤ 6 ∧ (d = b ∨ cost11 σ l p d ≤ 4) := by
    by_cases h : cost11 σ l p b ≤ 6
    · exact ⟨b, h, .inl rfl⟩
    have := cost_avg11 hh l hmem b
    have := cost_even11 σ l p b
    exact ⟨!b, by omega, .inr (by omega)⟩
  let τ := cut11 σ l p d
  have sub : Sub σ τ := X11.netCutSub hh hl hmem hu d
  have eq (x) (hx : τ.Dom x) : l x = d := ((cut_dom11 hh hl hmem hu d _).mp hx).2
  have fix : Fixed τ.Dom (n.port q) := (hs.restrict sub.dom).fixed ⟨d, eq⟩
  have dim : τ.Fp.length < σ.Fp.length := Nat.le_of_eq (cut_dim11 _ hmem d)
  refine ⟨τ, sub, dim, fix, hc', ?_, ?_⟩
  · intro m hm
    apply safe.bound hi hp ih hm dim hc'
    · intro i hi'
      have hn := (mem_reps145 (sect145 σ l p d) i).mp (sub.inst.pre.realSub i hi')
      exact real_of_mem hi ((mem_nz145 _ i).mp hn.1).1
    intro hfix
    have ha : Affine σ.Dom (parityOver σ.Re) :=
      ⟨_, parityOver_boolLinear _, Same.refl _ _⟩
    exact (ha.on_half hl hh hmem hu hfix).imp_right (fun e => e.trans hs.symm)
  rcases hcheap with ed | ec
  · have fd : Fixed τ.Dom (n.port g.dst) := by
      apply (hw.restrict sub.dom).fixed
      refine ⟨false, fun x hx => ?_⟩
      have ex : n.port q x = if g.a = q then u else w := by
        simp [hphase x (sub.dom _ hx), eq x hx, ed, b]
      by_cases e : g.a = q
      · simp [e, ex]
      simp [he.resolve_left e, ex, e]
    have diff : Fixed τ.Dom (n.port g.a) ↔ ¬Fixed τ.Dom (n.port g.b) := by
      have hn (fa : Fixed τ.Dom (n.port g.a)) (fb : Fixed τ.Dom (n.port g.b)) : False := by
        have h1 := (ho.affine _ chain.1).on_half hl hh hmem hu fa
        have h2 := (ho.affine _ chain.2.1).on_half hl hh hmem hu fb
        exact ho.operands ht g hm ((h1.resolve_left (vary _ chain.1)).trans
          (h2.resolve_left (vary _ chain.2.1)).symm)
      refine ⟨hn, fun h => ?_⟩
      rcases he with e | e
      · rwa [e]
      exact (h (e.symm ▸ fix)).elim
    exact .inl ⟨fd, diff⟩
  exact .inr ec

/-- Charge the blocking side if its price is at most six.
    Otherwise the other side costs at most four. -/
theorem front_pivot (hi : Inst37 σ) (ho : Opt σ.Dom (target σ) (Input σ) n)
    (hb : Basic n) (ih : Below Lower σ) (hp : 20 ≤ phi11 σ) (safe : SafeCut σ (n.port q))
    (hg : n.G = g :: G) (hc : g.conj = true) (hq : q ∈ n.Y) (he : g.a = q ∨ g.b = q)
    (hr : n.R.Perm (I ++ J)) (his : Isolates n.Y I q) (ha : r ∈ I) :
    phi11 σ + directPrice n.X n.R n.P q r ≤ (n.price : Int) + 11 := by
  have hm : g ∈ n.G := by rw [hg]; exact List.mem_cons_self
  have chain := ho.run.chain
  rw [hg] at chain
  obtain ⟨τ, sub, _, fix, cost, bound, hcheap⟩ := front_section hi ho hb hp ih safe hg hc hq he
  have hfit := (ho.fit (inst11_of_inst37 hi)).sub sub
  obtain ⟨m, f, hm', hsave⟩ := hfit.run.pivot hb (varies_large sub.inst (by omega))
    hq fix hr his ha
  have := bound _ (hfit.rebuilt hm')
  rcases hcheap with ⟨fd, diff⟩ | ec
  · have := hm'.block hm (mem_ports.mpr ⟨(box_refs hm _).1, chain.1⟩)
      (mem_ports.mpr ⟨(box_refs hm _).2, chain.2.1⟩) fd diff
    omega
  omega

#print axioms front_pivot

/-- If all primaries are private, every auxiliary argument of the first
    AND has just one defining occurrence and one use. Some pivot row
    avoiding this argument saves four units. -/
theorem Violation.front_private (h : Violation σ n a) (safe : SafeCut σ (n.port q))
    (once : ∀ i ∈ n.X, n.d i = 1) (hg : n.G = g :: G) (hc : g.conj = true)
    (hq : q ∈ n.Y) (he : g.a = q ∨ g.b = q) :
    n.d q = 2 ∧ n.R.flatten.count q = 1 ∧ n.P.count q = 1 ∧
    ∃ I J r, n.R.Perm (I ++ J) ∧ Isolates n.Y I q ∧ r ∈ I ∧ q ∉ r ∧
      directPrice n.X n.R n.P q r = 4 := by
  have ht := nonconstant h.inst (by have := h.large; omega)
  have hv := h.bad
  have gm : g ∈ n.G := by rw [hg]; exact List.mem_cons_self
  have port : q ∈ n.P := mem_ports.mpr ⟨he.elim
    (fun e => e ▸ (box_refs gm n.o).1) (fun e => e ▸ (box_refs gm n.o).2), List.mem_append_right _ hq⟩
  have hpq := List.count_pos_iff.mpr port
  have hrq := List.count_pos_iff.mpr (h.opt.run.lin.square.det.mem hq)
  have hd : n.d q = n.R.flatten.count q + n.P.count q := List.count_append
  obtain ⟨I, J, perm, iso⟩ := h.opt.run.lin.square.inverse_rows hq
  have low (r) (hr : r ∈ I) : directPrice n.X n.R n.P q r ≤ 4 := by
    have := front_pivot h.inst h.opt h.basic h.below h.large safe hg hc hq he perm iso hr
    omega
  have mem (r) (hr : r ∈ I) := perm.mem_iff.mpr (List.mem_append_left J hr)
  have bound (r) (hr : r ∈ I) (i) (hi : i ∈ r) (hx : i ∈ n.X) :
      n.d q ≤ 3 ∧ (q ∉ r → n.d q = 2 ∧ directPrice n.X n.R n.P q r = 4) := by
    have h1 := List.length_pos_of_mem (show i ∈ privateInputs n.X n.R n.P r from
      privateInputs.mem.mpr ⟨hi, hx, once i hx⟩)
    have h2 := h.opt.run.wide _ (mem _ hr)
    have h3 := low r hr
    have h4 : (n.R.flatten ++ n.P).count q = n.d q := rfl
    unfold directPrice at h3 ⊢
    by_cases hqr : q ∈ r
    · rw [count_once (h.basic.normal.distinct _ (mem _ hr)) hqr] at h3
      exact ⟨by omega, fun e => (e hqr).elim⟩
    rw [List.count_eq_zero.mpr hqr] at h3 ⊢
    omega
  let L := places n.X I
  have eq : Same σ.Dom (n.port q) (par n.v L) :=
    h.opt.run.lin.isolate h.opt.run.holds hq perm iso
  have size : 2 ≤ L.length := by
    cases el : L with
    | nil =>
      rw [el] at eq
      exact (h.opt.aux_varies ht h.basic hq (eq.fixed (Fixed.const _ false))).elim
    | cons i l =>
      cases l with
      | cons => simp
      | nil =>
        have hi := (places.mem.mp (show i ∈ L by simp [el])).2
        rw [el] at eq
        exact (h.opt.aux_not_input ht h.basic hq hi
          (eq.trans (Same.of_eq (fun _ _ => by simp [par, parityOver, Net.port, wire])))).elim
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (show 0 < L.length by omega)
  obtain ⟨hm, hx⟩ := places.mem.mp hi
  obtain ⟨r, hr, hir⟩ := List.mem_flatten.mp hm
  have deg := (bound r hr i hir hx).1
  have cnt : I.flatten.count q = 1 := by
    have hh := (iso.odd hq).mpr rfl
    rw [perm.flatten.count_eq, List.flatten_append, List.count_append] at hd
    omega
  obtain ⟨u, S, _, hu, _, _, hS⟩ := places_one cnt
  have hu' := mem u (hu.mem_iff.mpr List.mem_cons_self)
  have hs : ∃ v ∈ S, ∃ k ∈ v, k ∈ n.X := by
    apply Classical.byContradiction
    intro hn
    have empty : (S.flatten.filter n.X.contains) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      obtain ⟨hk, hx'⟩ := List.mem_filter.mp hk
      obtain ⟨v, hv, hkv⟩ := List.mem_flatten.mp hk
      exact hn ⟨v, hv, k, hkv, List.contains_iff_mem.mp hx'⟩
    have len : L.length = (u.filter n.X.contains).length := by
      rw [show L = I.flatten.filter n.X.contains from rfl, (hu.flatten.filter _).length_eq,
        List.flatten_cons, List.filter_append, empty, List.append_nil]
    have sub (j) (hj : j ∈ u.filter n.X.contains) : j ∈ privateInputs n.X n.R n.P u := by
      obtain ⟨hj, hj'⟩ := List.mem_filter.mp hj
      have hX := List.contains_iff_mem.mp hj'
      exact privateInputs.mem.mpr ⟨hj, hX, once _ hX⟩
    have hl := nodup_length_le145 _ [i] ((h.basic.normal.distinct u hu').filter n.X.contains)
    have hiu : i ∈ u.filter n.X.contains := by
      have hh := (hu.flatten.filter n.X.contains).mem_iff.mp hi
      simpa [empty] using hh
    have := hl (fun j hj => List.mem_singleton.mpr (h.no_private_row hu' (sub j hj) (sub i hiu)))
    simp only [List.length_cons, List.length_nil] at this
    omega
  obtain ⟨v, hv', k, hkv, hk⟩ := hs
  have hm' := hu.mem_iff.mpr (List.mem_cons_of_mem u hv')
  have hn : q ∉ v := fun e => hS (List.mem_flatten.mpr ⟨v, hv', e⟩)
  obtain ⟨hd', hc'⟩ := (bound v hm' k hkv hk).2 hn
  exact ⟨hd', by omega, by omega, I, J, v, perm, iso, hm', hn, hc'⟩

#print axioms Violation.front_private

end KnuthNet
