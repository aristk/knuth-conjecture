import KnuthConjecture.Network.PrivatePair

set_option autoImplicit false

/-! # Avoiding the rank-four exception in the all-private case

At potential twenty there are five independent signs. A cut reaching
the exception must fix their parity. A branching output of the
reversible system involves at most four of the signs.
-/

namespace KnuthNet
open KnuthMatrix KnuthChart

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {q : Nat}

def SafeCut (σ : State145) (s : Sig) : Prop :=
  22 ≤ phi11 σ ∨ (σ.Fp.length = 5 ∧ σ.Re.length = 5 ∧ ¬Same σ.Dom s (parityOver σ.Re))

private theorem five_unit (hi : Inst37 σ) (hf : σ.Fp.length = 5) (hm : σ.Re.length = 5)
    (i) (hi' : i ∈ σ.Fp) : parityOver σ.Re (σ.dir i) = true := by
  have sub (j) (hj : j ∈ σ.Fp) := real_of_mem hi (hi.normal.pivotsSub _ hj)
  have rev := mem_of_length145 _ _ hi.normal.chart.nodup sub (by omega)
  rw [par_congr (fun j hj => hi.normal.chart.coordinate i hi' j (rev j hj)),
    count_unit, count_once hi.normal.Renodup (sub i hi')]
  rfl

theorem SafeCut.bound {s : Sig} (h : SafeCut σ s) (hi : Inst37 σ) (hp : 20 ≤ phi11 σ)
    (ih : Below Lower σ) (ht : Fit τ n) (hd : τ.Fp.length < σ.Fp.length)
    (hc : phi11 σ - phi11 τ ≤ 6) (hsub : ∀ i ∈ τ.Re, i ∈ σ.Re)
    (hl : Fixed τ.Dom (parityOver σ.Re) →
      Fixed σ.Dom (parityOver σ.Re) ∨ Same σ.Dom (parityOver σ.Re) s) :
    phi11 τ ≤ (n.price : Int) + 6 := by
  rcases h with h | ⟨hf, hm, hn⟩
  · exact ih.large ht (by omega) hd
  obtain ⟨ρ, sub, hρ, hu, fit⟩ := ht.clean (ht.inst.accepts (by omega)) (by omega)
  have hr := sub_rank sub
  rcases ih ρ hρ (by omega) n fit with hh | ⟨he, _⟩
  · omega
  have := he.rank
  rcases sub.dim with eq | hlt
  · subst ρ
    exfalso
    have perm : τ.Re.Perm σ.Re := by
      have rev := mem_of_length145 _ _ ht.inst.pre.Renodup hsub (by have := he.length; omega)
      apply List.perm_iff_count.mpr
      intro i
      by_cases e : i ∈ τ.Re
      · rw [count_once ht.inst.pre.Renodup e, count_once hi.normal.Renodup (hsub i e)]
      rw [List.count_eq_zero.mpr e, List.count_eq_zero.mpr (fun hh => e (rev i hh))]
    have hpar := parityOver_boolLinear σ.Re
    have fix : Fixed τ.Dom (parityOver σ.Re) := by
      refine ⟨parityOver σ.Re τ.x0, ?_⟩
      rintro x ⟨mask, rfl⟩
      change parityOver σ.Re (xorDir τ.x0 (spanShift (chartDirs τ.Fp τ.dir) mask)) = _
      rw [hpar.map_xor, lin_span_zero11 hpar _ ?_ mask, Bool.xor_false]
      intro z hz
      obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hz
      rw [← par_perm perm, he.relation _ hi']
    rcases hl fix with hconst | hs
    · obtain ⟨i, hi'⟩ := List.exists_mem_of_length_pos (show 0 < σ.Fp.length by omega)
      have hx : σ.Dom σ.x0 := ⟨[], by funext l; simp [spanShift_nil_right37]⟩
      have hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) (σ.dir i) := by
        refine ⟨σ.Fp.map (fun q => decide (q = i)), ?_⟩
        funext j
        simp [spanShift_map145, lin145_unit _ _ hi.normal.chart.nodup i j hi']
      have := hconst.eq hx (dom_translate hx hz)
      rw [hpar.map_xor, five_unit hi hf hm i hi'] at this
      simp at this
    exact hn hs.symm
  omega

theorem Violation.five (h : Violation σ n a) (once : ∀ i ∈ n.X, n.d i = 1)
    (hp : ¬22 ≤ phi11 σ) :
    σ.Fp.length = 5 ∧ σ.Re.length = 5 ∧ excess n.L n.Y 2 = 4 := by
  have := h.repeat_or_excess.resolve_left (by
    rintro ⟨i, hi, hd⟩
    rw [once i hi] at hd
    omega)
  have := h.large
  have := phi_even11 σ
  have := phi_le h.fit.inst
  have := h.span.length
  have := h.opt.run.beta h.basic
  have hv := h.bad
  unfold Net.price at hv
  have eq : phi11 σ = 6 * (σ.Fp.length : Int) - 2 * σ.Re.length := by
    simp [phi11, h.inst.noAux]
  omega

theorem Violation.safe_branch (h : Violation σ n a) (once : ∀ i ∈ n.X, n.d i = 1)
    (hq : q ∈ n.Y) (hd : 3 ≤ n.d q) : SafeCut σ (n.port q) := by
  by_cases hp : 22 ≤ phi11 σ
  · exact .inl hp
  obtain ⟨hf, hm, hex⟩ := h.five once hp
  refine .inr ⟨hf, hm, ?_⟩
  intro he
  obtain ⟨I, J, perm, iso⟩ := h.opt.run.lin.square.inverse_rows hq
  obtain ⟨U, Z, minor, _⟩ := iso.minor (h.opt.run.lin.square.perm perm) hq
  have len : I.length ≤ 4 := by
    have br (i) (hi : i ∈ U) : 3 ≤ n.L.count i := by
      by_cases e : q = i
      · exact e ▸ hd
      have hu := minor.1.mem_iff.mpr (List.mem_append_left Z hi)
      apply h.basic.normal.branch i hu
      rw [perm.flatten.count_eq, List.flatten_append, List.count_append]
      exact Nat.le_trans (iso.two hu (minor.2.2.1 i hi) e) (Nat.le_add_right _ _)
    have hle := sum_le_of_mem (L := U) (f := fun _ => 1) (g := fun i => n.L.count i - 2)
      (fun i hi => by have := br i hi; omega)
    rw [List.map_const', List.sum_replicate_nat, minor.2.1] at hle
    rw [excess, (minor.1.map _).sum_nat, List.map_append, List.sum_append] at hex
    omega
  have row (r) (hr : r ∈ I) : (r.filter n.X.contains).length ≤ 1 := by
    have hr' := perm.mem_iff.mpr (List.mem_append_left J hr)
    have mem (i) (hi : i ∈ r.filter n.X.contains) : i ∈ privateInputs n.X n.R n.P r := by
      obtain ⟨hir, hi⟩ := List.mem_filter.mp hi
      have hx := List.contains_iff_mem.mp hi
      exact privateInputs.mem.mpr ⟨hir, hx, once i hx⟩
    by_cases hn : r.filter n.X.contains = []
    · simp [hn]
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hn
    exact nodup_length_le145 _ [i] ((h.basic.normal.distinct _ hr').filter _)
      (fun j hj => List.mem_singleton.mpr (h.no_private_row hr' (mem j hj) (mem i hi)))
  have ub (L : Rows) (hs : ∀ r ∈ L, r ∈ I) : (places n.X L).length ≤ L.length := by
    induction L with
    | nil => simp [places]
    | cons r L ih =>
      have : (r.filter (fun i => n.X.contains i)).length ≤ 1 := row r (hs r List.mem_cons_self)
      have := ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
      simp only [places, List.flatten_cons, List.filter_append, List.length_append, List.length_cons] at *
      omega
  let L := places n.X I
  obtain ⟨i, hi, hn⟩ : ∃ i ∈ σ.Fp, i ∉ L.map a := by
    apply Classical.byContradiction
    intro hall
    have hl := nodup_length_le145 σ.Fp (L.map a) h.inst.normal.chart.nodup
      (fun i hi => Classical.byContradiction fun e => hall ⟨i, hi, e⟩)
    have : L.length ≤ I.length := ub I (fun _ hi => hi)
    rw [List.length_map] at hl
    omega
  have hx : σ.Dom σ.x0 := ⟨[], by funext l; simp [spanShift_nil_right37]⟩
  have hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) (σ.dir i) := by
    refine ⟨σ.Fp.map (fun q => decide (q = i)), ?_⟩
    funext j
    simp [spanShift_map145, lin145_unit _ _ h.inst.normal.chart.nodup i j hi]
  have hy := dom_translate hx hz
  have eq := h.opt.run.lin.isolate h.opt.run.holds hq perm iso
  have hh := he.symm.trans eq
  have hsub := mem_of_length145 σ.Fp σ.Re h.inst.normal.chart.nodup
    (fun j hj => real_of_mem h.inst (h.inst.normal.pivotsSub j hj)) (by omega)
  have hval : parityOver σ.Re σ.x0 = parityOver σ.Re (xorDir σ.x0 (σ.dir i)) := by
    apply hh.agree hx hy
    apply par_congr
    intro k hk
    have hk' := (places.mem.mp hk).2
    apply (h.reads k hk').2.agree hx hy
    have ne : a k ≠ i := fun e => hn (List.mem_map.mpr ⟨k, hk, e⟩)
    have hm' := hsub _ (real_of_mem h.inst (h.reads k hk').1)
    simp [coord, xorDir, h.inst.normal.chart.coordinate i hi _ hm', unitDir, ne]
  rw [(parityOver_boolLinear _).map_xor, five_unit h.inst hf hm i hi] at hval
  simp at hval

#print axioms SafeCut.bound
#print axioms Violation.safe_branch

end KnuthNet
