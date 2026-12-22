import KnuthConjecture.Network.Kernel
import KnuthConjecture.Network.Active
import KnuthConjecture.Network.SignSum
import KnuthConjecture.Network.CycleBound

set_option autoImplicit false

/-! # Independent signals at the inputs of the ordinary circuit -/

namespace KnuthNet

open KnuthMatrix

variable {D : Domain} {s : Sig} {A : Sig → Prop} {n : Net} {v : Values}
  {U : List Nat}

theorem active_part (ho : Opt D s A n) (ht : ¬Fixed D s) :
    ∃ U : List Nat, Active D s U n.G n.v n.o ∧ ∀ i ∈ U, i ∈ n.U := by
  let U := n.U.filter (refs n.G n.o).contains
  refine ⟨U, ⟨ho.run.chain.narrow List.filter_sublist ?_, ho.run.sound,
    ho.run.result, ho.live, fun i hi => List.contains_iff_mem.mp (List.mem_filter.mp hi).2,
    ho.run.lin.names.filter _, ho.different ht⟩, fun _ hi => (List.mem_filter.mp hi).1⟩
  exact fun i hi => List.mem_filter.mpr ⟨(mem_ports.mp hi).2,
    List.contains_iff_mem.mpr (mem_ports.mp hi).1⟩

private theorem eval_linear {l : Sig} (hl : BoolLinearForm l) (B : List Bits) (v : List Bool) :
    l (spanShift B v) = dotB (B.map l) v := by
  induction B generalizing v with
  | nil => exact hl.zero
  | cons u B ih =>
    cases v with
    | nil => exact hl.zero
    | cons b v =>
      cases b
      · exact ih v
      exact (hl.map_xor u (spanShift B v)).trans (congrArg (xor (l u)) (ih v))

open KnuthChart KnuthSpectrum KnuthEquality

/-- If no nonzero shift fixes the available forms, they span the chart.
    For a noncritical list this follows from the period bound. In the case of equality, each pattern
    of changes to the input forms is realized by a shift. -/
theorem Active.basis {σ : State145} {G : Program} {o : Nat}
    (h : Active σ.Dom (target σ) U G v o) (hi : Inst37 σ)
    (kernel : Balanced σ → ∀ w, Shift σ w →
      (∀ i ∈ U, v σ.x0 i = v (xorDir σ.x0 w) i) → w = fun _ => false)
    (hk : σ.Re.length + 2 ≤ 2 * σ.Fp.length)
    (ha : ∀ i ∈ U, Affine σ.Dom (wire v i)) :
    σ.Fp.length ≤ U.length ∧ (U.length = σ.Fp.length → ∀ d : Bits, ∃ z, Shift σ z ∧
      ∀ i ∈ U, ∀ x, σ.Dom x → xor (v x i) (v (xorDir x z) i) = d i) := by
  let B := chartDirs σ.Fp σ.dir
  have ex (i) : ∃ l, i ∈ U → BoolLinearForm l ∧ Same σ.Dom (wire v i) l := by
    by_cases h : i ∈ U
    · obtain ⟨l, hl⟩ := ha _ h
      exact ⟨l, fun _ => hl⟩
    exact ⟨fun _ => false, fun e => (h e).elim⟩
  let l i := Classical.choose (ex i)
  have he (i) (hi : i ∈ U) : BoolLinearForm (l i) ∧ Same σ.Dom (wire v i) (l i) :=
    Classical.choose_spec (ex i) hi
  let L := U.map (fun i => B.map (l i))
  have hl : ∀ w ∈ L, w.length = σ.Fp.length := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    simp [B, chartDirs]
  have hr : Ann0_145 σ.Fp.length L := by
    intro z hz horth
    apply Classical.byContradiction
    intro hn
    have hz' : Shift σ (spanShift B z) := ⟨z, by funext j; simp [B]⟩
    have same (i) (hi' : i ∈ U) (x) (hx : σ.Dom x) :
        v x i = v (xorDir x (spanShift B z)) i := by
      obtain ⟨lin, hs⟩ := he i hi'
      apply hs.agree hx (dom_translate hx hz')
      rw [lin.map_xor, eval_linear lin, horth _ (List.mem_map.mpr ⟨i, hi', rfl⟩), Bool.xor_false]
    apply hn
    apply full (inst11_of_inst37 hi) hi.noAux z hz
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ((mem_freq (inst11_of_inst37 hi) w).mp hw)
    rw [← spanShift_chart37]
    refine congrFun (kernel (critical_of_period hi hk hz hn ?_) _ hz'
      (fun j hj => same j hj _ (base σ))) i
    intro y hy
    rw [← point_spec, ← point_spec]
    have hx : σ.Dom (σ.point y) := ⟨_, rfl⟩
    have hm : σ.point (xorM145 y z) = xorDir (σ.point y) (spanShift B z) := by
      funext j
      simp only [State145.point, xorDir, spanShift_chart37, B]
      rw [dotB_xorM_right145 _ _ _ ((mem_allMasks_iff145.mp hy).trans (mem_allMasks_iff145.mp hz).symm)
        ((length_form37 _ _ _).trans (mem_allMasks_iff145.mp hy).symm), Bool.xor_assoc]
    rw [hm, h.result.agree hx (dom_translate hx hz') (h.chain.agree h.sound hx
      (dom_translate hx hz') (fun j hj => same j hj _ hx))]
  have hr' := length_ge_of_ann0_145 _ L hl hr
  rw [show L.length = U.length by simp [L]] at hr'
  refine ⟨hr', ?_⟩
  intro size d
  obtain ⟨t, _, eq⟩ := phi_surj145 _ L hl hr (by simp [L, size])
    (y' := U.map d) (mem_allMasks_iff145.mpr (by simp [size]))
  simp only [phi145, L, List.map_map, List.map_inj_left, Function.comp_def] at eq
  let z := spanShift B t
  have hz : Shift σ z := ⟨t, by funext j; simp [z, B]⟩
  refine ⟨z, hz, ?_⟩
  intro i hi' x hx
  obtain ⟨hb, same⟩ := he i hi'
  exact (same.diff hx (dom_translate hx hz)).trans (by
    rw [hb.map_xor, eval_linear hb, eq i hi']
    simp)

#print axioms Active.basis

theorem Active.rank {σ : State145} {G : Program} {o : Nat}
    (h : Active σ.Dom (target σ) U G v o) (hi : Inst37 σ) (hu : ¬Balanced σ)
    (hk : σ.Re.length + 2 ≤ 2 * σ.Fp.length)
    (ha : ∀ i ∈ U, Affine σ.Dom (wire v i)) : σ.Fp.length ≤ G.length + 1 := by
  exact Nat.le_trans (h.basis hi (fun hb => (hu hb).elim) hk ha).1 h.length

#print axioms Active.rank

end KnuthNet
