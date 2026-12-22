import KnuthConjecture.Network.Kernel
import KnuthConjecture.Network.ChoiceTable
import KnuthConjecture.Network.CycleBound

set_option autoImplicit false

/-! # A search on the ports of the ordinary part of a network -/

namespace KnuthNet.TableSearch

open KnuthMatrix

variable {D : Domain} {s : Sig} {A : Sig → Prop} {n : Net} {v : Values}
  {t p d : Nat} {U L X : List Nat} {f : Nat → Nat} {e : Samples D s t}

theorem Displays.parity (h : Displays e v U f) :
    Shows e (par v U) (codeXor (U.map f)) := by
  induction U with
  | nil => exact ⟨false, by simp [par, parityOver, codeXor]⟩
  | cons j U ih =>
    obtain ⟨a, ha⟩ := h j List.mem_cons_self
    obtain ⟨b, hb⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨xor a b, fun i hi => ?_⟩
    change xor (wire v j (e.row i)) (par v U (e.row i)) =
      xor _ ((f j ^^^ codeXor (U.map f)).testBit i)
    rw [ha i hi, hb i hi, Nat.testBit_xor, xor_exchange]

/-- Sums of selected columns cover all internal linear signals. -/
theorem Displays.linear (h : Displays e n.v n.X f) (hr : Runs D s n)
    (hx : ∀ i ∈ n.X, f i ∈ X) (hm : ∀ i ∈ places n.X n.R, f i ∈ X.take p) :
    ∀ q ∈ n.U, ∃ y ∈ X.drop p ++ sums (X.take p), Shows e (n.port q) y := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · have hs : f q ∈ X.take p ++ X.drop p := by simpa using hx q hq
    refine ⟨_, ?_, h _ hq⟩
    exact List.mem_append.mpr ((List.mem_append.mp hs).elim
      (fun he => .inr (sums.contains he)) Or.inl)
  obtain ⟨I, J, hp, hi⟩ := hr.lin.square.inverse_rows hq
  have sub (j) (hj : j ∈ places n.X I) : j ∈ places n.X n.R :=
    places.mem.mpr ⟨hp.flatten.mem_iff.mpr (by
      rw [List.flatten_append]
      exact List.mem_append_left _ (places.mem.mp hj).1),
      (places.mem.mp hj).2⟩
  have ha : Displays e n.v (places n.X I) f := fun j hj => h j (places.mem.mp hj).2
  exact ⟨_, List.mem_append_right _ (sums.code fun j hj => hm _ (sub j hj)),
    ha.parity.same (hr.lin.isolate hr.holds hq hp hi)⟩

theorem active_part (ho : Opt D s A n) (ht : ¬Fixed D s) :
    ∃ U : List Nat, Active D s U n.G n.v n.o ∧ ∀ i ∈ U, i ∈ n.U := by
  let U := n.U.filter (refs n.G n.o).contains
  refine ⟨U, ⟨ho.run.chain.narrow List.filter_sublist ?_, ho.run.sound,
    ho.run.result, ho.live, fun i hi => List.contains_iff_mem.mp (List.mem_filter.mp hi).2,
    ho.run.lin.names.filter _, ho.different ht⟩, fun _ hi => (List.mem_filter.mp hi).1⟩
  exact fun i hi => List.mem_filter.mpr ⟨(mem_ports.mp hi).2,
    List.contains_iff_mem.mpr (mem_ports.mp hi).1⟩

theorem Active.pool {G : Program} {o : Nat} (hu : Active D s U G v o)
    (hg : G.length ≤ d) (h : ∀ q ∈ U, ∃ y ∈ L, Shows e (wire v q) y) :
    anyChoice (allows t d) (d+1) L [] = true := by
  have ex (i) : ∃ y, i ∈ U → y ∈ L ∧ Shows e (wire v i) y := by
    by_cases hi : i ∈ U
    · obtain ⟨y, hy⟩ := h _ hi
      exact ⟨y, fun _ => hy⟩
    exact ⟨0, fun he => (hi he).elim⟩
  let f i := Classical.choose (ex i)
  have he (i) (hi : i ∈ U) : f i ∈ L ∧ Shows e (wire v i) (f i) :=
    Classical.choose_spec (ex i) hi
  have hw : Displays e v U f := fun i hi => (he i hi).2
  apply anyChoice.sound (U := U.map f) (by rw [List.length_map]; have := hu.length; omega)
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    exact (he _ hi).1
  intro M hm
  rw [List.append_nil] at hm
  exact Bool.and_eq_true_iff.mpr ⟨hu.cover hw hm, adequate e d hu hw hg hm⟩

theorem pool (ho : Opt D s A n) (ht : ¬Fixed D s) (hg : n.G.length ≤ d)
    (h : ∀ q ∈ n.U, ∃ y ∈ L, Shows e (n.port q) y) :
    anyChoice (allows t d) (d+1) L [] = true := by
  obtain ⟨U, hu, mem⟩ := active_part ho ht
  exact hu.pool hg (fun i hi => h _ (mem _ hi))

#print axioms pool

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

end KnuthNet.TableSearch
