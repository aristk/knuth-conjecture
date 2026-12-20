import KnuthConjecture.Network.Chart
import KnuthConjecture.Network.Literal

set_option autoImplicit false

namespace KnuthChart

open ValidateWeightedGENormalization (referencesInput)
open KnuthSpectrum

theorem real_of_mem {σ : State145} (h : Inst37 σ) {i : Nat} (hi : i ∈ σ.S) : i ∈ σ.Re := by
  have h0 := h.noAux
  unfold aux145 at h0
  exact mem_of_length145 σ.Re σ.S h.normal.Renodup h.normal.realSub (by omega) i hi

#print axioms real_of_mem

/-- No nonzero shift fixes all coordinates read by the circuit. -/
def ReadSpan (σ : State145) : Prop :=
  ∀ v ∈ allMasks σ.Fp.length,
    (∀ i ∈ σ.S, referencesInput σ.c i = true → dotB (form σ i) v = false) →
      v = zerosM145 σ.Fp.length

theorem read_bound {σ : State145} (hs : ReadSpan σ) : σ.Fp.length ≤ reads145 σ := by
  let R := σ.S.filter (referencesInput σ.c)
  have hA : Ann0_145 σ.Fp.length (R.map (form σ)) := by
    intro v hv horth
    apply hs v hv
    intro i hi hr
    exact horth _ (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, hr⟩, rfl⟩)
  have hlen : ∀ w ∈ R.map (form σ), w.length = σ.Fp.length := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact length_form37 σ.Fp σ.dir i
  simpa only [List.length_map, R, reads145] using length_ge_of_ann0_145 _ _ hlen hA

#print axioms read_bound

/-- Translation preserving every read input also preserves acceptance. -/
theorem unread_period {σ : State145} (h : Inst37 σ) {v : List Bool}
    (hv : v ∈ allMasks σ.Fp.length)
    (hor : ∀ i ∈ σ.S, referencesInput σ.c i = true → dotB (form σ i) v = false) :
    IsPeriod37 σ.Fp.length (spec σ) v := by
  intro y hy
  have hyl := mem_allMasks_iff145.mp hy
  have hvl := mem_allMasks_iff145.mp hv
  have eq : circuitOutput σ.c (σ.point (xorM145 y v)) = circuitOutput σ.c (σ.point y) := by
    apply circuitOutput_congr37
    intro i hi
    have hi0 := hor i (h.normal.covers i hi) hi
    simp only [State145.point, spanShift_chart37]
    rw [dotB_xorM_right145 _ y v (hyl.trans hvl.symm)
      ((length_form37 σ.Fp σ.dir i).trans hyl.symm), hi0, Bool.xor_false]
  unfold spec
  rw [← out_iff_spec37 σ h.normal, ← out_iff_spec37 σ h.normal, eq]

#print axioms unread_period

/-- A read input supplies a fixed frequency. A period changing any other
    frequency would then force at least 2f - 2 real coordinates. -/
theorem rank_of_three {σ : State145} (h : Inst37 σ)
    (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length) (hu : 0 < reads145 σ) :
    ReadSpan σ := by
  have hf := full (inst11_of_inst37 h) h.noAux
  have hm := mem_freq (inst11_of_inst37 h)
  intro v hv hor
  have hp := unread_period h hv hor
  unfold reads145 at hu
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos hu
  obtain ⟨hiS, hir⟩ := List.mem_filter.mp hi
  have hiF := (hm (form σ i)).mpr (List.mem_map.mpr ⟨i, real_of_mem h hiS, rfl⟩)
  apply hf v hv
  intro w hw
  cases hd : dotB w v with
  | false => rfl
  | true =>
    have hbound := period2f37 _ _ v hv hp _ hiF (hor i hiS hir) w hw hd
    rw [full_rank hf] at hbound
    have hnc : nc145 σ.Fp.length (spec σ) ≤ σ.Re.length :=
      nc_coef_le37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir
    omega

#print axioms rank_of_three

theorem constant_bound {σ : State145} (h : Inst37 σ)
    (hc : ∀ x, σ.Dom x → circuitOutput σ.c x = true) : phi11 σ ≤ 0 := by
  have hz := spec_zero145 σ.Fp.length (spec σ) (fun y _ =>
    (out_iff_spec37 σ h.normal y).mp (hc (σ.point y) ⟨y, rfl⟩))
  have he : freqs37 σ.Fp.length (spec σ) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨hl, _, hn⟩ := (mem_freqs37 _ _ _).mp hw
    exact hn (hz w (mem_allMasks_iff145.mpr hl))
  have hr : rank37 σ.Fp.length (spec σ) = 0 := by
    rw [rank37, he]
    rfl
  rw [← Q_eq (inst11_of_inst37 h) h.noAux, Q37, hr]
  omega

#print axioms constant_bound

theorem literal_bound_chart {σ : State145} (h : Inst37 σ) {i : Nat} (hi : i ∈ σ.Re)
    (b : Bool) (hc : ∀ x, σ.Dom x → circuitOutput σ.c x = xor (x i) b) : phi11 σ ≤ 4 := by
  have h11 := inst11_of_inst37 h
  have hf := (mem_freq h11 (form σ i)).mpr (List.mem_map.mpr ⟨i, hi, rfl⟩)
  rw [← Q_eq h11 h.noAux]
  apply literal_bound _ _ (full h11 h.noAux) _ hf (xor (σ.x0 i) (!b))
  intro y _
  rw [← out_iff_spec37 σ h.normal y, hc (σ.point y) ⟨y, rfl⟩]
  unfold State145.point form
  rw [spanShift_chart37]
  cases b <;> cases σ.x0 i <;> simp

#print axioms literal_bound_chart

theorem reads_bound {σ : State145} (h : Inst37 σ) (hr : reads145 σ ≤ 1) :
    phi11 σ ≤ 4 := by
  by_cases hall : ∀ x, σ.Dom x → circuitOutput σ.c x = true
  · exact Int.le_trans (constant_bound h hall) (by omega)
  obtain ⟨y, hy⟩ := h.accepting
  have hmem : ∀ k, referencesInput σ.c k = true → k ∈ σ.S.filter (referencesInput σ.c) :=
    fun k hk => List.mem_filter.mpr ⟨h.normal.covers k hk, hk⟩
  cases he : σ.S.filter (referencesInput σ.c) with
  | nil =>
    exfalso
    apply hall
    intro x _
    rw [← hy]
    apply circuitOutput_congr37
    intro k hk
    have := hmem k hk
    simp [he] at this
  | cons i rest =>
    rw [reads145, he, List.length_cons] at hr
    have ht : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hi : i ∈ σ.Re := by
      have hm : i ∈ σ.S.filter (referencesInput σ.c) := by rw [he]; exact List.mem_cons_self
      exact real_of_mem h (List.mem_filter.mp hm).1
    let g (t : Bool) := circuitOutput σ.c (fun _ => t)
    have hout : ∀ x : Nat → Bool, circuitOutput σ.c x = g (x i) := by
      intro x
      apply circuitOutput_congr37
      intro k hk
      have heq : k = i := by simpa [he, ht] using hmem k hk
      rw [heq]
    by_cases hg : g true = g false
    · exfalso
      apply hall
      intro x _
      have hconst : ∀ t, g t = g false := by intro t; cases t <;> simp [hg]
      rw [← hy, hout x, hout (σ.point y), hconst, hconst (σ.point y i)]
    apply literal_bound_chart h hi (g false)
    intro x _
    rw [hout x]
    cases x i
    · exact (Bool.false_xor _).symm
    · rw [Bool.true_xor, Bool.eq_not_of_ne hg]

#print axioms reads_bound

theorem size_three {σ : State145} (h : Inst37 σ) (hq : 4 < phi11 σ) :
    1 ≤ σ.c.length ∧ 2 ≤ reads145 σ ∧ 3 ≤ vWeight37 σ := by
  have hg : 1 ≤ σ.c.length := by
    obtain ⟨mask, hm⟩ := h.accepting
    cases hc : σ.c with
    | nil =>
      rw [hc] at hm
      simp [circuitOutput, runCircuitAux] at hm
    | cons g rest => simp
  have hr : 2 ≤ reads145 σ := by
    apply Nat.le_of_not_gt
    exact fun hlt => Int.not_le_of_gt hq (reads_bound h (by omega))
  exact ⟨hg, hr, Nat.add_le_add hg hr⟩

#print axioms size_three

/-- A nonzero period forces criticality already at index two. -/
theorem critical_of_period {σ : State145} (h : Inst37 σ)
    (hk : σ.Re.length + 2 ≤ 2 * σ.Fp.length) {v : List Bool}
    (hv : v ∈ allMasks σ.Fp.length) (hne : v ≠ zerosM145 σ.Fp.length)
    (hp : IsPeriod37 σ.Fp.length (spec σ) v) : Critical σ.Fp.length (spec σ) := by
  have hi := inst11_of_inst37 h
  exact period_critical (full hi h.noAux) hv hp hne (by rw [nc_eq hi]; exact hk)

#print axioms critical_of_period

theorem read_span_of_noncritical {σ : State145} (h : Inst37 σ)
    (hk : σ.Re.length + 2 ≤ 2 * σ.Fp.length)
    (hnc : ¬ Critical σ.Fp.length (spec σ)) : ReadSpan σ := by
  intro v hv hor
  apply Classical.byContradiction
  exact fun hne => hnc (critical_of_period h hk hv hne (unread_period h hv hor))

#print axioms read_span_of_noncritical

theorem read_span_of_three {σ : State145} (h : Inst37 σ)
    (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length) : ReadSpan σ := by
  have hq : 4 < phi11 σ := by
    unfold phi11
    rw [h.noAux]
    omega
  have hr := (size_three h hq).2.1
  exact rank_of_three h hk (by omega)

#print axioms read_span_of_three

end KnuthChart
