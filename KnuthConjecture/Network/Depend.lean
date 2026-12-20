import KnuthConjecture.Network.Fit
import KnuthConjecture.Network.Rechart

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

theorem unary_same {D : Domain} {s t : Sig} (hn : ¬Fixed D s)
    (he : ∀ x, D x → ∀ y, D y → t x = t y → s x = s y) : Same D s t := by
  apply Same.of_diff
  intro x hx y hy
  by_cases h : t x = t y
  · rw [he x hx y hy h, h, Bool.xor_self, Bool.xor_self]
  have ne : s x ≠ s y := by
    intro eq
    apply hn
    refine ⟨s y, fun z hz => ?_⟩
    by_cases hzy : t z = t y
    · exact he z hz y hy hzy
    exact (he z hz x hx ((Bool.eq_not_of_ne hzy).trans (Bool.eq_not_of_ne h).symm)).trans eq
  exact (bne_iff_ne.mpr ne).trans (bne_iff_ne.mpr h).symm

#print axioms unary_same

theorem Fit.two_inputs {σ : State145} {n : Net} (h : Fit σ n) (hi : Inst37 σ)
    (hp : 4 < phi11 σ) : 2 ≤ n.X.length := by
  have hn := nonconstant hi (by omega)
  cases he : n.X with
  | nil =>
    exfalso
    apply hn
    apply Fixed.of_eq
    exact fun _ hx _ hy => h.run.agree hx hy (by simp [he])
  | cons i l =>
    cases l with
    | cons j l => simp
    | nil =>
      have hs : Same σ.Dom (target σ) (wire n.v i) := by
        apply unary_same hn
        intro x hx y hy heq
        apply h.run.agree hx hy
        intro j hj
        rw [List.mem_singleton.mp (he ▸ hj : j ∈ [i])]
        exact heq
      rcases atom_iff.mp (h.atoms i (by simp [he])) with hf | ⟨j, hj, hj'⟩
      · exact (hn (hs.fixed hf)).elim
      obtain ⟨b, hb⟩ := ((output h.inst).symm.trans (hs.trans hj')).phase
      exact (Int.not_le_of_gt hp (KnuthChart.literal_bound_chart hi
        (KnuthChart.real_of_mem hi hj) b (fun x hx =>
          (hb x hx).trans (Bool.xor_comm _ _)))).elim

#print axioms Fit.two_inputs

end KnuthNet

namespace KnuthNet

open KnuthChart KnuthSpectrum

/-- A direction of the chart has a mask acting by translation on all points. -/
theorem chart_shift {σ : State145} {z : Nat → Bool}
    (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z) :
    ∃ v ∈ allMasks σ.Fp.length, (∀ j, dotB (form σ j) v = z j) ∧
      ∀ y ∈ allMasks σ.Fp.length, σ.point (xorM145 y v) = xorDir (σ.point y) z := by
  obtain ⟨mask, he⟩ := hz
  obtain ⟨v, hl, hv⟩ := exists_len_mask37 (chartDirs σ.Fp σ.dir) mask
  have hvlen : v.length = σ.Fp.length := by simpa [chartDirs] using hl
  have hd (j) : dotB (form σ j) v = z j := by
    rw [← spanShift_chart37, hv, he]
    exact (Bool.false_xor _).symm
  refine ⟨v, mem_allMasks_iff145.mpr hvlen, hd, ?_⟩
  intro y hy
  have hyl := mem_allMasks_iff145.mp hy
  funext j
  simp only [State145.point, xorDir, spanShift_chart37]
  rw [dotB_xorM_right145 _ y v (hyl.trans hvlen.symm)
    ((length_form37 _ _ _).trans hyl.symm), hd, Bool.xor_assoc]

#print axioms chart_shift

/-- Adding a direction to a chart point stays on the chart. -/
theorem dom_translate {σ : State145} {x z : Nat → Bool} (hx : σ.Dom x)
    (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z) :
    σ.Dom (xorDir x z) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hz
  obtain ⟨w, hw⟩ := spanShift_xor (chartDirs σ.Fp σ.dir) u v
  refine ⟨w, ?_⟩
  funext j
  simp only [hw, xorDir, Bool.false_xor, Bool.xor_assoc]

#print axioms dom_translate

/-- Flipping one free real coordinate changes the answer at some point,
    even when the chart also contains zero groups. -/
theorem free_sensitive_of_accept_or_large {σ : State145} (h : Inst11 σ) (hp : σ.Accepting ∨ 4 < phi11 σ) {i : Nat}
    (hi : i ∈ σ.Re) {z : Nat → Bool} (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z)
    (hu : z i = true) (hr : ∀ j ∈ σ.Re, j ≠ i → z j = false) :
    ∃ x, σ.Dom x ∧ σ.Dom (xorDir x z) ∧ target σ x ≠ target σ (xorDir x z) := by
  obtain ⟨v, hv, hd, he⟩ := chart_shift (σ := σ) hz
  apply Classical.byContradiction
  intro hn
  have per : IsPeriod37 σ.Fp.length (spec σ) v := by
    intro y hy
    rw [← point_spec, ← point_spec, he y hy]
    have eq : target σ (σ.point y) = target σ (xorDir (σ.point y) z) :=
      Classical.byContradiction fun hne => hn ⟨_, ⟨y, rfl⟩, ⟨_, (he y hy).symm⟩, hne⟩
    rw [eq]
  have hm (j) (hj : j ∈ σ.Re) :=
    (mem_freqs37 _ _ _).mp ((mem_freq h (form σ j)).mpr (List.mem_map.mpr ⟨j, hj, rfl⟩))
  have hs := split_single37 _ _ _ hv per (form σ i) (mem_allMasks_iff145.mpr (hm i hi).1)
    ((hd i).trans hu) (hm i hi).2.2 (by
      intro w hw hflip hc
      have hw0 : w ≠ zerosM145 σ.Fp.length := by
        intro e
        rw [e, dotB_zerosM145] at hflip
        contradiction
      have hfreq := (mem_freqs37 _ _ _).mpr ⟨mem_allMasks_iff145.mp hw, hw0, hc⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ((mem_freq h _).mp hfreq)
      by_cases hji : j = i
      · rw [hji]
      rw [hd j, hr j hj hji] at hflip
      contradiction)
  have hsub : ∀ j ∈ σ.Re, j ∈ [i] := by
    intro j hj
    apply List.mem_singleton.mpr
    apply Classical.byContradiction
    intro hji
    exact (hm j hj).2.2 (hs.1 _ (mem_allMasks_iff145.mpr (hm j hj).1)
      ((hd j).trans (hr j hj hji)))
  have hl := nodup_length_le145 _ _ h.pre.Renodup hsub
  rcases hp with ha | hp
  · have eq : σ.Re = [i] := by
      have := List.length_pos_of_mem hi
      simp only [List.length_singleton] at hl
      obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp (show σ.Re.length = 1 by omega)
      simpa [List.mem_singleton.mp (hj ▸ hi : i ∈ [j])] using hj
    obtain ⟨x, hx, ht⟩ := (accepts_point h).mp ha
    have e : target σ x = target σ (xorDir x z) :=
      Classical.byContradiction fun he => hn ⟨_, hx, dom_translate hx hz, he⟩
    have ht' := e.symm.trans ht
    simp [target, GMOD3, eq, wsumOver, wcontrib, xorDir, hu] at ht ht'
    cases h1 : σ.sign i <;> cases h2 : x i <;> simp [h1, h2] at ht ht' <;> omega
  have hf := nodup_length_le145 _ _ h.pre.chart.nodup h.pre.pivotsSub
  simp only [List.length_cons, List.length_nil] at hl
  unfold phi11 aux145 at hp
  omega

theorem free_sensitive {σ : State145} (h : Inst11 σ) (hp : 4 < phi11 σ) {i : Nat}
    (hi : i ∈ σ.Re) {z : Nat → Bool} (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z)
    (hu : z i = true) (hr : ∀ j ∈ σ.Re, j ≠ i → z j = false) :
    ∃ x, σ.Dom x ∧ σ.Dom (xorDir x z) ∧ target σ x ≠ target σ (xorDir x z) :=
  free_sensitive_of_accept_or_large h (.inr hp) hi hz hu hr

#print axioms free_sensitive

end KnuthNet
