import KnuthConjecture.LowerBound.Cost
import KnuthConjecture.Network.Spectrum

set_option autoImplicit false

namespace KnuthChart

open KnuthSpectrum

abbrev spec (σ : State145) := coef37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir

abbrev form (σ : State145) := form37 σ.Fp σ.dir

theorem nonzero {σ : State145} (h : Inst11 σ) {i : Nat} (hi : i ∈ σ.S) :
    form σ i ≠ zerosM145 σ.Fp.length := by
  obtain ⟨p, hp, hd⟩ := h.nonzero i hi
  have hm : true ∈ form σ i := List.mem_map.mpr ⟨p, hp, hd⟩
  intro he
  rw [he] at hm
  simp [zerosM145] at hm

#print axioms nonzero

theorem injective {σ : State145} (h : Inst11 σ) {i j : Nat} (hi : i ∈ σ.S) (hj : j ∈ σ.S)
    (e : form σ i = form σ j) : i = j := by
  apply Classical.byContradiction
  intro hij
  obtain ⟨p, hp, hd⟩ := h.distinct i hi j hj hij
  exact hd (List.map_eq_map_iff.mp e p hp)

#print axioms injective

private theorem off_forms (σ : State145) (w : List Bool) (hw : w ∉ σ.Re.map (form σ)) :
    spec σ w =
      if w = zerosM145 σ.Fp.length then -((σ.Re.map (wt37 σ.sign)).sum + (σ.r : Int)) else 0 := by
  have hempty : σ.Re.filter (fun i => form σ i == w) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    have hne : form σ i ≠ w := fun he => hw (List.mem_map.mpr ⟨i, hi, he⟩)
    simpa using hne
  unfold spec coef37
  rw [hempty]
  simp

#print axioms off_forms

theorem mem_freq {σ : State145} (h : Inst11 σ) (w : List Bool) :
    w ∈ freqs37 σ.Fp.length (spec σ) ↔ w ∈ σ.Re.map (form σ) := by
  rw [mem_freqs37]
  constructor
  · rintro ⟨_, hn, hc⟩
    apply Classical.byContradiction
    intro hm
    rw [off_forms σ w hm, ite_eq_right hn] at hc
    exact hc rfl
  · intro hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    have hiS := h.pre.realSub i hi
    refine ⟨length_form37 _ _ _, nonzero h hiS, ?_⟩
    exact coef_form37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir h.pre.Renodup i hi
      (h.nonzero i hiS) (fun j hj hji => h.distinct i hiS j (h.pre.realSub j hj) (Ne.symm hji))

#print axioms mem_freq

theorem nc_eq {σ : State145} (h : Inst11 σ) :
    nc145 σ.Fp.length (spec σ) = σ.Re.length := by
  refine Nat.le_antisymm (nc_coef_le37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir) ?_
  have hnd := nodup_map_on_gen145 (form σ) σ.Re h.pre.Renodup
    (fun i hi j hj => injective h (h.pre.realSub i hi) (h.pre.realSub j hj))
  rw [nc_eq_length_freqs37]
  have hle := nodup_length_le_gen145 _ _ hnd (fun w => (mem_freq h w).mpr)
  simpa only [List.length_map] using hle

#print axioms nc_eq

theorem c0 {σ : State145} (h : Inst11 σ) :
    spec σ (zerosM145 σ.Fp.length) = -((σ.Re.map (wt37 σ.sign)).sum + (σ.r : Int)) := by
  have hz : zerosM145 σ.Fp.length ∉ σ.Re.map (form σ) := by
    intro hm
    obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
    exact nonzero h (h.pre.realSub i hi) he
  rw [off_forms σ _ hz, ite_eq_left rfl]

#print axioms c0

theorem full {σ : State145} (h : Inst11 σ) (hz : aux145 σ = 0) :
    Full σ.Fp.length (spec σ) := by
  intro v hv hort
  have hn := normal_of_inst11 h hz
  exact ann0_forms37 σ.Fp σ.Re σ.dir hn.chart hn.realSpan v hv
    (fun w hw => hort w ((mem_freq h w).mpr hw))

#print axioms full

theorem Q_eq {σ : State145} (h : Inst11 σ) (hz : aux145 σ = 0) :
    Q37 σ.Fp.length (spec σ) = phi11 σ := by
  rw [Q37, full_rank (full h hz), nc_eq h, phi11, hz]
  simp

#print axioms Q_eq

end KnuthChart
