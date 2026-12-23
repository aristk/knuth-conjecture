import KnuthConjecture.Charts.AffineExtension

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

/-- The two bounds of Chapter 2, §3 for a spanning support. -/
theorem aff_half37 (n : Nat) (c : List Bool → Int) (hF : Full145 n c)
    (a : List Bool) (ha : a.length = n) (b : Bool) (hA : ¬ (a = zerosM145 n ∧ b = false))
    (hT : ∀ y ∈ allMasks n, spec145 n c y % 3 = 0 ↔ xor b (dotB a y) = true) :
    3 * n ≤ nc145 n c + (if c (zerosM145 n) % 3 ≠ 0 then 2 else 4) := by
  obtain ⟨B, hB, hI, hs, hl⟩ := SignPairs.support_basis hF
  have h := affine_ext_bound n c B hB hI hs a ha b hA hT
  rwa [hl] at h

/-- The output of the state is an affine function of the parameters `y ∈ F_2^f`. -/
def OutAffine37 (σ : State145) : Prop :=
  ∃ (a : List Bool) (b : Bool), a.length = σ.Fp.length ∧
    ∀ y ∈ allMasks σ.Fp.length, circuitOutput σ.c (σ.point y) = xor b (dotB a y)

/-- The support of the spectrum of a normal state spans. -/
theorem full_coef37 (σ : State145) (hN : σ.Normal) :
    Full145 σ.Fp.length (coef37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir) := by
  intro y hy hort
  refine ann0_forms37 σ.Fp σ.Re σ.dir hN.chart hN.realSpan y hy (fun v hv => ?_)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  refine hort _ (mem_allMasks_iff145.mpr (length_form37 σ.Fp σ.dir i)) ?_
  exact coef_form37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir hN.Renodup i hi
    (hN.nonzero i (hN.realSub i hi))
    (fun j hj hji => hN.distinct i (hN.realSub i hi) j (hN.realSub j hj) (Ne.symm hji))

/-- The circuit accepts at a chart point iff the spectrum vanishes mod `3` there. -/
theorem out_iff_spec37 (σ : State145) (hN : σ.Normal) (y : List Bool) :
    circuitOutput σ.c (σ.point y) = true ↔
      spec145 σ.Fp.length (coef37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir) y % 3 = 0 := by
  have h1 : circuitOutput σ.c (σ.point y) = GMOD3 σ.sign σ.r σ.Re
      (fun i => xor (σ.x0 i) (spanShift (chartDirs σ.Fp σ.dir) y i)) := hN.correct y
  rw [h1]
  exact gmod3_iff_spec37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir y

/-- An affine output forces `Q(H) <= 8`, i.e. `3 f <= m + 4`. -/
theorem affine_q37 (σ : State145) (hi : Inst37 σ) (haff : OutAffine37 σ) :
    3 * σ.Fp.length ≤ σ.Re.length + 4 := by
  obtain ⟨a, b, hal, hout⟩ := haff
  have hN := hi.normal
  have hF := full_coef37 σ hN
  have hnc := nc_coef_le37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir
  have hspec : ∀ y ∈ allMasks σ.Fp.length,
      (spec145 σ.Fp.length (coef37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir) y % 3 = 0 ↔
        xor b (dotB a y) = true) := by
    intro y hy
    rw [← out_iff_spec37 σ hN y, hout y hy]
  obtain ⟨y0, hy0, hacc0⟩ := (accepting_iff_spec37 σ hN.correct).mp hi.accepting
  have hA : ¬ (a = zerosM145 σ.Fp.length ∧ b = false) := by
    intro h
    have e := (hspec y0 hy0).mp hacc0
    rw [h.1, h.2, dotB_zerosM145] at e
    contradiction
  have h := aff_half37 _ _ hF a hal b hA hspec
  split at h <;> omega

theorem circuitOutput_congr37 (c : Circuit) (x y : Nat → Bool)
    (h : ∀ k, referencesInput c k = true → x k = y k) :
    circuitOutput c x = circuitOutput c y := by
  unfold circuitOutput
  rw [runCircuitAux_congr_of_refs x y c h []]

theorem affine_of_reads_covered37 (σ : State145)
    (hcov : ∀ i, referencesInput σ.c i = true → i ∈ σ.S) (h : reads145 σ ≤ 1) :
    OutAffine37 σ := by
  obtain ⟨k0, hk0⟩ : ∃ k0, ∀ k, referencesInput σ.c k = true → k = k0 := by
    unfold reads145 at h
    cases hf : σ.S.filter (referencesInput σ.c) with
    | nil =>
      refine ⟨0, fun k hk => ?_⟩
      exfalso
      have hmem : k ∈ σ.S.filter (referencesInput σ.c) :=
        List.mem_filter.mpr ⟨hcov k hk, hk⟩
      rw [hf] at hmem
      simp at hmem
    | cons a rest =>
      have hrest : rest = [] := by
        rw [hf, List.length_cons] at h
        exact List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨a, fun k hk => ?_⟩
      have hmem : k ∈ σ.S.filter (referencesInput σ.c) :=
        List.mem_filter.mpr ⟨hcov k hk, hk⟩
      rw [hf, hrest] at hmem
      simpa using hmem
  obtain ⟨g, hg⟩ : ∃ g : Bool → Bool,
      g = fun t => circuitOutput σ.c (fun i => if i = k0 then t else false) := ⟨_, rfl⟩
  have hout : ∀ x : Nat → Bool, circuitOutput σ.c x = g (x k0) := by
    intro x
    rw [hg]
    apply circuitOutput_congr37
    intro k hk
    rw [hk0 k hk]
    simp
  refine ⟨if xor (g false) (g true) then form37 σ.Fp σ.dir k0 else zerosM145 σ.Fp.length,
    xor (g false) (and (xor (g false) (g true)) (σ.x0 k0)), ?_, ?_⟩
  · split
    · exact length_form37 σ.Fp σ.dir k0
    · exact length_zerosM145 _
  · intro y _
    rw [hout (σ.point y)]
    have hpt : σ.point y k0 = xor (σ.x0 k0) (dotB (form37 σ.Fp σ.dir k0) y) := by
      show xor (σ.x0 k0) (spanShift (chartDirs σ.Fp σ.dir) y k0) = _
      rw [spanShift_chart37]
    rw [hpt]
    cases hg0 : g false <;> cases hg1 : g true <;> cases hx : σ.x0 k0 <;>
      cases hd : dotB (form37 σ.Fp σ.dir k0) y <;>
      simp [hg0, hg1, hd, dotB_zerosM145]

theorem affine_of_reads37 (σ : State145) (hN : σ.Normal) (h : reads145 σ ≤ 1) :
    OutAffine37 σ :=
  affine_of_reads_covered37 σ hN.covers h

/-- **Lemma q12** (832fdf59 text): an instance with `P >= 8` has an output that is not affine,
    `G >= 1`, `U >= 2`, `V >= 3` and `Q = 6 f - 2 m >= 12`. -/
theorem q12_37 (σ : State145) (hi : Inst37 σ) (hP : 8 ≤ pot37 σ) :
    ¬ OutAffine37 σ ∧ 1 ≤ σ.c.length ∧ 2 ≤ reads145 σ ∧ 3 ≤ vWeight37 σ ∧
      12 ≤ 6 * (σ.Fp.length : Int) - 2 * (σ.Re.length : Int) := by
  have hG : 1 ≤ σ.c.length := by
    obtain ⟨mask, hm⟩ := hi.accepting
    cases hc : σ.c with
    | nil =>
      rw [hc] at hm
      simp [circuitOutput, runCircuitAux] at hm
    | cons g rest => simp
  have hnaff : ¬ OutAffine37 σ := by
    intro haff
    have h := affine_q37 σ hi haff
    unfold pot37 vWeight37 at hP
    omega
  have hU : 2 ≤ reads145 σ := by
    by_cases h : 2 ≤ reads145 σ
    · exact h
    · exact absurd (affine_of_reads37 σ hi.normal (by omega)) hnaff
  refine ⟨hnaff, hG, hU, ?_, ?_⟩
  · unfold vWeight37
    omega
  · unfold pot37 vWeight37 at hP
    omega
