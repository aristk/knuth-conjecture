import KnuthConjecture.Charts.V3n7Period
import KnuthConjecture.Charts.V3n7Range

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

theorem greedy_single37 (n : Nat) (q : List Bool) (hq : q ≠ zerosM145 n) :
    greedy145 n [] [q] = [q] := by
  have h : ¬ inSpan145 n [] q = true := by
    rw [inSpan_iff145]
    rintro ⟨x, hx, hxe⟩
    have hx0 : x = [] := List.eq_nil_of_length_eq_zero (mem_allMasks_iff145.mp hx)
    subst hx0
    exact hq hxe.symm
  rw [greedy_cons_neg145 n [] q [] h]
  rfl

theorem basis_head37 (n : Nat) (q : List Bool) (hq : q.length = n) (hq0 : q ≠ zerosM145 n) :
    ∃ C : List (List Bool), (∀ b ∈ q :: C, b.length = n) ∧ (q :: C).length = n ∧
      Indep145 n (q :: C) ∧ Ann0_145 n (q :: C) := by
  have hV : ∀ v ∈ [q], v.length = n := by
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact hq
  obtain ⟨C, hrows, hlen, hI, hA, -, -, -⟩ := exists_basis145 n [q] hV
  rw [greedy_single37 n q hq0] at hrows hlen hI hA
  have hC : ∀ b ∈ C, b.length = n := fun b hb => hrows b (List.mem_append_left _ hb)
  have hI' : Indep145 n ([q] ++ C) :=
    indep_swap37 n C [q] hC (fun b hb => by rw [List.mem_singleton.mp hb]; exact hq) hI
  refine ⟨C, ?_, ?_, hI', ?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with h | h
    · rw [h]
      exact hq
    · exact hC b h
  · simpa using hlen
  · intro y hy hdot
    refine hA y hy (fun b hb => hdot b ?_)
    rcases List.mem_append.mp hb with h | h
    · exact List.mem_cons_of_mem _ h
    · rw [List.mem_singleton.mp h]
      exact List.mem_cons_self

theorem aff_core37 (k : Nat) (c : List Bool → Int) (β : Bool)
    (hz : ∀ z ∈ allMasks k, spec145 (k + 1) c (β :: z) % 3 = 0)
    (hn : ∀ z ∈ allMasks k, spec145 (k + 1) c ((!β) :: z) % 3 ≠ 0)
    (hF : Full145 (k + 1) c) :
    3 * (k + 1) ≤ nc145 (k + 1) c + 4 := by
  obtain ⟨e, he⟩ : ∃ e : List Bool → Int,
      e = fun w' => c (false :: w') + signZ (!β) * c (true :: w') := ⟨_, rfl⟩
  have h0 : ∀ w' ∈ allMasks k, (c (false :: w') + signZ β * c (true :: w')) % 3 = 0 := by
    refine spec_zero145 k (fun w' => c (false :: w') + signZ β * c (true :: w')) ?_
    intro z hz'
    rw [← spec_split145 k c β z]
    exact hz z hz'
  have hNe : Never3_145 k e := by
    intro z hz'
    rw [he, ← spec_split145 k c (!β) z]
    exact hn z hz'
  have rel : ∀ w' ∈ allMasks k, (e w' % 3 ≠ 0 ↔ c (false :: w') % 3 ≠ 0) ∧
      (e w' % 3 ≠ 0 ↔ c (true :: w') % 3 ≠ 0) := by
    intro w' hw'
    have h := h0 w' hw'
    rw [he]
    cases β <;> simp [signZ] at h ⊢ <;> omega
  have hFe : Full145 k e := by
    intro z hz hort
    have hzl : z.length = k := mem_allMasks_iff145.mp hz
    have hy : (false :: z) ∈ allMasks (k + 1) := mem_allMasks_iff145.mpr (by simp [hzl])
    have horth : ∀ w ∈ allMasks (k + 1), c w % 3 ≠ 0 → dotB w (false :: z) = false := by
      intro w hw hcw
      cases w with
      | nil => simp [mem_allMasks_iff145] at hw
      | cons x0 w' =>
        have hw'l : w'.length = k := by simpa [mem_allMasks_iff145] using hw
        have hw' : w' ∈ allMasks k := mem_allMasks_iff145.mpr hw'l
        have hee : e w' % 3 ≠ 0 := by
          cases x0
          · exact (rel w' hw').1.mpr hcw
          · exact (rel w' hw').2.mpr hcw
        have := hort w' hw' hee
        simpa [dotB] using this
    have h := hF (false :: z) hy horth
    rw [zerosM_succ145] at h
    exact (List.cons.inj h).2
  have hAnn : Ann0_145 k (freqs37 k e) := by
    intro y hy hdot
    refine hFe y hy (fun w hw hcw => ?_)
    by_cases hw0 : w = zerosM145 k
    · rw [hw0]
      exact dotB_zerosM145 k y
    · exact hdot w ((mem_freqs37 k e w).mpr ⟨mem_allMasks_iff145.mp hw, hw0, hcw⟩)
  obtain ⟨B, hBV, hBlen, hBind, hBn⟩ := basis_of_ann0_37 k (freqs37 k e)
    (fun v hv => ((mem_freqs37 k e v).mp hv).1) hAnn
  have hBnz : ∀ b ∈ B, e b % 3 ≠ 0 := fun b hb => ((mem_freqs37 k e b).mp (hBV b hb)).2.2
  have hTG := tg145 k e B hNe hBlen hBind hBnz
  have hle := length_le_nc37 k e B hBlen hBind hBnz
  have hcount : 2 * nc145 k e ≤ nc145 (k + 1) c := by
    have e1 : nc145 (k + 1) c =
        (allMasks k).countP (fun w' => decide
          ((false :: w') ≠ zerosM145 (k + 1) ∧ c (false :: w') % 3 ≠ 0)) +
        (allMasks k).countP (fun w' => decide
          ((true :: w') ≠ zerosM145 (k + 1) ∧ c (true :: w') % 3 ≠ 0)) := by
      unfold nc145
      simp only [allMasks, List.countP_append, List.countP_map]
      rfl
    have h1 : nc145 k e ≤ (allMasks k).countP (fun w' => decide
        ((false :: w') ≠ zerosM145 (k + 1) ∧ c (false :: w') % 3 ≠ 0)) := by
      unfold nc145
      apply List.countP_mono_left
      intro w' hw' hp
      simp only [decide_eq_true_eq] at hp ⊢
      refine ⟨?_, (rel w' hw').1.mp hp.2⟩
      intro h
      apply hp.1
      rw [zerosM_succ145] at h
      exact (List.cons.inj h).2
    have h2 : nc145 k e ≤ (allMasks k).countP (fun w' => decide
        ((true :: w') ≠ zerosM145 (k + 1) ∧ c (true :: w') % 3 ≠ 0)) := by
      unfold nc145
      apply List.countP_mono_left
      intro w' hw' hp
      simp only [decide_eq_true_eq] at hp ⊢
      refine ⟨?_, (rel w' hw').2.mp hp.2⟩
      intro h
      rw [zerosM_succ145] at h
      exact Bool.noConfusion (List.cons.inj h).1
    omega
  rcases Nat.lt_or_ge k 3 with hk | hk
  · have hk2 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk2 with rfl | rfl | rfl
    · omega
    · omega
    · have hp3 : 3 ≤ nc145 2 e := by
        by_cases h3 : 3 ≤ nc145 2 e
        · exact h3
        · exfalso
          have hnc : nc145 2 e = 2 := by omega
          match B, hBn, hBlen, hBind, hBnz with
          | [w1, w2], _, hBlen', hBind', hBnz' =>
            have h1 := hBnz' w1 (by simp)
            have h2 := hBnz' w2 (by simp)
            obtain ⟨y, hy, hy0⟩ := range_a37 2 e w1 w2 hBlen' hBind' h1 h2 hnc 0
            exact hNe y hy (by simpa using hy0)
      omega
  · omega

/-- Lemma q12, affine half, spectral form: if `H` vanishes exactly on the hyperplane
    `<q, y> = β` and its support spans, then `3 n <= m + 4`, that is `Q(H) <= 8`. -/
theorem aff_half37 (n : Nat) (hn : 1 ≤ n) (c : List Bool → Int) (q : List Bool)
    (hq : q.length = n) (hq0 : q ≠ zerosM145 n) (β : Bool) (hF : Full145 n c)
    (hacc : ∀ y ∈ allMasks n, spec145 n c y % 3 = 0 ↔ dotB q y = β) :
    3 * n ≤ nc145 n c + 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨C, hrows, hlen, hI, hA⟩ := basis_head37 (k + 1) q hq hq0
  have hF' := full_reduce145 (k + 1) (q :: C) hrows hI hA hlen c hF
  have hnc := nc_reduce145 (k + 1) (q :: C) hrows hI hlen c
  rw [← hnc]
  have hphi : ∀ (x : Bool) (z : List Bool), z ∈ allMasks k →
      ∃ y ∈ allMasks (k + 1), dotB q y = x ∧
        spec145 (k + 1) c y =
          spec145 (k + 1) (fun x' => c (comb145 (k + 1) (q :: C) x')) (x :: z) := by
    intro x z hz
    have hzl : z.length = k := mem_allMasks_iff145.mp hz
    obtain ⟨y, hy, hphi⟩ := phi_surj145 (k + 1) (q :: C) hrows hA hlen (y' := x :: z)
      (mem_allMasks_iff145.mpr (by simp [hzl]))
    refine ⟨y, hy, ?_, ?_⟩
    · have h1 : (q :: C).map (fun b => dotB b y) = x :: z := hphi
      rw [List.map_cons] at h1
      exact (List.cons.inj h1).1
    · have h := spec_reduce145 (k + 1) (q :: C) hrows hI hlen c y (mem_allMasks_iff145.mp hy)
      rw [h]
      rw [show phi145 (q :: C) y = x :: z from hphi]
  refine aff_core37 k (fun x' => c (comb145 (k + 1) (q :: C) x')) β ?_ ?_ hF'
  · intro z hz
    obtain ⟨y, hy, hdot, hspec⟩ := hphi β z hz
    rw [← hspec]
    exact (hacc y hy).mpr hdot
  · intro z hz
    obtain ⟨y, hy, hdot, hspec⟩ := hphi (!β) z hz
    rw [← hspec]
    intro h0
    have h1 := (hacc y hy).mp h0
    rw [hdot] at h1
    cases β <;> simp at h1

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
  by_cases ha0 : a = zerosM145 σ.Fp.length
  · -- constant output: it accepts, so `H` vanishes everywhere
    have hb : b = true := by
      have h1 := (hspec y0 hy0).mp hacc0
      rw [ha0, dotB_zerosM145] at h1
      simpa using h1
    have hall : ∀ w ∈ allMasks σ.Fp.length,
        coef37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir w % 3 = 0 := by
      refine spec_zero145 _ _ (fun y hy => (hspec y hy).mpr ?_)
      rw [ha0, dotB_zerosM145, hb]
      rfl
    cases hf : σ.Fp.length with
    | zero => omega
    | succ k =>
      exfalso
      have hu : unitM145 (k + 1) 0 ∈ allMasks σ.Fp.length := by
        rw [hf]
        exact mem_allMasks_iff145.mpr (length_unitM145 (k + 1) 0)
      have h1 := hF _ hu (fun w hw hcw => absurd (hall w hw) hcw)
      rw [hf] at h1
      simp [unitM145, zerosM_succ145] at h1
  · have hpos : 1 ≤ σ.Fp.length := by
      cases hf : σ.Fp.length with
      | zero =>
        exfalso
        apply ha0
        have : a = [] := List.eq_nil_of_length_eq_zero (by rw [hal, hf])
        rw [this, hf]
        rfl
      | succ k => omega
    have h := aff_half37 σ.Fp.length hpos _ a hal ha0 (!b) hF (fun y hy => by
      rw [hspec y hy]
      cases b <;> cases hd : dotB a y <;> simp)
    omega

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
