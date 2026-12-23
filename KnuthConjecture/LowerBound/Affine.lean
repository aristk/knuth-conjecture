import KnuthConjecture.Charts.V3n7Q12
import KnuthConjecture.LowerBound.Skeleton

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

/-- If `[H ≡ 0 (mod 3)]` is an affine function of `y`, then every independent family `G` of
    frequencies of `H` has `3 |G| ≤ nc + 5`. This improves to `nc + 4` if the target accepts. -/
theorem affine_spec_bound11 (n : Nat) (c : List Bool → Int) (G : List (List Bool))
    (hG : ∀ g ∈ G, g.length = n) (hI : Indep145 n G) (hGs : ∀ g ∈ G, c g % 3 ≠ 0)
    (a : List Bool) (ha : a.length = n) (b : Bool)
    (hT : ∀ y ∈ allMasks n, (spec145 n c y % 3 = 0 ↔ xor b (dotB a y) = true)) :
    3 * G.length ≤ nc145 n c + (if a = zerosM145 n ∧ b = false then 5 else 4) := by
  by_cases hA : a = zerosM145 n ∧ b = false
  · rw [ite_eq_left hA]
    refine tg145 n c G ?_ hG hI hGs
    intro y hy h0
    have h1 := (hT y hy).mp h0
    rw [hA.1, hA.2, dotB_zerosM145] at h1
    exact Bool.noConfusion h1
  · rw [ite_eq_right hA]
    have h := affine_ext_bound n c G hG hI hGs a ha b hA hT
    split at h <;> omega

theorem affine_spec11 (n : Nat) (c : List Bool → Int) (G : List (List Bool))
    (hG : ∀ g ∈ G, g.length = n) (hI : Indep145 n G) (hGs : ∀ g ∈ G, c g % 3 ≠ 0)
    (a : List Bool) (ha : a.length = n) (b : Bool)
    (hT : ∀ y ∈ allMasks n, (spec145 n c y % 3 = 0 ↔ xor b (dotB a y) = true)) :
    3 * G.length ≤ nc145 n c + 5 := by
  have h := affine_spec_bound11 n c G hG hI hGs a ha b hT
  split at h <;> omega

theorem indep_filter11 (n : Nat) (p : List Bool → Bool) :
    ∀ (B : List (List Bool)), (∀ b ∈ B, b.length = n) → Indep145 n B →
      Indep145 n (B.filter p) := by
  intro B
  induction B with
  | nil => intro _ _; exact indep_nil145 n
  | cons b bs ih =>
    intro hB hI
    have hb : b.length = n := hB b List.mem_cons_self
    have hbs : ∀ c ∈ bs, c.length = n := fun c hc => hB c (List.mem_cons_of_mem _ hc)
    have ih' := ih hbs (indep_tail37 n b bs hI)
    cases hp : p b with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp])]
      exact ih'
    | true =>
      rw [List.filter_cons_of_pos (by simp [hp])]
      refine indep_cons145 n (bs.filter p) b
        (fun c hc => hbs c (List.mem_filter.mp hc).1) hb ih' ?_
      rintro ⟨x, hx, hxe⟩
      have hnot := indep_head_not_span37 n b bs hb hI
      obtain ⟨e, he, hee⟩ := comb_span37 n bs hbs (bs.filter p)
        (fun g hg => mem_span37 n bs hbs g (List.mem_filter.mp hg).1) x hx
      exact hnot ⟨e, he, by rw [hee, hxe]⟩

theorem length_filter_split11 {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_pos (by simp [hp])]
      simp only [List.length_cons]
      omega
    | true =>
      rw [List.filter_cons_of_pos (by simp [hp]), List.filter_cons_of_neg (by simp [hp])]
      simp only [List.length_cons]
      omega

/-- The real forms of an instance contain `f - b` independent ones. -/
theorem real_indep11 (σ : State145) (hi : Inst11 σ) :
    ∃ G : List (List Bool), (∀ g ∈ G, g ∈ σ.Re.map (form37 σ.Fp σ.dir)) ∧
      (∀ g ∈ G, g.length = σ.Fp.length) ∧ Indep145 σ.Fp.length G ∧
      σ.Fp.length ≤ G.length + aux145 σ := by
  have hpre := hi.pre
  obtain ⟨B, hBV, hBlen, hBind, hBn⟩ := basis_of_ann0_37 σ.Fp.length
    (σ.S.map (form37 σ.Fp σ.dir))
    (fun v hv => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      exact length_form37 _ _ i)
    (ann0_forms37 σ.Fp σ.S σ.dir hpre.chart
      (fun mask hall p hp => hall p (hpre.pivotsSub p hp)))
  refine ⟨B.filter (fun v => decide (v ∈ σ.Re.map (form37 σ.Fp σ.dir))), ?_, ?_, ?_, ?_⟩
  · intro g hg
    exact of_decide_eq_true (List.mem_filter.mp hg).2
  · intro g hg
    exact hBlen g (List.mem_filter.mp hg).1
  · exact indep_filter11 _ _ B hBlen hBind
  · have hnd : B.Nodup := indep_nodup37 _ B hBlen hBind
    have hsplit := length_filter_split11
      (fun v => decide (v ∈ σ.Re.map (form37 σ.Fp σ.dir))) B
    have hndc : (B.filter (fun v => !decide (v ∈ σ.Re.map (form37 σ.Fp σ.dir)))).Nodup :=
      hnd.filter _
    have hsub : ∀ v ∈ B.filter (fun v => !decide (v ∈ σ.Re.map (form37 σ.Fp σ.dir))),
        v ∈ (σ.S.filter (fun i => !decide (i ∈ σ.Re))).map (form37 σ.Fp σ.dir) := by
      intro v hv
      obtain ⟨hvB, hvp⟩ := List.mem_filter.mp hv
      obtain ⟨i, hiS, rfl⟩ := List.mem_map.mp (hBV v hvB)
      refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hiS, ?_⟩, rfl⟩
      have hni : i ∉ σ.Re := by
        intro hr
        have : form37 σ.Fp σ.dir i ∈ σ.Re.map (form37 σ.Fp σ.dir) :=
          List.mem_map.mpr ⟨i, hr, rfl⟩
        simp [this] at hvp
      simpa using hni
    have h1 := nodup_length_le_gen145 _ _ hndc hsub
    rw [List.length_map] at h1
    have hsplit2 := length_filter_split11 (fun i => decide (i ∈ σ.Re)) σ.S
    have h2 := nodup_length_le_gen145 σ.Re (σ.S.filter (fun i => decide (i ∈ σ.Re)))
      hpre.Renodup (fun x hx => List.mem_filter.mpr ⟨hpre.realSub x hx, by simpa using hx⟩)
    unfold aux145
    omega

/-- The target of a state is an affine function of the parameters `y ∈ F_2^f`: `MOD` is affine
    on the subspace. -/
def TargetAffine11 (σ : State145) : Prop :=
  ∃ (a : List Bool) (b : Bool), a.length = σ.Fp.length ∧
    ∀ y ∈ allMasks σ.Fp.length, GMOD3 σ.sign σ.r σ.Re (σ.point y) = xor b (dotB a y)

/-- **Lemma `affine`** (`lem:affine`): if `MOD` is affine on the subspace of an instance, then
    `Φ ≤ 10`, whatever the number of auxiliary coordinates. -/
theorem affine11 (σ : State145) (hi : Inst11 σ) (ha : TargetAffine11 σ) : phi11 σ ≤ 10 := by
  obtain ⟨a, b, hal, hA⟩ := ha
  obtain ⟨G, hGre, hGlen, hGind, hGcount⟩ := real_indep11 σ hi
  have hGs : ∀ g ∈ G, coef37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir g % 3 ≠ 0 := by
    intro g hg
    obtain ⟨i, hiR, rfl⟩ := List.mem_map.mp (hGre g hg)
    exact coef_form37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir hi.pre.Renodup i hiR
      (hi.nonzero i (hi.pre.realSub i hiR))
      (fun j hj hji => hi.distinct i (hi.pre.realSub i hiR) j (hi.pre.realSub j hj)
        (Ne.symm hji))
  have hT : ∀ y ∈ allMasks σ.Fp.length,
      (spec145 σ.Fp.length (coef37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir) y % 3 = 0 ↔
        xor b (dotB a y) = true) := by
    intro y hy
    rw [← gmod3_iff_spec37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir y]
    have e : GMOD3 σ.sign σ.r σ.Re
        (fun i => xor (σ.x0 i) (spanShift (chartDirs σ.Fp σ.dir) y i)) =
          xor b (dotB a y) := hA y hy
    rw [e]
  have h := affine_spec11 σ.Fp.length (coef37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir) G hGlen
    hGind hGs a hal b hT
  have hnc := nc_coef_le37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir
  unfold phi11
  omega

/-- On a state whose circuit computes the target, an affine output is an affine target. -/
theorem outAffine_iff_target11 {σ : State145} (hp : σ.Pre) :
    OutAffine37 σ ↔ TargetAffine11 σ := by
  have hc : ∀ y, circuitOutput σ.c (σ.point y) = GMOD3 σ.sign σ.r σ.Re (σ.point y) :=
    fun y => hp.correct y
  constructor
  · rintro ⟨a, b, hal, h⟩
    exact ⟨a, b, hal, fun y hy => by rw [← hc y]; exact h y hy⟩
  · rintro ⟨a, b, hal, h⟩
    exact ⟨a, b, hal, fun y hy => by rw [hc y]; exact h y hy⟩

/-- Lemma `affine` for the output of the circuit. -/
theorem affine11_out (σ : State145) (hi : Inst11 σ) (ha : OutAffine37 σ) : phi11 σ ≤ 10 :=
  affine11 σ hi ((outAffine_iff_target11 hi.pre).mp ha)

/-- Rule 2 of `sec:induction`: if `pot11 σ ≥ 12`, the output is nonaffine on every instance whose
    potential `Φ` is lower by at most `μ(σ) + 1`; in particular on `σ` itself. -/
theorem rule2_11 {σ τ : State145} (hp : 12 ≤ pot11 σ) (hτ : Inst11 τ)
    (hdrop : phi11 σ - phi11 τ ≤ (vWeight37 σ : Int) + 1) : ¬ OutAffine37 τ := by
  intro h
  have h1 := affine11_out τ hτ h
  unfold pot11 at hp
  omega

/-- In particular the output of a putative counterexample is nonaffine. -/
theorem nonaffine11 {σ : State145} (hi : Inst11 σ) (hp : 12 ≤ pot11 σ) :
    ¬ OutAffine37 σ :=
  rule2_11 hp hi (by omega)

/-- A counterexample accepts a point, including in the presence of auxiliary pivots. -/
theorem accepting11 {σ : State145} (hi : Inst11 σ) (hp : 12 ≤ pot11 σ) : σ.Accepting := by
  apply Classical.byContradiction
  intro hn
  apply nonaffine11 hi hp
  refine ⟨zerosM145 σ.Fp.length, false, length_zerosM145 _, fun y _ => ?_⟩
  rw [dotB_zerosM145, Bool.false_xor]
  exact Bool.eq_false_iff.mpr (fun h => hn ⟨y, h⟩)
