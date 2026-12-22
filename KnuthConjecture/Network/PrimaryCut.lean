import KnuthConjecture.Network.CleanSpec
import KnuthConjecture.Network.Descent

set_option autoImplicit false

/-! # Parallel restrictions at a primary coordinate (Chapter 6, §4) -/

namespace KnuthChart

open KnuthEquality

variable {σ : State145} {i j k p : Nat}

/-- The kernel of restriction to a primary hyperplane consists of zero and
    the direction of the primary. -/
theorem lift_vanishing (ho : σ.dir p i = true)
    {l : Signal11} (hl : BoolLinearForm l)
    (hz : ∀ q ∈ σ.Fp.erase p, l (pivotDirection (input11 i) σ.dir p q) = false)
    (q : Nat) (hq : q ∈ σ.Fp) :
    l (σ.dir q) = (σ.dir q i && l (σ.dir p)) := by
  by_cases e : q = p
  · simp [e, ho]
  have h := hz q ((List.mem_erase_of_ne e).mpr hq)
  unfold pivotDirection input11 at h
  cases hq' : σ.dir q i
  · simpa [hq'] using h
  · simp only [hq', ite_true, hl.map_xor] at h
    simpa using bxor_false145 h

theorem primary_zero (h : Inst11 σ) (hi : i ∈ σ.S)
    (ho : σ.dir p i = true) (hj : j ∈ σ.S) :
    zeroCol145 (σ.Fp.erase p) (pivotDirection (input11 i) σ.dir p) j = true ↔ j = i := by
  refine ⟨fun hz => ?_, fun e => e.symm ▸ cut_zero11 ho⟩
  have he := lift_vanishing ho (coordinateEvaluation_boolLinear j)
    ((zeroCol_true145 _ _ _).mp hz)
  change ∀ q ∈ σ.Fp, σ.dir q j = (σ.dir q i && σ.dir p j) at he
  cases e : σ.dir p j with
  | false =>
    obtain ⟨q, hq, ht⟩ := h.nonzero j hj
    have := he q hq
    simp [e, ht] at this
  | true =>
    apply KnuthChart.injective h hj hi
    exact List.map_eq_map_iff.mpr (fun q hq => by simpa [e] using he q hq)

theorem primary_coefficient (h : Inst11 σ) (hi : i ∈ σ.Re) (hp : p ∈ σ.Fp)
    (ho : σ.dir p i = true) (b : Bool) :
    let τ := cut11 σ (input11 i) p b
    spec τ (zerosM145 τ.Fp.length) % 3 =
      (spec σ (zerosM145 σ.Fp.length) + wt37 σ.sign i * signZ b) % 3 := by
  let P := sect145 σ (input11 i) p b
  have hs := sect145_pre h.pre (input11 i) hp b
  have hf : P.Re.filter (fun j => form P j == zerosM145 P.Fp.length) = [i] := by
    apply filter_single37 _ _ i hs.Renodup hi
    · have hzero : ∀ q ∈ P.Fp, P.dir q i = false :=
        (zeroCol_true145 _ _ _).mp (cut_zero11 ho)
      rw [beq_iff_eq]
      unfold form form37
      exact List.map_eq_replicate_iff.mpr hzero
    · intro j hj hji
      apply Bool.eq_false_iff.mpr
      intro he
      apply hji
      apply (primary_zero h (h.pre.realSub i hi) ho (h.pre.realSub j hj)).mp
      exact (zeroCol_true145 _ _ _).mpr
        (map_eq_zeros145 (fun q => P.dir q j) P.Fp (beq_iff_eq.mp he))
  have hx : (sect145 σ (input11 i) p b).x0 i = b :=
    pivotBase_on_hyperplane (coordinateEvaluation_boolLinear i) σ.dir p ho b σ.x0
  change spec (clean145 P) (zerosM145 P.Fp.length) % 3 = _
  rw [clean_coef hs (mem_allMasks_iff145.mpr (length_zerosM145 _)), c0 h]
  unfold spec coef37
  rw [hf]
  simp only [ite_true, List.map_singleton, List.sum_singleton, hx]
  rfl

/-- At least one of the two sections is noncritical, even when other
    coordinates merge on the sections. -/
theorem primary_unbalanced (h : Inst11 σ) (hi : i ∈ σ.Re) (hp : p ∈ σ.Fp)
    (ho : σ.dir p i = true) :
    ∃ b, ¬Balanced (cut11 σ (input11 i) p b) := by
  by_cases h0 : Balanced (cut11 σ (input11 i) p false)
  · refine ⟨true, fun h1 => ?_⟩
    have e0 := h0.1
    have e1 := h1.1
    rw [primary_coefficient h hi hp ho false] at e0
    rw [primary_coefficient h hi hp ho true] at e1
    cases e : σ.sign i <;> simp [wt37, signZ, e] at e0 e1 <;> omega
  exact ⟨false, h0⟩

/-- The selected coordinate lies in no triangle. -/
def Isolated (σ : State145) (i : Nat) : Prop :=
  ∀ j ∈ σ.Re, ∀ k ∈ σ.Re, ∃ t ∈ σ.Fp, xor (σ.dir t j) (σ.dir t k) ≠ σ.dir t i

theorem isolated_of_free (ht : TriangleFree σ) (hi : i ∈ σ.Re) : Isolated σ i :=
  fun j hj k hk => ht j hj k hk i hi

theorem primary_injective_at (h : Inst37 σ) (ht : Isolated σ i)
    (ho : σ.dir p i = true) (hj : j ∈ σ.S) (hk : k ∈ σ.S)
    (he : colEq145 (σ.Fp.erase p) (pivotDirection (input11 i) σ.dir p) j k = true) :
    j = k := by
  apply Classical.byContradiction
  intro hne
  have hd := section_pair_distinct145 (inst11_of_inst37 h).distinct hj hk hne he
  have hx : BoolLinearForm (fun x => xor (x j) (x k)) :=
    boolLinear_pair114 j k
  obtain ⟨q, hq, hu⟩ := ht j (real_of_mem h hj) k (real_of_mem h hk)
  have hv := lift_vanishing ho hx (fun u hu => by
    rw [(colEq_true145 _ _ _ _).mp he u hu, Bool.xor_self]) q hq
  exact hu (by simpa [show xor (σ.dir p j) (σ.dir p k) = true from bne_iff_ne.mpr hd] using hv)

/-- With no triangle through i, fixing i simply deletes i. Both phases have the
    same remaining forms, with no auxiliary groups. -/
theorem primary_forms_at (h : Inst37 σ) (ht : Isolated σ i) (hi : i ∈ σ.Re)
    (hp : p ∈ σ.Fp) (ho : σ.dir p i = true) (b : Bool) :
    let τ := cut11 σ (input11 i) p b
    (∀ j, j ∈ τ.Re ↔ j ∈ σ.S.erase i) ∧ aux145 τ = 0 ∧ phi11 τ = phi11 σ - 4 := by
  intro τ
  let P := sect145 σ (input11 i) p b
  have hs := sect145_pre h.normal.pre (input11 i) hp b
  have hiS := h.normal.realSub i hi
  have rep (j) (hj : j ∈ P.S) : rep145 P j = j := by
    obtain ⟨hr, he⟩ := rep_colEq145 P hj
    exact (primary_injective_at h ht ho hj hr he).symm
  have mem (j) : j ∈ τ.S ↔ j ∈ σ.S.erase i := by
    change j ∈ reps145 P ↔ _
    rw [mem_reps145, mem_nz145, List.Nodup.mem_erase_iff h.normal.Snodup]
    have hz (hj : j ∈ P.S) : zeroCol145 P.Fp P.dir j = true ↔ j = i :=
      primary_zero (inst11_of_inst37 h) hiS ho hj
    constructor
    · rintro ⟨⟨hj, he⟩, _⟩
      exact ⟨fun e => Bool.false_ne_true (he.symm.trans ((hz hj).mpr e)), hj⟩
    · rintro ⟨hne, hj⟩
      exact ⟨⟨hj, Bool.eq_false_iff.mpr (fun he => hne ((hz hj).mp he))⟩, rep _ hj⟩
  have real (j) (hj : j ∈ τ.S) : j ∈ τ.Re := by
    obtain ⟨hnz, hr⟩ := (mem_reps145 P j).mp hj
    obtain ⟨hjS, hz⟩ := (mem_nz145 P j).mp hnz
    have hm : mem145 P j = [j] := by
      apply filter_single37 _ _ j hs.Renodup (real_of_mem h hjS) (by simp [hz, hr])
      intro k hk hkj
      simp [rep k (hs.realSub k hk), hkj]
    refine List.mem_filter.mpr ⟨hj, decide_eq_true ?_⟩
    change mcoef145 P j % 3 ≠ 0
    simpa [mcoef145, hm] using gam_ne145 P j
  have hτ : Inst11 τ := cut_inst11 (inst11_of_inst37 h) _ hp b
  have hz : aux145 τ = 0 := Nat.sub_eq_zero_of_le
    (nodup_length_le145 _ _ hτ.pre.Snodup real)
  have he (j) : j ∈ τ.Re ↔ j ∈ σ.S.erase i :=
    ⟨fun hj => (mem j).mp (hτ.pre.realSub j hj), fun hj => real j ((mem j).mpr hj)⟩
  refine ⟨he, hz, ?_⟩
  have hl := nodup_length_le145 _ _ hτ.pre.Renodup (fun j => (he j).mp)
  have hu := nodup_length_le145 _ _ (h.normal.Snodup.erase i) (fun j => (he j).mpr)
  have hdim : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ hp b
  have hle := nodup_length_le145 _ _ h.normal.Renodup h.normal.realSub
  have hge := nodup_length_le145 _ _ h.normal.Snodup (fun _ => real_of_mem h)
  rw [List.length_erase_of_mem hiS] at hl hu
  have := List.length_pos_of_mem hiS
  rw [phi11, phi11, hz, h.noAux]
  omega

theorem primary_injective (h : Inst37 σ) (ht : TriangleFree σ) (hi : i ∈ σ.Re)
    (ho : σ.dir p i = true) (hj : j ∈ σ.S) (hk : k ∈ σ.S)
    (he : colEq145 (σ.Fp.erase p) (pivotDirection (input11 i) σ.dir p) j k = true) :
    j = k :=
  primary_injective_at h (isolated_of_free ht hi) ho hj hk he

theorem primary_forms (h : Inst37 σ) (ht : TriangleFree σ) (hi : i ∈ σ.Re)
    (hp : p ∈ σ.Fp) (ho : σ.dir p i = true) (b : Bool) :
    let τ := cut11 σ (input11 i) p b
    (∀ j, j ∈ τ.Re ↔ j ∈ σ.S.erase i) ∧ aux145 τ = 0 ∧ phi11 τ = phi11 σ - 4 :=
  primary_forms_at h (isolated_of_free ht hi) hi hp ho b

end KnuthChart

namespace KnuthChart

open KnuthEquality

/-- A relation of length four through i. Distinctness of the remaining
    three names follows from distinctness of the original directions. -/
def FourAt (σ : State145) (i : Nat) : Prop :=
  ∃ j ∈ σ.S.erase i, ∃ k ∈ σ.S.erase i, ∃ t ∈ σ.S.erase i,
    ∀ q ∈ σ.Fp, xor (xor (σ.dir q j) (σ.dir q k)) (σ.dir q t) = σ.dir q i

theorem primary_triangle {σ : State145} {i p : Nat} (h : Inst37 σ)
    (ht : TriangleFree σ) (hi : i ∈ σ.Re) (hp : p ∈ σ.Fp)
    (ho : σ.dir p i = true) (b : Bool) :
    TriangleFree (cut11 σ (input11 i) p b) ↔ ¬ FourAt σ i := by
  let τ := cut11 σ (input11 i) p b
  have hm := (primary_forms h ht hi hp ho b).1
  constructor
  · rintro hf ⟨j, hj, k, hk, t, ht', he⟩
    obtain ⟨q, hq, hn⟩ := hf j ((hm j).mpr hj) k ((hm k).mpr hk) t ((hm t).mpr ht')
    apply hn
    have eq := he q (List.mem_of_mem_erase hq)
    have ep := he p hp
    change xor (pivotDirection (input11 i) σ.dir p q j)
      (pivotDirection (input11 i) σ.dir p q k) = pivotDirection (input11 i) σ.dir p q t
    rw [ho] at ep
    unfold pivotDirection input11
    cases ex : σ.dir q i
    · rw [ex] at eq
      exact bxor_false145 eq
    · rw [ex] at eq
      simp only [ite_true, xorDir]
      rw [KnuthNet.xor_exchange]
      have hq' := Bool.eq_not_of_ne (bne_iff_ne.mp eq)
      have hp' := Bool.eq_not_of_ne (bne_iff_ne.mp ep)
      simp [hq', hp']
  intro hn j hj k hk t ht'
  apply Classical.byContradiction
  intro he
  let l := fun x : Nat → Bool => xor (xor (x j) (x k)) (x t)
  have hl : BoolLinearForm l := by
    refine ⟨rfl, fun x y => ?_⟩
    unfold l xorDir
    rw [KnuthNet.xor_exchange (x j), KnuthNet.xor_exchange]
  have hv := lift_vanishing ho hl (fun q hq => by
    have e : xor (τ.dir q j) (τ.dir q k) = τ.dir q t :=
      Classical.byContradiction fun hne => he ⟨q, hq, hne⟩
    exact (show xor (xor (τ.dir q j) (τ.dir q k)) (τ.dir q t) = false by rw [e, Bool.xor_self]))
  have hj' := (hm j).mp hj
  have hk' := (hm k).mp hk
  have hu := (hm t).mp ht'
  cases e : l (σ.dir p) with
  | false =>
    obtain ⟨q, hq, hne⟩ := ht j (real_of_mem h (List.mem_of_mem_erase hj'))
      k (real_of_mem h (List.mem_of_mem_erase hk')) t (real_of_mem h (List.mem_of_mem_erase hu))
    exact hne (bxor_false145 (show l (σ.dir q) = false by rw [hv q hq, e, Bool.and_false]))
  | true =>
    exact hn ⟨j, hj', k, hk', t, hu, fun q hq => by
      change l (σ.dir q) = _
      rw [hv q hq, e, Bool.and_true]⟩

#print axioms primary_coefficient
#print axioms primary_forms
#print axioms primary_triangle

end KnuthChart
