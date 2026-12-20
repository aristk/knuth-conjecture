import KnuthConjecture.Network.Unread

set_option autoImplicit false

/-! # Dependence on a set of real coordinates -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {x : Bits}

theorem complement (hi : Inst11 σ) (hb : Balanced σ) (hx : σ.Dom x) :
    ∃ y, σ.Dom y ∧ target σ x = target σ y ∧ ∀ i ∈ σ.Re, y i = !(x i) := by
  obtain ⟨hc, v, hv, hf⟩ := hb
  obtain ⟨u, hu⟩ := hx
  obtain ⟨t, hl, he⟩ := exists_len_mask37 (chartDirs σ.Fp σ.dir) u
  have ht : t ∈ allMasks σ.Fp.length := mem_allMasks_iff145.mpr (by simpa [chartDirs] using hl)
  have ex : x = σ.point t := by funext k; simp only [hu, State145.point, he]
  rw [ex]
  refine ⟨σ.point (xorM145 t v), ⟨_, rfl⟩, ?_, ?_⟩
  · have hz : spec145 σ.Fp.length (fixPart37 v (spec σ)) t % 3 = 0 := by
      rw [spec_emod145 _ _ (fun _ => 0) ?_ t]
      · simp [spec145, sum_map_zero_int]
      intro w hw
      by_cases hw0 : w = zerosM145 σ.Fp.length
      · simp [hw0, fixPart37, dotB_zerosM145, hc]
      by_cases hn : spec σ w % 3 = 0
      · unfold fixPart37; split <;> simp [hn]
      have := hf w ((mem_freqs37 _ _ _).mpr ⟨mem_allMasks_iff145.mp hw, hw0, hn⟩)
      simp [fixPart37, this]
    rw [Bool.eq_iff_iff, point_spec, point_spec, spec_translate37 _ _ _ hv _ ht,
      spec_fix_add_flip37 _ v (spec σ) t]
    omega
  intro i hi'
  have := hf _ ((mem_freq hi _).mpr (List.mem_map.mpr ⟨i, hi', rfl⟩))
  simp only [State145.point, spanShift_chart37]
  rw [dotB_xorM_right145 _ t v ((mem_allMasks_iff145.mp ht).trans (mem_allMasks_iff145.mp hv).symm)
    ((length_form37 _ _ _).trans (mem_allMasks_iff145.mp ht).symm), this]
  simp

/-- The selected real coordinates determine the test, even when some
    original input names have been dropped on a face. -/
structure Determines (σ : State145) (L : List Nat) (a : Nat → Nat) : Prop where
  real : ∀ i ∈ L, a i ∈ σ.Re
  agree : ∀ {x y}, σ.Dom x → σ.Dom y → (∀ i ∈ L, x (a i) = y (a i)) → target σ x = target σ y

variable {L : List Nat}

theorem Reads.determines (ha : Reads σ n a) (h : Fit σ n) (hi : Inst37 σ) :
    Determines σ n.X a :=
  ⟨fun i hi' => real_of_mem hi (ha i hi').1, fun hx hy => ha.agree h.run hx hy⟩

theorem Determines.two (ha : Determines σ L a) (hi : Inst37 σ) (hp : 4 < phi11 σ) :
    2 ≤ L.length := by
  have ht := nonconstant hi (by omega)
  cases eq : L with
  | nil =>
    apply False.elim
    apply ht
    exact Fixed.of_eq fun _ hx _ hy => ha.agree hx hy (by simp [eq])
  | cons i l =>
    cases l with
    | cons j l => simp
    | nil =>
      have hs : Same σ.Dom (target σ) (coord (a i)) :=
        unary_same ht (fun _ hx _ hy he => ha.agree hx hy (by
          unfold coord at he
          simpa [eq] using he))
      obtain ⟨b, hb⟩ := ((output (inst11_of_inst37 hi)).symm.trans hs).phase
      exact (Int.not_le_of_gt hp (literal_bound_chart hi (ha.real i (by simp [eq])) b
        (fun x hx => (hb x hx).trans (Bool.xor_comm _ _)))).elim

theorem Determines.balanced (ha : Determines σ L a) (hi : Inst37 σ)
    (hk : σ.Re.length + 2 ≤ 2 * σ.Fp.length) (hl : L.length < σ.Fp.length) :
    Balanced σ := by
  apply Classical.byContradiction
  intro hn
  have hs : Ann0_145 σ.Fp.length (L.map fun i => form σ (a i)) := by
    intro v hv ho
    apply Classical.byContradiction
    intro hne
    apply hn
    apply critical_of_period hi hk hv hne
    intro y hy
    rw [← point_spec, ← point_spec]
    have eq : target σ (σ.point (xorM145 y v)) = target σ (σ.point y) := by
      apply ha.agree ⟨_, rfl⟩ ⟨_, rfl⟩
      intro i hi'
      have hyl := mem_allMasks_iff145.mp hy
      simp only [spanShift_chart37]
      rw [dotB_xorM_right145 _ y v (hyl.trans (mem_allMasks_iff145.mp hv).symm)
        ((length_form37 _ _ _).trans hyl.symm),
        ho _ (List.mem_map.mpr ⟨i, hi', rfl⟩), Bool.xor_false]
    rw [eq]
  have h := length_ge_of_ann0_145 _ _ (by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact length_form37 _ _ _) hs
  rw [List.length_map] at h
  omega

/-- A nonaffine target invariant under simultaneous complementation
    needs at least three input names. -/
theorem Determines.three (ha : Determines σ L a) (hi : Inst37 σ) (hb : Balanced σ)
    (hp : 8 < phi11 σ) : 3 ≤ L.length := by
  have ht := nonconstant hi (by omega)
  have hl := ha.two hi (by omega)
  have inst := inst11_of_inst37 hi
  apply Nat.le_of_not_gt
  intro hn
  obtain ⟨i, j, he⟩ : ∃ i j, L = [i, j] := by
    obtain ⟨i, l, he⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < L.length))
    rw [he, List.length_cons] at hn hl
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by omega)
    exact ⟨_, _, he⟩
  let l := xor11 (a i) (a j)
  have hs : Same σ.Dom (target σ) l := by
    apply unary_same ht
    intro x hx y hy hxy
    have d : xor (x (a i)) (y (a i)) = xor (x (a j)) (y (a j)) := by
      change xor (x (a i)) (x (a j)) = xor (y (a i)) (y (a j)) at hxy
      exact bxor_false145 (by rw [xor_exchange, hxy, Bool.xor_self])
    by_cases h0 : x (a i) = y (a i)
    · have h1 := bxor_false145 (d.symm.trans (by simp [h0]))
      exact ha.agree hx hy (by simp [he, h0, h1])
    have h1 := bne_iff_ne.mp (d.symm.trans (bne_iff_ne.mpr h0))
    obtain ⟨z, hz, eq, hz'⟩ := complement inst hb hx
    rw [eq]
    apply ha.agree hz hy
    intro k hk
    rw [hz' _ (ha.real k hk)]
    rcases (by simpa [he] using hk : k = i ∨ k = j) with rfl | rfl
    · exact (Bool.eq_not_of_ne (Ne.symm h0)).symm
    exact (Bool.eq_not_of_ne (Ne.symm h1)).symm
  obtain ⟨b, hb'⟩ := ((output inst).symm.trans hs).phase
  have := affine_q37 σ hi (outAffine_of_linear11 (boolLinear_pair114 (a i) (a j)) b
    (fun x hx => (hb' x hx).trans (Bool.xor_comm _ _)))
  unfold phi11 at hp
  omega

/-- A period in the input coordinates of a network. -/
def ReadPeriod (σ : State145) (n : Net) (a : Nat → Nat) (w : Nat → Bool) : Prop :=
  ∀ x, σ.Dom x → ∀ y, σ.Dom y → (∀ k ∈ n.X, xor (x (a k)) (y (a k)) = w k) →
    target σ x = target σ y

/-- A fixed and a moving character in a period must admit a second
    representation of their sum. The identity can be tested on any mask. -/
theorem period_pair (h : Inst11 σ) (hb : Balanced σ) {v : List Bool}
    (hv : v ∈ allMasks σ.Fp.length) (hp : IsPeriod37 σ.Fp.length (spec σ) v)
    {i j : Nat} (hi : i ∈ σ.Re) (hj : j ∈ σ.Re) (hi' : dotB (form σ i) v = false)
    (hj' : dotB (form σ j) v = true) :
    ∃ k ∈ σ.Re, ∃ t ∈ σ.Re, k ≠ i ∧ t ≠ j ∧ dotB (form σ k) v = false ∧
      dotB (form σ t) v = true ∧ ∀ u, xor (dotB (form σ k) u) (dotB (form σ t) u) =
        xor (dotB (form σ i) u) (dotB (form σ j) u) := by
  have freq (p) (hp : p ∈ σ.Re) :=
    ((mem_freqs37 _ _ _).mp ((mem_freq h _).mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))).2.2
  obtain ⟨s, hs, w, hw, hn, hn', he, hs', hw'⟩ := period_nus37 _ _ _ hv hp _ _
    (mem_allMasks_iff145.mpr (length_form37 _ _ i)) (mem_allMasks_iff145.mpr (length_form37 _ _ j))
    ((fix_supp37 _ _ _).mpr ⟨hi', freq _ hi⟩) ((flip_supp37 _ _ _).mpr ⟨hj', freq _ hj⟩)
  have of_spec (q) (hq : q ∈ allMasks σ.Fp.length) (hc : spec σ q % 3 ≠ 0) :
      ∃ k ∈ σ.Re, form σ k = q := by
    exact List.mem_map.mp ((mem_freq h _).mp ((mem_freqs37 _ _ _).mpr
      ⟨mem_allMasks_iff145.mp hq, fun he => hc (he.symm ▸ hb.1), hc⟩))
  obtain ⟨k, hk, rfl⟩ := of_spec _ hs ((fix_supp37 _ _ _).mp hs').2
  obtain ⟨t, ht, rfl⟩ := of_spec _ hw ((flip_supp37 _ _ _).mp hw').2
  refine ⟨k, hk, t, ht, fun e => hn (congrArg _ e), fun e => hn' (congrArg _ e),
    ((fix_supp37 _ _ _).mp hs').1, ((flip_supp37 _ _ _).mp hw').1, ?_⟩
  intro u
  simpa only [dotB_xorM145 _ _ _ (show (form σ k).length = (form σ t).length by
      simp [form, form37]), dotB_xorM145 _ _ _ (show (form σ i).length = (form σ j).length by
      simp [form, form37])] using congrArg (fun q => dotB q u) he

#print axioms Determines.two
#print axioms Determines.three
#print axioms Determines.balanced
#print axioms period_pair

theorem third_name (hn : n.X.Nodup) (hl : 3 ≤ n.X.length) (i j : Nat) :
    ∃ k ∈ n.X, k ≠ i ∧ k ≠ j := by
  apply Classical.byContradiction
  intro hsub
  have hu : ∀ k ∈ n.X, k ∈ [i, j] := by
    intro k hk
    by_cases hki : k = i
    · simp [hki]
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (Classical.byContradiction
      (fun hkj => hsub ⟨k, hk, hki, hkj⟩)))
  have hh := nodup_length_le145 _ _ hn hu
  simp at hh
  omega

end KnuthNet
