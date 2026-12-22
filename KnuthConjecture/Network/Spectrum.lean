import KnuthConjecture.Charts.V3n7Period2f

set_option autoImplicit false

/-!
# Criticality in two spectral bounds

Multiplying the entire sum by the sign of a fresh coordinate leaves
its zero set unchanged up to a free bit. Unless the constant vanishes
and a translation flips every sign, the enlarged spectrum has full
rank. This gives the sharp constant and the equality condition from
the existing bounds for arbitrary spectra.
-/

namespace KnuthSpectrum

def Full (n : Nat) (c : List Bool → Int) : Prop :=
  ∀ v ∈ allMasks n, (∀ w ∈ freqs37 n c, dotB w v = false) → v = zerosM145 n

def Critical (n : Nat) (c : List Bool → Int) : Prop :=
  c (zerosM145 n) % 3 = 0 ∧ ∃ v ∈ allMasks n, ∀ w ∈ freqs37 n c, dotB w v = true

theorem full_rank {n : Nat} {c : List Bool → Int} (h : Full n c) : rank37 n c = n := by
  obtain ⟨B, hB, _, hI, hl⟩ := basis_of_ann0_37 n _ (freqs_length37 n c) h
  exact Nat.le_antisymm
    (length_le_of_indep145 n _ (greedy_freqs_length37 n c) (greedy_freqs_indep37 n c))
    (Nat.le_trans (Nat.le_of_eq hl.symm) (rank_ge37 n c B hI hB))

#print axioms full_rank

/-- Multiply the sum by the sign of a fresh coordinate. -/
private def signed (c : List Bool → Int) : List Bool → Int
  | true :: w => c w
  | _ => 0

private theorem signed_zero (n : Nat) (c : List Bool → Int) (b : Bool) (y : List Bool) :
    spec145 (n + 1) (signed c) (b :: y) % 3 = 0 ↔ spec145 n c y % 3 = 0 := by
  have he : spec145 (n + 1) (signed c) (b :: y) = signZ b * spec145 n c y := by
    rw [spec_split145]
    simp only [signed, Int.zero_add, spec145, Int.mul_assoc]
    exact sum_map_mul_left_int _ _ (fun w => c w * chiZ w y)
  rw [he]
  cases b <;> simp [signZ] <;> omega

#print axioms signed_zero

private theorem signed_nc (n : Nat) (c : List Bool → Int) :
    nc145 (n + 1) (signed c) ≤ nc145 n c + 1 := by
  have he : supp145 (n + 1) (signed c) = supp145 n c := by
    simp [supp145, allMasks, List.countP_map, Function.comp_def, signed]
    apply congrArg (fun p => (allMasks n).countP p)
    funext w
    exact decide_not
  rw [supp_nc145, supp_nc145] at he
  simp [zerosM_succ145, signed] at he
  split at he <;> omega

#print axioms signed_nc

private theorem signed_full {n : Nat} {c : List Bool → Int} (h : Full n c)
    (hnc : ¬ Critical n c) : Full (n + 1) (signed c) := by
  intro u hu hort
  rw [mem_allMasks_iff145] at hu
  cases u with
  | nil => simp at hu
  | cons b v =>
    have hv : v ∈ allMasks n := mem_allMasks_iff145.mpr (by simpa using hu)
    have hd : ∀ w, w.length = n → c w % 3 ≠ 0 → dotB w v = b := by
      intro w hw hc
      have he := hort (true :: w) ((mem_freqs37 _ _ _).mpr
        ⟨by simp [hw], by simp [zerosM_succ145], hc⟩)
      cases b <;> simpa [dotB] using he
    have hf : ∀ w ∈ freqs37 n c, dotB w v = b := by
      intro w hw
      obtain ⟨hl, _, hc⟩ := (mem_freqs37 n c w).mp hw
      exact hd w hl hc
    cases b
    · rw [h v hv hf, zerosM_succ145]
    · exfalso
      apply hnc
      refine ⟨?_, v, hv, hf⟩
      apply Classical.byContradiction
      intro hc
      have he := hd (zerosM145 n) (length_zerosM145 n) hc
      simp [dotB_zerosM145] at he

#print axioms signed_full

theorem never_critical {n : Nat} {c : List Bool → Int} (h : Full n c)
    (hN : Never3_145 n c) (hQ : 6 < Q37 n c) : Critical n c := by
  apply Classical.byContradiction
  intro hnc
  have hN' : Never3_145 (n + 1) (signed c) := by
    intro u hu
    rw [mem_allMasks_iff145] at hu
    cases u with
    | nil => simp at hu
    | cons b y =>
      rw [Ne, signed_zero]
      exact hN y (mem_allMasks_iff145.mpr (by simpa using hu))
  have hQ' := nz_spec37 _ _ hN'
  rw [Q37, full_rank (signed_full h hnc)] at hQ'
  rw [Q37, full_rank h] at hQ
  have hm := signed_nc n c
  omega

#print axioms never_critical

private theorem exists_change {n : Nat} {c : List Bool → Int} (h : Full n c)
    {v : List Bool} (hv : v ∈ allMasks n) (hne : v ≠ zerosM145 n) :
    ∃ w ∈ freqs37 n c, dotB w v = true := by
  apply Classical.byContradiction
  intro hall
  apply hne
  apply h v hv
  intro w hw
  cases hd : dotB w v
  · rfl
  · exact False.elim (hall ⟨w, hw, hd⟩)

#print axioms exists_change

theorem period_critical {n : Nat} {c : List Bool → Int} (h : Full n c) {v : List Bool}
    (hv : v ∈ allMasks n) (hp : IsPeriod37 n c v) (hne : v ≠ zerosM145 n)
    (hk : nc145 n c + 2 ≤ 2 * n) : Critical n c := by
  apply Classical.byContradiction
  intro hnc
  have hf := signed_full h hnc
  have hv' (b : Bool) : b :: v ∈ allMasks (n + 1) :=
    mem_allMasks_iff145.mpr (by simp [mem_allMasks_iff145.mp hv])
  have hp' : IsPeriod37 (n + 1) (signed c) (false :: v) := by
    intro u hu
    rw [mem_allMasks_iff145] at hu
    cases u with
    | nil => simp at hu
    | cons b y =>
      rw [xorM_cons145, signed_zero, signed_zero]
      exact hp y (mem_allMasks_iff145.mpr (by simpa using hu))
  obtain ⟨a, ha, had⟩ := exists_change hf (hv' true) (by simp [zerosM_succ145])
  obtain ⟨b, hb, hbd⟩ := exists_change hf (hv' false) (by simp [zerosM_succ145, hne])
  have had' : dotB a (false :: v) = false := by
    have hc := ((mem_freqs37 _ _ _).mp ha).2.2
    cases a with
    | nil => simp [signed] at hc
    | cons x w =>
      cases x
      · simp [signed] at hc
      · simpa [dotB] using had
  have hbound := period2f37 _ _ _ (hv' false) hp' a ha had' b hb hbd
  rw [full_rank hf] at hbound
  have hm := signed_nc n c
  omega

#print axioms period_critical

/-- A translation partitions the spectrum. The ranks of the parts
    add to at least the rank of their union. -/
theorem split_potential (n : Nat) (c : List Bool → Int) (v : List Bool) :
    Q37 n c ≤ Q37 n (fixPart37 v c) + Q37 n (flipPart37 v c) := by
  let A := fixPart37 v c
  let B := flipPart37 v c
  have ha (w) : w ∈ freqs37 n A ↔ w ∈ freqs37 n c ∧ dotB w v = false := by
    rw [mem_freqs37, mem_freqs37, fix_supp37]
    simp only [and_left_comm, and_comm]
  have hb (w) : w ∈ freqs37 n B ↔ w ∈ freqs37 n c ∧ dotB w v = true := by
    rw [mem_freqs37, mem_freqs37, flip_supp37]
    simp only [and_left_comm, and_comm]
  have cnt : nc145 n A + nc145 n B ≤ nc145 n c := by
    simp only [nc_eq_length_freqs37, ← List.length_append]
    refine nodup_length_le_gen145 _ _ (List.nodup_append.mpr
      ⟨nodup_freqs37 _ _,nodup_freqs37 _ _,?_⟩) ?_
    · rintro w hw _ hu rfl
      exact Bool.false_ne_true (((ha _).mp hw).2.symm.trans ((hb _).mp hu).2)
    intro w hw
    exact (List.mem_append.mp hw).elim (fun h => ((ha _).mp h).1) (fun h => ((hb _).mp h).1)
  let basis d := greedy145 n [] (freqs37 n d)
  let L := basis A ++ basis B
  have hl (w) (hw : w ∈ L) : w.length = n :=
    (List.mem_append.mp hw).elim (greedy_freqs_length37 n A w) (greedy_freqs_length37 n B w)
  have incl (d) (hd : basis d ⊆ L) (w) (hw : w ∈ freqs37 n d) : InSpan37 n L w :=
    inSpan_trans37 n L (basis d) hl (fun _ hm => inSpan_mem37 _ _ hl _ (hd hm)) w
      (greedy_span145 _ _ [] (by simp) (freqs_length37 _ _) w hw)
  have rank : rank37 n c ≤ rank37 n A + rank37 n B := by
    change (basis c).length ≤ (basis A).length + (basis B).length
    rw [← List.length_append]
    apply indep_le_span37 n L _ hl (greedy_freqs_length37 _ _) (greedy_freqs_indep37 _ _)
    intro w hw
    have hm := greedy_freqs_mem37 n c _ hw
    cases he : dotB w v
    · exact incl A (fun _ h => List.mem_append_left _ h) w ((ha w).mpr ⟨hm,he⟩)
    exact incl B (fun _ h => List.mem_append_right _ h) w ((hb w).mpr ⟨hm,he⟩)
  change Q37 n c ≤ Q37 n A + Q37 n B
  unfold Q37
  omega

/-- If a translation exchanges the zero set and its complement,
    the fixed and flipped sums must both be nowhere zero. -/
theorem anti_bound {n : Nat} {c : List Bool → Int} {v : List Bool} (hv : v ∈ allMasks n)
    (hp : ∀ y ∈ allMasks n, spec145 n c y % 3 = 0 ↔ spec145 n c (xorM145 y v) % 3 ≠ 0) :
    Q37 n c ≤ 20 := by
  have both (y) (hy : y ∈ allMasks n) :
      spec145 n (fixPart37 v c) y % 3 ≠ 0 ∧ spec145 n (flipPart37 v c) y % 3 ≠ 0 := by
    have h := hp y hy
    rw [spec_translate37 n c v hv y hy,spec_fix_add_flip37 n v c y] at h
    omega
  have := nz_spec37 n _ (show Never3_145 n (fixPart37 v c) from fun y hy => (both y hy).1)
  have := nz_spec37 n _ (show Never3_145 n (flipPart37 v c) from fun y hy => (both y hy).2)
  have := split_potential n c v
  omega

/-- At noncriticality the fresh sign raises the potential by at
    least four without destroying an antiperiod. -/
theorem anti_critical {n : Nat} {c : List Bool → Int} (h : Full n c) {v : List Bool}
    (hv : v ∈ allMasks n)
    (hp : ∀ y ∈ allMasks n, spec145 n c y % 3 = 0 ↔ spec145 n c (xorM145 y v) % 3 ≠ 0)
    (hq : 16 < Q37 n c) : Critical n c := by
  apply Classical.byContradiction
  intro hn
  have hv' : false :: v ∈ allMasks (n+1) :=
    mem_allMasks_iff145.mpr (by simp [mem_allMasks_iff145.mp hv])
  have he := anti_bound (c := signed c) hv' (by
    intro u hu
    rw [mem_allMasks_iff145] at hu
    cases u with
    | nil => simp at hu
    | cons b y =>
      rw [xorM_cons145, Ne, signed_zero, signed_zero]
      exact hp y (mem_allMasks_iff145.mpr (by simpa using hu)))
  rw [Q37, full_rank (signed_full h hn)] at he
  rw [Q37, full_rank h] at hq
  have := signed_nc n c
  omega

#print axioms anti_critical

end KnuthSpectrum
