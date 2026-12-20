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

end KnuthSpectrum
