import KnuthConjecture.Charts.V3n7Q12
import KnuthConjecture.Network.Spectrum

set_option autoImplicit false

namespace KnuthSpectrum

/-- Vanishing on a hyperplane forces cancellation between each pair of frequencies
    differing by its normal. Multiply the spectrum by the hyperplane selector. -/
theorem affine_pair_coeff (n : Nat) (c : List Bool → Int) (q : List Bool) (hq : q.length = n)
    (b : Bool) (hz : ∀ y ∈ allMasks n, dotB q y = b → spec145 n c y % 3 = 0) :
    ∀ w ∈ allMasks n, (c w + signZ b * c (xorM145 w q)) % 3 = 0 := by
  apply spec_zero145 n (fun w => c w + signZ b * shift145 q c w)
  intro y hy
  have hs : spec145 n (fun w => signZ b * shift145 q c w) y =
      signZ b * spec145 n (shift145 q c) y := by
    simp only [spec145, Int.mul_assoc, sum_map_mul_left_int]
  rw [spec_add37, hs, spec_shift145 n q hq]
  have h := hz y hy
  unfold chiZ
  cases b <;> cases hd : dotB q y <;> simp [hd, signZ] at h ⊢ <;> omega

#print axioms affine_pair_coeff

/-- If the accepting hyperplane has a supported normal, its indicator is a literal.
    Freeze the term at the normal to its value on the rejecting half. -/
theorem literal_bound (n : Nat) (c : List Bool → Int) (h : Full n c)
    (q : List Bool) (hq : q ∈ freqs37 n c) (b : Bool)
    (he : ∀ y ∈ allMasks n, spec145 n c y % 3 = 0 ↔ dotB q y = b) :
    Q37 n c ≤ 4 := by
  obtain ⟨hql, hq0, hqc⟩ := (mem_freqs37 n c q).mp hq
  rcases (Classical.em (∃ w ∈ freqs37 n c, w ≠ q)).symm with only | ⟨w, hw, hwq⟩
  · refine Int.le_of_eq (q37_single37 n c q hql hq0 hqc ?_)
    intro u hu hu0 huc
    exact Classical.byContradiction fun huq =>
      only ⟨u, (mem_freqs37 n c u).mpr ⟨mem_allMasks_iff145.mp hu, hu0, huc⟩, huq⟩
  have pair := affine_pair_coeff n c q hql b (fun y hy => (he y hy).mpr)
  let d := shiftC37 n (fun u => c u - (if u = q then c q else 0)) (c q * signZ b)
  have d0 : d (zerosM145 n) % 3 ≠ 0 := by
    have hp := pair (zerosM145 n) (mem_allMasks_iff145.mpr (length_zerosM145 n))
    rw [xor_zeros_left37 q n hql] at hp
    cases b <;> simp [d, shiftC37, Ne.symm hq0, signZ] at hp ⊢ <;> omega
  have dn : Never3_145 n d := by
    intro y hy
    have hy' := he y hy
    unfold d
    rw [spec_shiftC37, spec_sub37, spec_indicator37 n q (mem_allMasks_iff145.mpr hql)]
    unfold chiZ
    cases b <;> cases hd : dotB q y <;> simp [hd, signZ] at hy' ⊢ <;> omega
  have df : ∀ u, u ∈ freqs37 n d ↔ u ∈ freqs37 n c ∧ u ≠ q := by
    intro u
    rw [mem_freqs37, mem_freqs37]
    by_cases hu : u = zerosM145 n
    · simp [hu]
    by_cases huq : u = q <;> simp [d, shiftC37, hu, huq, hq0]
  -- The two surviving frequencies w and w + q together still detect q.
  obtain ⟨hwl, hw0, hwc⟩ := (mem_freqs37 n c w).mp hw
  have hl : w.length = q.length := hwl.trans hql.symm
  have hwp : xorM145 w q ∈ freqs37 n d := by
    refine (df _).mpr ⟨(mem_freqs37 n c _).mpr
      ⟨(length_xorM145 hl).trans hwl, ?_, ?_⟩, ?_⟩
    · intro hz
      exact hwq (eq_of_xorM_zeros145 w q hl (by rw [hwl]; exact hz))
    · have hp := pair w (mem_allMasks_iff145.mpr hwl)
      cases b <;> simp [signZ] at hp <;> omega
    · intro heq
      apply hw0
      rw [← xor_xor145 w q hl, heq, xorM_self145, hql]
  have dF : Full n d := by
    intro v hv hvd
    apply h v hv
    intro u hu
    by_cases huq : u = q
    · have hp := hvd _ hwp
      rw [dotB_xorM145 w q v hl, hvd w ((df w).mpr ⟨hw, hwq⟩), Bool.false_xor] at hp
      rw [huq, hp]
    exact hvd u ((df u).mpr ⟨hu, huq⟩)
  have drop : nc145 n d + 1 ≤ nc145 n c := by
    rw [nc_eq_length_freqs37, nc_eq_length_freqs37]
    refine nodup_length_le_gen145 (q :: freqs37 n d) _ (List.nodup_cons.mpr
      ⟨by simp [df], nodup_freqs37 n d⟩) ?_
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hq
    exact ((df u).mp hu).1
  have bound : Q37 n d ≤ 6 := by
    apply Int.le_of_not_gt
    exact fun hgt => d0 (never_critical dF dn hgt).1
  unfold Q37 at bound ⊢
  rw [full_rank dF] at bound
  rw [full_rank h]
  omega

#print axioms literal_bound

end KnuthSpectrum
