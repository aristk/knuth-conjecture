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
  rw [spec_add37, spec_scale145, spec_shift145 n q hq]
  have h := hz y hy
  unfold chiZ
  cases b <;> cases hd : dotB q y <;> simp [hd, signZ] at h ⊢ <;> omega

#print axioms affine_pair_coeff

/-- Averaging on the accepting half leaves the constant and the term
at its normal. They cancel, so the constant is nonzero for a literal. -/
theorem literal_bound (n : Nat) (c : List Bool → Int) (h : Full n c)
    (q : List Bool) (hq : q ∈ freqs37 n c) (b : Bool)
    (he : ∀ y ∈ allMasks n, spec145 n c y % 3 = 0 ↔ dotB q y = b) :
    Q37 n c ≤ 4 := by
  obtain ⟨hql, hq0, hqc⟩ := (mem_freqs37 n c q).mp hq
  have hp := affine_pair_coeff n c q hql b (fun y hy => (he y hy).mpr)
    (zerosM145 n) (mem_allMasks_iff145.mpr (length_zerosM145 n))
  rw [xorM_comm145, xorM_zerosM145 q n hql] at hp
  have h0 : c (zerosM145 n) % 3 ≠ 0 := by
    cases b <;> simp [signZ] at hp <;> omega
  have hf : Full145 n c := fun y hy hor => h y hy (fun u hu => by
    obtain ⟨hl, _, hc⟩ := (mem_freqs37 n c u).mp hu
    exact hor u (mem_allMasks_iff145.mpr hl) hc)
  have bound := aff_half37 n c hf q hql (!b) (fun e => hq0 e.1) (fun y hy => by
    rw [he y hy]
    cases b <;> cases dotB q y <;> decide)
  rw [ite_eq_left h0] at bound
  rw [Q37, full_rank h]
  omega

#print axioms literal_bound

end KnuthSpectrum
