import KnuthConjecture.Network.Rechart

set_option autoImplicit false

namespace KnuthChart

theorem clean_spec {σ : State145} (h : σ.Pre) (y : List Bool) :
    spec145 σ.Fp.length (spec (clean145 σ)) y % 3 = spec145 σ.Fp.length (spec σ) y % 3 := by
  let x := fun i => xor (σ.x0 i) (spanShift (chartDirs σ.Fp σ.dir) y i)
  have ho := wsum_clean145 h (y := x) ⟨y, rfl⟩
  have hn := wsum_cleanRe145 σ x
  change spec145 (clean145 σ).Fp.length (spec (clean145 σ)) y % 3 = _
  unfold spec
  rw [spec_coef37, spec_coef37]
  change (-(↑(σ.r + 2 * mconst145 σ) : Int) - 2 * ↑(wsumOver (clean145 σ).sign
    (clean145 σ).Re x)) % 3 = (-(σ.r : Int) - 2 * ↑(wsumOver σ.sign σ.Re x)) % 3
  omega

#print axioms clean_spec

theorem clean_coef {σ : State145} (h : σ.Pre) {w : List Bool} (hw : w ∈ allMasks σ.Fp.length) :
    spec (clean145 σ) w % 3 = spec σ w % 3 := by
  have hz : ∀ y ∈ allMasks σ.Fp.length,
      spec145 σ.Fp.length (fun u => spec (clean145 σ) u - spec σ u) y % 3 = 0 := by
    intro y _
    rw [spec_sub37]
    have := clean_spec h y
    omega
  have := spec_zero145 _ _ hz w hw
  omega

#print axioms clean_coef

theorem clean_c0 {σ : State145} (h : σ.Pre)
    (hn : ∀ i ∈ σ.Re, zeroCol145 σ.Fp σ.dir i = false) :
    spec (clean145 σ) (zerosM145 σ.Fp.length) % 3 =
      (-((σ.Re.map (wt37 σ.sign)).sum + (σ.r : Int))) % 3 := by
  have he : σ.Re.filter (fun i => form σ i == zerosM145 σ.Fp.length) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    obtain ⟨p, hp, hd⟩ := (zeroCol_false145 _ _ _).mp (hn i hi)
    have hm : true ∈ form σ i := List.mem_map.mpr ⟨p, hp, hd⟩
    simp only [beq_iff_eq]
    intro hz
    rw [hz] at hm
    simp [zerosM145] at hm
  rw [clean_coef h (mem_allMasks_iff145.mpr (length_zerosM145 _))]
  unfold spec coef37
  rw [he]
  simp

#print axioms clean_c0

end KnuthChart
