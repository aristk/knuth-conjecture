import KnuthConjecture.Network.CleanSpec
import KnuthConjecture.Network.Parallel

set_option autoImplicit false

namespace KnuthNet

open KnuthChart KnuthSpectrum

/-- If the equation kills no real form, the constant coefficient stays
    the same on the two halves. -/
theorem parallel_constant {σ : State145} (h : Inst11 σ) (l : Signal11) {p : Nat}
    (hp : p ∈ σ.Fp) (b : Bool) (hz : hOne145 (sect145 σ l p b) = 0) :
    let τ := cut11 σ l p b
    let ρ := cut11 σ l p (!b)
    spec τ (zerosM145 τ.Fp.length) % 3 = spec ρ (zerosM145 ρ.Fp.length) % 3 := by
  let P := sect145 σ l p b
  have hn : ∀ i ∈ P.Re, zeroCol145 P.Fp P.dir i = false := by
    intro i hi
    apply Bool.eq_false_iff.mpr
    intro he
    have hpos : 0 < hOne145 P := List.length_pos_of_mem (List.mem_filter.mpr ⟨hi, he⟩)
    exact (Nat.ne_of_gt hpos) hz
  exact (clean_c0 (sect145_pre h.pre l hp b) hn).trans
    (clean_c0 (sect145_pre h.pre l hp (!b)) hn).symm

#print axioms parallel_constant

/-- A period interchanging the halves bounds either price by six
    whenever the opposite half costs strictly more than zero. -/
theorem period_price {σ : State145} (h : Inst11 σ) {l : Signal11} (hl : BoolLinearForm l)
    {p : Nat} (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true) {z : Nat → Bool}
    (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z) (hu : l z = true)
    (hr : ∀ x, σ.Dom x → target σ x = target σ (xorDir x z))
    (b : Bool) (hc : 0 < cost11 σ l p (!b)) : cost11 σ l p b ≤ 6 := by
  have he := cost_even11 σ l p b
  have hs := cost_pair11 h l hp b
  dsimp only at hs
  by_cases hk : hOne145 (sect145 σ l p b) = 0
  · have hm := parallel_support h hl hp ho hz hu hr b
    dsimp only at hm
    rw [supp_nc145, supp_nc145, nc_eq (cut_inst11 h l hp b),
      nc_eq (cut_inst11 h l hp (!b)), parallel_constant h l hp b hk] at hm
    unfold cost11 phi11 at hs he hc ⊢
    omega
  · omega

#print axioms period_price

end KnuthNet
