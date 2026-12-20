import KnuthConjecture.Network.Visible

set_option autoImplicit false

namespace KnuthNet

open KnuthChart KnuthSpectrum

/-- Adding a direction to a chart point stays on the chart. -/
theorem dom_translate {σ : State145} {x z : Nat → Bool} (hx : σ.Dom x)
    (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z) :
    σ.Dom (xorDir x z) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hz
  obtain ⟨w, hw⟩ := spanShift_xor (chartDirs σ.Fp σ.dir) u v
  refine ⟨w, ?_⟩
  funext j
  simp only [hw, xorDir, Bool.false_xor, Bool.xor_assoc]

#print axioms dom_translate

/-- A direction changing the cut bit identifies the two parallel sections
    by a translation in the common parameter space. -/
theorem parallel_mask {σ : State145} (h : Inst11 σ) {l : Signal11} (hl : BoolLinearForm l)
    {p : Nat} (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true) {z : Nat → Bool}
    (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z) (hu : l z = true) (b : Bool) :
    let τ := cut11 σ l p b
    let ρ := cut11 σ l p (!b)
    ∃ v ∈ allMasks τ.Fp.length, ∀ y ∈ allMasks τ.Fp.length,
      ρ.point (xorM145 y v) = xorDir (τ.point y) z := by
  intro τ ρ
  have ht : τ.Dom τ.x0 := by
    refine ⟨[], ?_⟩
    funext j
    simp [spanShift_nil_right37]
  obtain ⟨hx, hx'⟩ := (cut_dom11 h hl hp ho b _).mp ht
  have hy : ρ.Dom (xorDir τ.x0 z) :=
    (cut_dom11 h hl hp ho (!b) _).mpr ⟨dom_translate hx hz, by rw [hl.map_xor, hx', hu, Bool.xor_true]⟩
  obtain ⟨w, hw⟩ := hy
  let d := spanShift (chartDirs ρ.Fp ρ.dir) w
  have hd : CosetPts (fun _ => false) (chartDirs ρ.Fp ρ.dir) d :=
    ⟨w, by funext j; simp [d]⟩
  obtain ⟨v, hv, _, hv'⟩ := chart_shift (σ := ρ) hd
  refine ⟨v, hv, ?_⟩
  intro y hmem
  rw [hv' y hmem]
  funext j
  have he : xor (τ.x0 j) (z j) = xor (ρ.x0 j) (d j) := congrFun hw j
  change xor (xor (ρ.x0 j) (spanShift (chartDirs ρ.Fp ρ.dir) y j)) (d j) =
    xor (xor (τ.x0 j) (spanShift (chartDirs ρ.Fp ρ.dir) y j)) (z j)
  rw [Bool.xor_right_comm, ← he, Bool.xor_right_comm (τ.x0 j)]

#print axioms parallel_mask

/-- A period interchanging the parallel sections preserves the spectral
    support size modulo three. -/
theorem parallel_support {σ : State145} (h : Inst11 σ) {l : Signal11} (hl : BoolLinearForm l)
    {p : Nat} (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true) {z : Nat → Bool}
    (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z) (hu : l z = true)
    (hr : ∀ x, σ.Dom x → target σ x = target σ (xorDir x z)) (b : Bool) :
    let τ := cut11 σ l p b
    let ρ := cut11 σ l p (!b)
    supp145 τ.Fp.length (spec τ) % 3 = supp145 ρ.Fp.length (spec ρ) % 3 := by
  intro τ ρ
  obtain ⟨v, hv, hv'⟩ := parallel_mask h hl hp ho hz hu b
  apply support_congr τ.Fp.length (spec τ) (spec ρ) v hv
  intro y hy
  have ht (e : Bool) (x : Nat → Bool) (hx : (cut11 σ l p e).Dom x) :
      target (cut11 σ l p e) x = target σ x :=
    ((cut_inst11 h l hp e).pre.output hx).symm.trans
      ((cut_output h l hp e hx).trans (h.pre.output ((cut_dom11 h hl hp ho e x).mp hx).1))
  change spec145 τ.Fp.length (spec τ) y % 3 = 0 ↔
    spec145 ρ.Fp.length (spec ρ) (xorM145 y v) % 3 = 0
  have he : ρ.point (xorM145 y v) = xorDir (τ.point y) z := hv' y hy
  have hx : τ.Dom (τ.point y) := ⟨y, rfl⟩
  rw [← point_spec τ, ← point_spec ρ, ht b (τ.point y) hx,
    ht (!b) (ρ.point (xorM145 y v)) ⟨xorM145 y v, rfl⟩, he,
    hr (τ.point y) ((cut_dom11 h hl hp ho b _).mp hx).1]

#print axioms parallel_support

end KnuthNet
