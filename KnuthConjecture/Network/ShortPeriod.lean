import KnuthConjecture.Network.Unread

set_option autoImplicit false

/-! # Periods moving at most two signs -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {i j : Nat} {z : Bits}

/-- In a cheap computation either half has cost at most twelve, since
    a negative price on the other half violates the smaller-rank bound. -/
theorem Fit.section_price (h : Fit σ n) (ih : Below Lower σ)
    (hp : 20 ≤ phi11 σ) (hv : (n.price : Int) + 6 ≤ phi11 σ)
    {l : Signal11} (hl : BoolLinearForm l) {p : Nat} (hm : p ∈ σ.Fp)
    (ho : l (σ.dir p) = true) (b : Bool) : cost11 σ l p b ≤ 12 := by
  have hh := cost_pair11 h.inst l hm b
  dsimp only at hh
  have hu := h.sub (X11.netCutSub h.inst hl hm ho (!b))
  have hc : 0 ≤ cost11 σ l p (!b) := by
    unfold cost11
    by_cases hw : 14 < phi11 (cut11 σ l p (!b))
    · have := ih.large hu hw (Nat.le_of_eq (cut_dim11 _ hm _))
      omega
    omega
  omega

/-- A period flipping just two real coordinates becomes a single free
    flip on the half where the two contributions add. -/
theorem Fit.no_short_period (h : Fit σ n) (hi : Inst37 σ) (ih : Below Lower σ)
    (hp : 20 ≤ phi11 σ) (hv : (n.price : Int) + 6 ≤ phi11 σ)
    (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z)
    (hr : ∀ x, σ.Dom x → target σ x = target σ (xorDir x z))
    (h1 : i ∈ σ.Re) (h2 : j ∈ σ.Re) (hu : z i = true)
    (hf : ∀ k ∈ σ.Re, k ≠ i → k ≠ j → z k = false) : False := by
  by_cases he : z j = false
  · obtain ⟨x, hx, _, hn⟩ := free_sensitive h.inst (by omega) h1 hz hu
      (fun k hk hki => if e : k = j then e.symm ▸ he else hf k hk hki e)
    exact hn (hr x hx)
  by_cases hn : i = j
  · obtain ⟨x, hx, _, hh⟩ := free_sensitive h.inst (by omega) h1 hz hu
      (fun k hk hki => hf k hk hki (hn ▸ hki))
    exact hh (hr x hx)
  have hj : z j = true := by simpa using he
  obtain ⟨p, hm, hd⟩ := h.inst.distinct i (hi.normal.realSub i h1) j (hi.normal.realSub j h2) hn
  let l := xor11 i j
  have hl : BoolLinearForm l := boolLinear_pair114 i j
  have ho : l (σ.dir p) = true := bne_iff_ne.mpr hd
  obtain ⟨b, hk, hnr, _, _⟩ := cancelling_phase hi hm h1 h2 hn
    (pair_survives hi h1 h2 hd) (xor11_colEq hd false)
  let τ := cut11 σ l p (!b)
  let P := sect145 σ l p (!b)
  let k := rep145 P i
  have hk' : k ∈ τ.Re := opposite_real hi hm hk hnr
  have sub : Sub σ τ := X11.netCutSub h.inst hl hm ho (!b)
  have hc : phi11 σ - phi11 τ ≤ 12 := h.section_price ih hp hv hl hm ho (!b)
  have hx : τ.Dom τ.x0 := ⟨[], by funext t; simp [spanShift_nil_right37]⟩
  have hy : τ.Dom (xorDir τ.x0 z) := by
    have hh := cut_dom11 h.inst hl hm ho (!b)
    apply (hh _).mpr
    refine ⟨dom_translate (sub.dom _ hx) hz, ?_⟩
    rw [hl.map_xor, ((hh _).mp hx).2]
    simp [l, xor11, hu, hj]
  have hz' : CosetPts (fun _ => false) (chartDirs τ.Fp τ.dir) z := by
    have eq : xorDir τ.x0 (xorDir τ.x0 z) = z := by
      funext t; simp [xorDir]
    rw [← eq]
    exact difference_direction hx hy
  have hki : z k = true := by
    have e : colEq145 τ.Fp τ.dir i k = true := (rep_colEq145 P (hi.normal.realSub i h1)).2
    have eq := dom_colEq145 sub.inst.pre.chart hy e
    cases ea : τ.x0 i <;> cases eb : τ.x0 k <;> cases ec : z k <;> simp [xorDir, hu, ea, eb, ec] at eq ⊢
  obtain ⟨x, hx', hy', he'⟩ := free_sensitive sub.inst (by omega) hk' hz' hki (by
    intro t ht ht'
    have hrep : rep145 P t = t := ((mem_reps145 P t).mp (sub.inst.pre.realSub t ht)).2
    apply hf t (real_of_mem hi ((mem_nz145 P t).mp
      ((mem_reps145 P t).mp (sub.inst.pre.realSub t ht)).1).1)
    · intro e; subst t; exact ht' hrep.symm
    intro e
    subst t
    exact ht' (hrep.symm.trans (rep_congr145 P (hi.normal.realSub j h2)
      (colEq_symm145 (xor11_colEq hd (!b))))))
  exact he' ((sub_target h.inst sub).agree hx' hy' (hr x (sub.dom _ hx')))

#print axioms Fit.no_short_period

end KnuthNet
