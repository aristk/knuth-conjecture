import KnuthConjecture.Network.CycleFinish

set_option autoImplicit false

/-! # Choosing a counterexample with the most primary readings -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {a : Nat → Nat} {n : Net} {r : Row} {q : Nat}

theorem MainCase.maximal (h : MainCase σ n a) :
    ∃ m d, MainCase σ m d ∧ Packed m ∧ MaxInputs σ m := by
  obtain ⟨k,⟨d,hk⟩,le⟩ := minimize (fun k : Net => ∃ d, MainCase σ k d)
    Net.gates n ⟨_,h⟩
  obtain ⟨m,hm,pk,hx,_⟩ := hk.pack
  refine ⟨_,_,hm,pk,fun l b hl => ?_⟩
  have := le l ⟨b,hl⟩
  have := hl.price
  have := hk.price
  rw [hx]
  unfold Net.price at *
  omega

theorem MainCase.wide_end (h : MainCase σ n a) (max : MaxInputs σ n)
    (pe : PrivateEnd n q r) (len : 4 ≤ r.length) : ¬Colliding σ n q := by
  intro sum
  obtain ⟨i,j,p,face,pair⟩ := h.comparison_form pe.aux sum
  obtain ⟨I,J,hs⟩ := h.fit.run.support pe.aux
  have cost : 3 ≤ saving n q r := by
    have := pe.weight h
    unfold rowWeight at this
    omega
  have forbid {u v} (hp : PairAt σ (xor11 i j) u v) (hu : u ∈ n.X.map a) : False := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact h.no_wide_pair (pe.pivot h.fit.run) (.inr max) len hx
      (h.inst.normal.realSub _ hp.right) ((face.value.trans (hp.form face.linear)).trans
        ((h.reads _ hx).2.xor (Same.refl _ (coord v))).symm)
  exact (face.read hs (pe.supported hs) cost pair).elim (forbid pair) (forbid pair.swap)

theorem MainCase.even_of_sum (h : MainCase σ n a) (hb : Balanced σ)
    (sum : Colliding σ n q) : EvenPort σ n q := by
  obtain ⟨i,hi,j,hj,he⟩ := sum
  obtain ⟨z,hz,all⟩ := balanced_flip h.fit.inst hb
  refine ⟨z,hz,all,fun x hx => he.agree hx (dom_translate hx hz) ?_⟩
  simp [xor11,xorDir,all _ hi,all _ hj]

end KnuthNet
