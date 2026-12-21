import KnuthConjecture.Network.PaidIndex

set_option autoImplicit false

/-! # A zero group on a paid restriction

If this group is free, at each point choose its phase so that the
paid input has value zero. When it is dependent the refund of six
units applies instead.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n m : Net} {a : Nat → Nat} {q i j : Nat}
  {l : Sig} {z : Bits}

theorem Grant.sample_zero_map (h : Grant τ m l) (sep : Separates τ.Dom m)
    (hr : i ∉ τ.Re)
    (hu : ∀ t ∈ m.X, Same τ.Dom (m.port t) (coord i) → Same τ.Dom (m.port t) l)
    (hz : Shift τ z) (he : z i = true) (hf : ∀ j ∈ τ.S, j ≠ i → z j = false) :
    ∃ f : Bits → Bits, (∀ x, τ.Dom x → τ.Dom (f x)) ∧ Fit τ {m with v := m.v ∘ f} ∧
      (∀ u, Same τ.Dom (m.port u) l → Fixed τ.Dom (m.port u ∘ f)) ∧
      ∃ t ∈ m.X, Fixed τ.Dom (m.port t ∘ f) := by
  have choice (t) (ht : t ∈ m.X) :
      Same τ.Dom (m.port t) l ∨
      Atom τ (m.port t) ∧ ∀ x, τ.Dom x → m.v x t = m.v (xorDir x z) t := by
    rcases h.inputs t ht with ha | hs
    · rcases atom_iff.mp ha with hab | ⟨j,hj,hv⟩
      · exact .inr ⟨ha,fun x hx => hab.eq hx (dom_translate hx hz)⟩
      by_cases e : j = i
      · exact .inl (hu t ht (e ▸ hv))
      exact .inr ⟨ha,fun x hx => hv.agree hx (dom_translate hx hz)
        (by simp [coord,xorDir,hf _ hj e])⟩
    exact .inl hs
  obtain ⟨t,ht,htl,hv⟩ : ∃ t ∈ m.X, Same τ.Dom (m.port t) l ∧
      m.v τ.x0 t ≠ m.v (xorDir τ.x0 z) t := by
    apply Classical.byContradiction
    intro hn
    have eq := sep _ (base τ) _ (dom_translate (base τ) hz) (by
      intro t ht
      rcases choice t ht with hs | ⟨_,hs⟩
      · exact Classical.byContradiction fun e => hn ⟨t,ht,hs,e⟩
      exact hs _ (base τ))
    have := congrFun eq i
    simp [xorDir,he] at this
  have hl : l z = true := by
    apply Classical.byContradiction
    intro e
    exact hv (htl.agree (base τ) (dom_translate (base τ) hz) (by rw [h.linear.map_xor,Bool.eq_false_iff.mpr e,Bool.xor_false]))
  let f (x : Bits) := if l x then xorDir x z else x
  have dom (x) (hx : τ.Dom x) : τ.Dom (f x) := by
    unfold f;split
    · exact dom_translate hx hz
    exact hx
  have eq (x) (hx : τ.Dom x) : target τ x = target τ (f x) := by
    have same : τ.Re.map (term τ (f x)) = τ.Re.map (term τ x) := by
      apply List.map_congr_left
      intro j hj
      have hh := hf j (h.inst.pre.realSub _ hj) (fun e => hr (e ▸ hj))
      unfold f
      split <;> simp [term,signBit,xorDir,hh]
    rw [Bool.eq_iff_iff,target_iff h.inst,target_iff h.inst,same]
  let k := {m with v := m.v ∘ f}
  have fixed (u) (hs : Same τ.Dom (m.port u) l) : Fixed τ.Dom (k.port u) := by
    apply (hs.sample dom).fixed
    refine ⟨false,fun x _ => ?_⟩
    cases ex : l x <;> simp [f,ex,h.linear.map_xor,hl]
  refine ⟨f,dom,⟨h.inst,h.run.sample f dom eq,?_⟩,fixed,t,ht,fixed t htl⟩
  intro u hu'
  rcases choice u hu' with hs | ⟨ha,hv'⟩
  · exact atom_iff.mpr (.inl (fixed _ hs))
  apply Same.atom _ ha
  apply Same.of_eq
  intro x hx
  change m.v (f x) u = m.v x u
  unfold f;split
  · exact (hv' _ hx).symm
  rfl

theorem Grant.sample_zero (h : Grant τ m l) (sep : Separates τ.Dom m)
    (hr : i ∉ τ.Re)
    (hu : ∀ t ∈ m.X, Same τ.Dom (m.port t) (coord i) → Same τ.Dom (m.port t) l)
    (hz : Shift τ z) (he : z i = true) (hf : ∀ j ∈ τ.S, j ≠ i → z j = false) :
    ∃ k, Fit τ k ∧ k.price = m.price ∧ ∃ t ∈ k.X, Fixed τ.Dom (k.port t) := by
  obtain ⟨_,_,hk,_,ht⟩ := h.sample_zero_map sep hr hu hz he hf
  exact ⟨_,hk,rfl,ht⟩

namespace Extra

variable (h : Extra σ n a q l)
include h

theorem zero (ht : Grant τ m l) (sep : Separates τ.Dom m)
    (hp : 14 ≤ phi11 τ) (hd : τ.Fp.length < σ.Fp.length)
    (he : (m.price : Int) + 7 ≤ phi11 τ) (hi : i ∈ τ.S) (hr : i ∉ τ.Re) :
    ∃ t ∈ m.X, Same τ.Dom (m.port t) (coord i) ∧ ¬Same τ.Dom (m.port t) l := by
  apply Classical.byContradiction
  intro hn
  have hu (t) (hm : t ∈ m.X) (hs : Same τ.Dom (m.port t) (coord i)) :=
    Classical.byContradiction (fun e => hn ⟨t,hm,hs,e⟩)
  by_cases hx : ∃ z, Shift τ z ∧ z i = true ∧ ∀ j ∈ τ.S, j ≠ i → z j = false
  · obtain ⟨z,hz,hz',hf⟩ := hx
    obtain ⟨k,hk,hprice,t,hm,hfix⟩ := ht.sample_zero sep hr hu hz hz' hf
    have ho := hk.opt_of_low (varies_large ht.inst (by omega)) (fun k' hk' => by
      have := h.below.bound hk' (ht.inst.accepts (by omega)) (by omega) hd
      omega)
    exact ho.nonconstant (varies_large ht.inst (by omega)) _ hm hfix
  obtain ⟨ρ,hρ,hrank,_,_,_,_,hc⟩ := ht.refund hi hr hu hx
  have := h.earlier.paid_bound hρ (hρ.inst.accepts (by omega)) (by omega) (by omega)
  omega

theorem separates : Separates σ.Dom n := by
  intro x hx y hy he
  have hz := difference_direction hx hy
  have fixed (i) (hi : i ∈ n.X) (u) (hu : σ.Dom u) : n.v u i = n.v (xorDir u (xorDir x y)) i := by
    obtain ⟨f,hf,hs⟩ := h.grant.affine i (List.mem_append_left _ hi)
    have h0 : f (xorDir x y) = false := by
      rw [hf.map_xor,hs.symm.agree hx hy (he _ hi),Bool.xor_self]
    exact hs.agree hu (dom_translate hu hz) (by rw [hf.map_xor,h0,Bool.xor_false])
  have per (u) (hu : σ.Dom u) :=
    h.opt.run.agree hu (dom_translate hu hz) (fun i hi => fixed i hi u hu)
  by_cases hz' : xorDir x y = fun _ => false
  · exact funext fun i => bxor_false145 (congrFun hz' i)
  obtain ⟨_,ht⟩ := period_all h.inst (by have := h.index; omega) hz hz' per
  obtain ⟨t,hm⟩ := h.nonempty
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  have eq : x (a j) = y (a j) := (h.reads _ hj).2.symm.agree hx hy (he _ (List.mem_of_mem_erase hj))
  have := ht _ (h.primary hj)
  simp [xorDir,eq] at this

#print axioms zero
#print axioms separates

end Extra
end KnuthNet
