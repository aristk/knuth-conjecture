import KnuthConjecture.Network.FanShift

set_option autoImplicit false

/-! # The triangle-free strict bound at index four -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {J : Program} {u v m w g k b x y : Box} {σ : State145} {n : Net} {a : Nat → Nat}

namespace Fan

variable (h : Fan σ n a u v m w J b)
include h

theorem coeff (hg : g ∈ J) :
    Cancels σ (mix (target σ) (n.port (pin n g))) ↔ bias σ % 3 = 0 := by
  obtain ⟨hu,he⟩ := h.reads _ (h.signal hg).1
  exact target_cancel_coord h.fit.inst h.freeList (real_of_mem h.inst hu) he

theorem output (hg : w.reads g.dst) (hk : w.reads k.dst) (hne : g.dst ≠ k.dst) :
    Op σ.Dom true (n.port g.dst) (n.port k.dst) (target σ) := by
  have hw := h.fit.run.sound _ h.mem.2.2.2
  unfold Box.ok at hw
  rw [h.outputGate,h.finish] at hw
  have he := hw.congr (Same.refl _ _) (Same.refl _ _) h.fit.run.result
  rcases hg with hg | hg <;> rcases hk with hk | hk
  · exact (hne (hg.trans hk.symm)).elim
  · rw [hg,hk];exact he
  · rw [hg,hk];exact he.swap
  exact (hne (hg.trans hk.symm)).elim

theorem twice (hg : FinalXor J b g) (hk : FinalXor J b k) (hne : g.dst ≠ k.dst)
    (hd : σ.Fp.length = 6 ∨ (b ∈ J ∧ ∃ x ∈ J, x.conj = true ∧ prev n g = x.dst)) : False := by
  have out := h.output (h.final hg) (h.final hk) hne
  obtain ⟨_,cg⟩ := h.toggle hg
  obtain ⟨_,ck⟩ := h.toggle hk
  have hb : bias σ % 3 = 0 := by
    obtain ⟨x,hx,hc⟩ := h.direct
    have hu := cg.rest _ hx (h.final_ne hg hx hc)
    have hv := ck.rest _ hx (h.final_ne hk hx hc)
    have eq := out.cancel (t := n.port (pin n x)) ((ck.changes.mix hv).cancel ck.shift)
      (((ck.other _ hg hne).mix (ck.changes.mix hv)).cancel ck.shift)
    exact (h.coeff hx).mp ((eq.1 ((cg.changes.mix hu).cancel cg.shift)).mpr (h.pin_cancel hx))
  rcases hd with hd | ⟨hb',x,hx,hc,hp⟩
  · have hm := h.index
    have ne := out.uniform (cg.changes.cancel cg.shift) (ck.changes.cancel ck.shift)
      ((cg.changes.mix (cg.other _ hk hne.symm)).cancel cg.shift)
    exact ne (target_cancel_eight h.fit.inst (by omega) hb)
  have he := ck.rest _ hg.1 hne
  have eq := out.cancel (t := n.port (pin n g)) ((ck.changes.mix he).cancel ck.shift)
    (((ck.other _ hg hne).mix (ck.changes.mix he)).cancel ck.shift)
  have hh := (eq.2 (h.pin_cancel hg.1)).mp ((h.coeff hg.1).mpr hb)
  have hs : Same σ.Dom (mix (n.port g.dst) (n.port (pin n g))) (n.port x.dst) := by
    have ht := (h.xorSignal hg).xor (Same.refl σ.Dom (n.port (pin n g)))
    apply ht.trans
    apply Same.of_eq
    intro i _
    rw [mix,hp,Bool.xor_comm (n.port (pin n g) i)]
    simp
  exact h.direct_bias hb' hx hc (hs.cancel.mp hh)

theorem once (hg : FinalXor J b g) (hk : k ∈ J) (hc : k.conj = true) (hr : w.reads k.dst)
    (hb : b ∈ J) (hx : x ∈ J) (hx' : x.conj = true) (hne : x.dst ≠ k.dst) : False := by
  have out := h.output hr (h.final hg) (h.final_ne hg hk hc)
  obtain ⟨_,cg⟩ := h.toggle hg
  have test (y) (hy : y ∈ J) (hc' : y.conj = true) :
      (bias σ % 3 = 0 ↔ Cancels σ (mix (n.port k.dst) (n.port (pin n y)))) := by
    have hu := cg.rest _ hy (h.final_ne hg hy hc')
    have eq := out.cancel (t := n.port (pin n y)) ((cg.changes.mix hu).cancel cg.shift)
      (((cg.direct _ hk hc).mix (cg.changes.mix hu)).cancel cg.shift)
    exact (h.coeff hy).symm.trans (eq.2 (h.pin_cancel hy))
  obtain ⟨_,cx⟩ := h.flip hx
  have fixed := (cx.rest k hk hne.symm).op (h.fixedBranch cx (h.off hx hx')) cx.shift
    (h.andSignal hk hc)
  have zero := (test x hx hx').mpr ((fixed.mix cx.one).cancel cx.shift)
  have hnon := (test k hk hc).mp zero
  have eq := (h.andSignal hk hc).cancel (t := n.port (pin n k))
    (by
      rw [show mix (n.port b.dst) (n.port (pin n k)) = mix (n.port (pin n k)) (n.port b.dst)
        from funext fun _ => Bool.xor_comm _ _]
      exact h.pin_branch hk hc)
    (by
      rw [show mix (n.port (pin n k)) (mix (n.port b.dst) (n.port (pin n k))) = n.port b.dst from
        funext fun i => by rw [mix,mix,Bool.xor_comm (n.port b.dst i)]; simp]
      exact h.branch_cancel hb)
  have he := (eq.2 (h.pin_cancel hk)).mp hnon
  apply not_cancel_const σ
  rwa [show mix (n.port (pin n k)) (n.port (pin n k)) = (fun _ => false)
    from funext fun i => Bool.xor_self _] at he

theorem impossible : False := by
  obtain ⟨g,k,hs⟩ := h.double
  rcases hs with ⟨hg,hk,hn,hd⟩ | ⟨hg,hk,hc,hr,hb,x,hx,hx',hne⟩
  · exact h.twice hg hk hn hd
  exact h.once hg hk hc hr hb hx hx' hne

end Fan

theorem Fourth.symmetry (h : Fourth σ n a) : Symmetry σ n a := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,_,_,_,_,ht⟩ := FourBad.shape ⟨h,hn⟩
  obtain ⟨_,hf⟩ := ht.fan
  exact hf.impossible

theorem Equality.balanced_of_symmetry (h : Equality σ n a) (hp : 16 < phi11 σ)
    (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length) (hs : Symmetry σ n a) : Balanced σ :=
  (hs.classify h.fit.run h.reads h.inst hk).elim (fun ha => ha.balanced h.inst hp) And.left

theorem Fourth.balanced (h : Fourth σ n a) : Balanced σ :=
  h.balanced_of_symmetry (by have := h.big; omega) (by have := h.index; omega) h.symmetry

/-- The gate surplus is at most three. Unfolding preserves the input
    signals of all AND gates, so their symmetry transfers back. -/
theorem Equality.symmetry_four (h : Equality σ n a) (hp : 20 ≤ phi11 σ)
    (ht : TriangleFree σ) (hk : σ.Re.length + 4 = 2 * σ.Fp.length) : Symmetry σ n a := by
  have hv := h.price
  have hl : n.surplus ≤ 3 := by
    have := h.span.length
    have := h.opt.run.surplus h.basic
    rw [phi11, h.inst.noAux] at hv
    omega
  obtain ⟨m,hm,hx,hy,hr,hc,hw,_,hg⟩ := h.fit.run.expose_and h.basic.normal
    (h.opt.no_pair (nonconstant h.inst (by omega)) h.basic.normal) (by
      have := h.fit.run.beta h.basic; unfold Net.surplus at hl; omega)
  have read : Reads σ m a := by
    intro q hq
    rw [hx] at hq
    rw [hw _ hq]
    exact h.reads _ hq
  have ho : Opt σ.Dom (target σ) (Input σ) m := by
    refine ⟨hm,⟨?_⟩,fun t ht hs => Nat.le_trans (Nat.le_of_eq hc) (h.opt.low t ht hs)⟩
    intro q hq
    exact ⟨_,⟨_,(read q hq).1,rfl⟩,(read q hq).2⟩
  have hn : Normal m.Y m.R m.P := by
    rw [hy,hr]
    exact ⟨by simp, by simp, by simp [Solvent], by simp⟩
  have H : Fourth σ m a := ⟨⟨h.inst,by omega,by omega,ho,⟨hn,ho.used,ho.live⟩,read,
    h.lowerIH,h.rankIH⟩,hp,hk,ht,hy⟩
  exact H.symmetry.transfer h.fit.run hm h.reads read hg

theorem Equality.balanced_four (h : Equality σ n a) (hp : 20 ≤ phi11 σ)
    (ht : TriangleFree σ) (hk : σ.Re.length + 4 = 2 * σ.Fp.length) : Balanced σ :=
  h.balanced_of_symmetry (by omega) (by omega) (h.symmetry_four hp ht hk)

theorem Equality.la_four (h : Equality σ n a) (hp : 20 < phi11 σ)
    (ht : TriangleFree σ) (hk : σ.Re.length + 4 = 2 * σ.Fp.length) : LA n := by
  rcases (h.symmetry_four (by omega) ht hk).classify h.fit.run h.reads h.inst (by omega) with
    ha | ⟨_,hl⟩
  · have := ha.limit h.inst
    omega
  exact hl

#print axioms Equality.symmetry_four
#print axioms Equality.la_four

theorem Equality.unbalanced_index (h : Equality σ n a) (hl : Lower σ)
    (hp : 20 ≤ phi11 σ) (ht : TriangleFree σ) (hu : ¬Balanced σ) :
    σ.Re.length + 5 ≤ 2 * σ.Fp.length := by
  have hv := h.price
  have := h.span.length
  have := h.opt.run.surplus h.basic
  have eq : phi11 σ = 6 * (σ.Fp.length : Int) - 2 * σ.Re.length := by
    rw [phi11, h.inst.noAux]; simp
  by_cases hk : σ.Re.length + 3 = 2 * σ.Fp.length
  · have := strict_three h.inst hl h.lowerIH (by omega) hk
      (fun _ hi => isolated_of_free ht hi) n h.fit
    omega
  have hn := mt (h.balanced_four hp ht) hu
  omega

#print axioms Equality.unbalanced_index

#print axioms Fourth.balanced

end KnuthNet
