import KnuthConjecture.Network.TwoTranslations

set_option autoImplicit false

/-! # Symmetries on the two restrictions of a linked triangle

Each restriction leaves all ANDs except possibly the one fed by the
fixed primary. On their intersection the two lists of unchanged AND
arguments together cover the original program. -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ η ρ : State145} {n m k m' k' : Net} {a : Nat → Nat} {W : List Nat} {u q s i : Nat}
  {f f' : Wiring} {g : Box} {x z : Bits}

structure PartialReverse (τ : State145) (n : Net) (z : Bits) (q : Nat) : Prop
    extends Reverses τ z where
  gates : ∀ x, τ.Dom x → ∀ g ∈ n.G, g.conj = true → ¬g.reads q →
    n.v x g.a = n.v (xorDir x z) g.a ∧ n.v x g.b = n.v (xorDir x z) g.b

theorem Projected.unchanged (p : Projected τ n m k a q f) {w : Bits}
    (chain : Chain n.U n.G n.o) (diff : ∀ g ∈ n.G, g.a ≠ g.b) (hw : Labels m w)
    (hz : Shift τ z)
    (inputs : ∀ x, τ.Dom x → ∀ i ∈ m.X, xor (m.v x i) (m.v (xorDir x z) i) = w i)
    (x) (hx : τ.Dom x) (g) (hg : g ∈ n.G) (hc : g.conj = true) (hn : ¬g.reads q) :
    n.v x g.a = n.v (xorDir x z) g.a ∧ n.v x g.b = n.v (xorDir x z) g.b := by
  have hh := hw.diff p.trace.run hx (dom_translate hx hz) (inputs x hx)
  obtain ⟨r,t,ar,bt,hm⟩ := p.trace.image chain diff p.zero hg hn
  obtain ⟨ea,eb⟩ := (hw.gates _ hm).2 hc
  obtain ⟨ra,rb⟩ := box_refs hm m.o
  obtain ⟨ha,hb⟩ := box_refs hg n.o
  have eq (i j) (hi : i ∈ refs n.G n.o) (hj : j ∈ refs m.G m.o)
      (he : f i = some j) (ew : w j = false) : n.v x i = n.v (xorDir x z) i := by
    have hf := p.trace.faithful _ (chain.cover _ hi)
    rw [he] at hf
    have e := bxor_false145 ((hh _ (p.trace.run.chain.cover _ hj)).trans ew)
    rw [p.trace.val] at e
    exact hf.agree hx (dom_translate hx hz) e
  exact ⟨eq _ _ ha ra ar ea,eq _ _ hb rb bt eb⟩

namespace ReadTriangle

variable (h : ReadTriangle σ n a W u q s)
include h

theorem reverse (hs : Merged σ τ W u (a q) (a s))
    (he : Outside σ ρ W u (a q) (a s)) (p : Projected τ n m k a q f)
    (hy : Symmetry τ k a) (ha : AndInput n s) :
    ∃ z, PartialReverse τ n z q ∧ z (a s) = false := by
  obtain ⟨z,hz,ne,w,hw,read⟩ := p.symmetry hy
  have diff := h.opt.different (nonconstant h.inst (by have := h.big; omega))
  have inputs (x) (hx : τ.Dom x) (i) (hi : i ∈ m.X) :
      xor (m.v x i) (m.v (xorDir x z) i) = w i := by
    rw [p.trace.val,read _ hi]
    exact h.reads.delta (hs.cut.shift.mp hz).1 (hs.cut.sub _ hx) _
      (mem_omit.mp (p.trace.inputs ▸ hi)).1
  have no := p.unchanged h.fit.run.chain diff hw hz inputs
  have fixed : z (a s) = false := by
    obtain ⟨g,hg,hc,hr⟩ := ha
    obtain ⟨ea,eb⟩ := no _ (base τ) _ hg hc (fun e => h.no_joint hs he hg hc e hr)
    rw [← h.reads.delta (hs.cut.shift.mp hz).1 (hs.cut.sub _ (base τ)) _ h.right]
    rcases hr with rfl | rfl
    · exact (congrArg (fun b => xor b _) ea).trans (Bool.xor_self _)
    exact (congrArg (fun b => xor b _) eb).trans (Bool.xor_self _)
  have ans (x) (hx : τ.Dom x) := hw.result p.trace.run hx (dom_translate hx hz) (inputs x hx)
  have e : w m.o = true := by
    cases hv : w m.o
    · obtain ⟨_,flip⟩ := period_all hs.clean (by have := h.smaller_index hs; omega) hz ne
        (fun x hx => bxor_false145 ((ans x hx).trans hv))
      exact fixed.symm.trans (flip _ (hs.clean.normal.realSub _ (by rw [hs.real]; simp)))
    rfl
  exact ⟨z,⟨⟨hz,fun _ hx => (ans _ hx).trans e⟩,no⟩,fixed⟩

theorem dual (hs : Merged σ τ W u (a q) (a s)) (ht : Merged σ η W u (a s) (a q))
    (p : Projected τ n m k a q f) (r : Projected η n m' k' a s f')
    (hp : Symmetry τ k a) (hr : Symmetry η k' a) : HasDirect σ := by
  apply Classical.byContradiction
  intro hn
  have hd := h.big
  have hv := hs.price
  have hv' := ht.price
  have ha := p.eq.balanced_of_symmetry (by omega) (by have := h.smaller_index hs; omega) hp
  have hb := r.eq.balanced_of_symmetry (by omega) (by have := h.swap.smaller_index ht; omega) hr
  have pair := hs.pair ht ha hb
  obtain ⟨ρ,he⟩ := hs.outside (by omega) hn pair
  obtain ⟨ρ',he'⟩ := ht.outside (by omega) hn (ht.pair hs hb ha)
  obtain ⟨z,hz,ez⟩ := h.reverse hs he p hp (h.swap.and_of_symmetry ht he' hb r hr)
  obtain ⟨w,hw,ew⟩ := h.swap.reverse ht he' r hr (h.and_of_symmetry hs he ha p hp)
  have e : z = w := hz.toReverses.unique (hs.reverse ht pair hw.toReverses ew)
    hs.clean (by have := h.smaller_index hs; omega)
    (i := a s) (by rw [hs.real]; simp) (ez.trans (ht.cut.shift.mp hw.shift).2.symm)
  subst w
  obtain ⟨x,hx,hy⟩ := hs.common ht
  have hx' := hs.cut.sub _ hx
  have hz' := (hs.cut.shift.mp hz.shift).1
  apply hs.rel.not_free
  apply balanced_free h.fit.inst
  apply h.balanced_of_symmetry (by omega) (by have := h.index4; omega)
  refine ⟨z,hz',?_,_,h.fit.run.labels hx' (dom_translate hx' hz') ?_,h.reads.delta hz' hx'⟩
  · intro eq
    have hh := hz.answer _ hx
    rw [show xorDir x z = x by funext l; simp [xorDir,eq],Bool.xor_self] at hh
    contradiction
  intro g hg hc
  by_cases hq : g.reads q
  · exact hw.gates _ hy _ hg hc (h.no_joint hs he hg hc hq)
  exact hz.gates _ hx _ hg hc hq

theorem four (hp : 22 ≤ phi11 σ) (hk : σ.Re.length + 4 = 2 * σ.Fp.length)
    (ip : Below PortStep σ) : HasDirect σ := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨τ,hs⟩ := h.merge
  obtain ⟨η,ht⟩ := h.swap.merge
  obtain ⟨_,_,_,p⟩ := h.project hs
  obtain ⟨_,_,_,r⟩ := h.swap.project ht
  apply hn
  apply h.dual hs ht p r
  · apply p.eq.symmetry_four (by have := hs.price; omega) (h.free_after hs ip hn)
    rw [hs.real]
    rw [h.perm.length_eq] at hk
    have := hs.rank
    simp only [List.length_cons] at *
    omega
  apply r.eq.symmetry_four (by have := ht.price; omega) (h.swap.free_after ht ip hn)
  rw [ht.real]
  rw [h.perm.length_eq] at hk
  have := ht.rank
  simp only [List.length_cons] at *
  omega

end ReadTriangle

#print axioms ReadTriangle.dual
#print axioms ReadTriangle.four

end KnuthNet
