import KnuthConjecture.Network.SelectorPorts
import KnuthConjecture.Network.CubeSigns
import KnuthConjecture.Network.CubeVariation

set_option autoImplicit false

/-! # At most two occurrences of every primary -/

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch TableSearch.Variation KnuthEquality

variable {σ ρ : State145} {n : Net} {a : Nat → Nat} {q k : Nat}

theorem Equality.five_inputs (h : Equality σ n a) (ip : Below Sharp σ)
    (hd : σ.Fp.length = 5) (hm : σ.Re.length = 5) (hb : Balanced σ) :
    Symmetry σ n a := by
  obtain ⟨m,he,ha,hy⟩ := h.peel_small
  apply Symmetry.transfer _ h.fit.run he.fit.run h.reads he.reads ha
  apply Classical.byContradiction
  intro hn
  rcases hy with hy | ⟨hr,hl⟩
  · exact Bool.false_ne_true (Variation.critical.symm.trans (he.cube_searched ip hd hm hb hy hn))
  have hp := he.price
  rw [phi11,h.inst.noAux,hd,hm] at hp
  have := he.span.length
  have := he.external_rank hn
  have := he.fit.run.gates
  have := length_wide he.fit.run.wide
  unfold Net.price at hp
  by_cases hc : m.G.length ≤ 4
  · exact Bool.false_ne_true (four_touched.symm.trans (he.external_test hn hd hm hb hc (by omega)))
  exact Bool.false_ne_true (three_touched.symm.trans
    (he.external_test hn hd hm hb (by omega) (by omega)))

theorem Selector.impossible (h : Selector σ ρ n a q k) : False := by
  obtain ⟨m,t,f,p⟩ := h.project
  apply h.asym p
  have hp := h.big
  have hu := h.small
  have hk := h.index
  have := p.eq.read_count
  have := p.eq.span.length
  have he : phi11 ρ = 6 * (ρ.Fp.length : Int) - 2 * ρ.Re.length := by
    simp [phi11,h.clean.noAux]
  by_cases h4 : ρ.Fp.length = 4
  · exact p.eq.four_inputs h4 (by omega) h.balanced
  by_cases h6 : ρ.Fp.length = 6
  · exact p.eq.symmetry_four (by omega) (balanced_free p.eq.fit.inst h.balanced) (by omega)
  by_cases he' : ρ.Re.length = 5
  · exact p.eq.five_inputs (h.below.earlier h.rank).sharp (by omega) he' h.balanced
  obtain ⟨z,hs⟩ := h.solo
  exact p.eq.six_inputs (by omega) (by omega) h.balanced hs (h.projected_ports p (by omega))

theorem MainCase.degrees (h : MainCase σ n a) (hq : q ∈ n.X) : 1 ≤ n.d q ∧ n.d q ≤ 2 := by
  obtain ⟨m,hm,hp,hx,hd,_⟩ := h.pack
  rw [← hd _ hq]
  obtain ⟨pos,alt⟩ := hm.degree (hx.symm ▸ hq : q ∈ m.X)
  refine ⟨pos,alt.resolve_right ?_⟩
  rintro ⟨p,hp'⟩
  have bal := hp'.balanced hp
  obtain ⟨_,_,_,_,_,_,_,hh⟩ := hp'.pair hp false
  obtain ⟨_,_,_,hs⟩ := hh.selector hm.index hm.asymmetric (hm.ports bal)
  exact hs.impossible

#print axioms Equality.five_inputs
#print axioms Selector.impossible
#print axioms MainCase.degrees

end KnuthNet
