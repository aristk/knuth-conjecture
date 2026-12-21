import KnuthConjecture.Network.EightComplement
import KnuthConjecture.Network.Obstruction

set_option autoImplicit false

/-! # The complement conclusion of the symmetry step, including small ranks -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat}

theorem Equality.obstructed (h : Equality σ n a) (ih : Below RankClaims σ)
    (hb : Balanced σ) (hn : ¬LA n) : Obstructed σ n a := by
  refine ⟨h,ih,hb,?_⟩
  have ht := balanced_free h.fit.inst hb
  have hk := h.index
  have big := h.large
  have hv := h.price
  have hf := h.span.length
  have hm := h.read_count
  have val := phi_even11 σ
  have pe : phi11 σ = 6 * (σ.Fp.length : Int) - 2 * σ.Re.length := by
    simp [phi11,h.inst.noAux]
  by_cases three : σ.Re.length + 3 = 2 * σ.Fp.length
  · by_cases eq : phi11 σ = 16
    · exact ((seven_equality h.inst (by omega) (by omega) h.fit (by omega)).1 ht).elim
    have := strict_three h.inst (ih.current_lower h.inst) ih.lower (by omega) three (fun _ hm => isolated_of_free ht hm) n h.fit
    omega
  by_cases high : 22 ≤ phi11 σ
  · left
    refine ⟨high,?_⟩
    by_cases four : σ.Re.length + 4 = 2 * σ.Fp.length
    · exact (hn (h.la_four (by omega) ht four)).elim
    omega
  right
  apply Classical.byContradiction
  intro no
  apply hn
  by_cases same : σ.Re.length = σ.Fp.length
  · have sym : Symmetry σ n a := by
      by_cases four : σ.Fp.length = 4
      · exact h.four_inputs four (by omega) hb
      exact h.five_inputs ih.sharp (by omega) (by omega) hb
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil n.X (by intro e; rw [e,List.length_nil] at hf; omega)
    obtain ⟨z,hz⟩ := h.independent_solo same hq
    exact ((sym.classify h.fit.run h.reads h.inst hk).resolve_left (hz.no_anti h.inst big)).2
  obtain ⟨m,he,hy,hc,_⟩ := h.expose_small (by unfold Net.surplus; unfold Net.price at hv; omega)
  by_cases six : σ.Fp.length = 6
  · have hh : Fourth σ m a := ⟨he,by omega,by omega,ht,hy⟩
    exact h.transfer_la hb he hc (hh.complement hb)
  have hd : σ.Fp.length = 5 := by omega
  have hm' : σ.Re.length = 6 := by omega
  exact h.transfer_la hb he hc (he.six_complement hd hm' hb
    (fun hs => no ⟨hd,hm',hs⟩) hy)

theorem Equality.labels_all (h : Equality σ n a) (ih : Below RankClaims σ)
    (st : SymmetryStep σ) (hb : Balanced σ) (hp : AndPorts n) : LA n := by
  apply Classical.byContradiction
  intro hn
  have ho := h.obstructed ih hb hn
  have hk := h.index
  rcases ho.range with ⟨hh,_⟩ | ⟨hd,hm,t,v,hv⟩
  · rcases (st hh ho.free _ _ h hp).classify h.fit.run h.reads h.inst hk with ha | ⟨_,hl⟩
    · have := ha.limit h.inst
      omega
    exact hn hl
  have sym := h.six_inputs hd hm hb hv hp
  exact hn ((sym.classify h.fit.run h.reads h.inst hk).resolve_left (hv.no_anti h.inst h.large)).2

#print axioms Equality.labels_all

end KnuthNet
