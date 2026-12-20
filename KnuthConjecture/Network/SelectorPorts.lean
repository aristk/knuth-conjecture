import KnuthConjecture.Network.SelectorBlock
import KnuthConjecture.Network.SoloAnd

set_option autoImplicit false

/-! # Restoring the primary condition after removing the selector -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ ρ : State145} {n m t : Net} {a : Nat → Nat} {q k i : Nat} {f : Wiring}

namespace Selector

variable (h : Selector σ ρ n a q k) (p : Projected ρ n m t a k f)
include h p

theorem no_contact (hi : i ∈ t.X) (he : AndInput t i) (ne : i ≠ q) :
    ¬Contact n k i := by
  obtain ⟨hi',ni⟩ := p.primary hi
  rintro (⟨_,hr,_,hk,_⟩ | ⟨g,hg,gk,gi⟩)
  · exact h.external (List.mem_flatten.mpr ⟨_,hr,hk⟩)
  have so := (Net.private_reader h.aux h.once hg gk).2
  obtain ⟨b,hb,hc,br⟩ := he
  rw [p.gates,p.trace.prog] at hb
  obtain ⟨v,hv,eq⟩ := List.mem_filterMap.mp hb
  obtain ⟨ex,ey,_,ec⟩ := Box.of_image eq
  have andv := ec.trans hc
  have only (w) (hw : w ∈ refs n.G n.o) (ew : f w = some i) : w = i ∨ w = g.dst := by
    rcases List.mem_append.mp (h.run.chain.cover _ hw) with hu | hu
    · left
      rcases p.trace.origin i (p.inputs ▸ hi) _ hu ew with r | ⟨r,hr,len,_⟩
      · exact r
      exact (h.external (List.mem_flatten.mpr ⟨_,hr,((single_width h.basic _ _ hr).2 len).2⟩)).elim
    obtain ⟨x,hx,rfl⟩ := mem_ids.mp hu
    by_cases hr : x.reads k
    · exact .inr (congrArg Box.dst (so.only x hx hr))
    obtain ⟨a,b,ha,hb,_⟩ := p.trace.image h.run.chain h.diff p.zero hx hr
    have hh := p.trace.action _ hx
    simp [Box.step,ha,hb,ew] at hh
    exact .inl hh.symm
  have alt : v.reads i ∨ v.reads g.dst := by
    obtain ⟨ha,hb⟩ := box_refs hv n.o
    rcases br with ha' | hb'
    · exact (only _ ha (ha'.symm ▸ ex)).imp (fun e => .inl e.symm) (fun e => .inl e.symm)
    exact (only _ hb (hb'.symm ▸ ey)).imp (fun e => .inr e.symm) (fun e => .inr e.symm)
  rcases alt with hv' | hv'
  · have one := (h.and_ports _ hv andv _ hi' hv').1
    have eq := (Net.private_reader hi' one hv hv').2.only _ hg gi
    exact h.linear ⟨_,hv,andv,eq ▸ gk⟩
  exact h.block hi' ni.symm ne hg gk gi hv andv hv'

theorem projected_ports (hq : 18 ≤ phi11 ρ) : AndPorts t := by
  apply p.keep_ports h.run.chain h.basic h.diff h.and_ports
  intro i hi he
  by_cases ne : i = q
  · subst i
    obtain ⟨_,hs⟩ := h.solo
    exact (p.eq.solo_no_and (h.below.earlier h.rank).sharp hq h.index h.balanced hi hs he).elim
  exact h.no_contact p hi he ne

end Selector

theorem Selector.small (h : Selector σ ρ n a q k) : phi11 ρ ≤ 20 := by
  apply Int.le_of_not_gt
  intro hp
  obtain ⟨m,t,f,p⟩ := h.project
  have hh := phi_even11 ρ
  exact h.asym p (h.below.symmetry ρ h.clean h.rank (by omega)
    (balanced_free p.eq.fit.inst h.balanced) _ _ p.eq (h.projected_ports p (by omega)))

#print axioms Selector.small

end KnuthNet
