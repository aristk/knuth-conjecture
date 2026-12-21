import KnuthConjecture.Network.SplitMajority

set_option autoImplicit false

/-! # An untransmitted argument forces a comparison on the other side -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e l s : Nat} {C E : Box}

theorem Box.receives.name (h : g.receives f i) : ∃ c, g.reads c ∧ f c = some i := by
  rcases h with e | e
  · exact ⟨_,.inl rfl,e⟩
  exact ⟨_,.inr rfl,e⟩

namespace Splice
variable (h : Splice σ τ n m k a q g p b f u i j t A x y)
include h

theorem leading (hl : g.reads l) (el : f l = some i) (ne : l ≠ i) :
    StartFeed n f q i l := by
  apply (h.source (h.fit.run.chain.cover _ (hl.refs h.gate _)) el ne).resolve_right
  intro end'
  obtain ⟨C,hc,rfl,cg,_⟩ := end'.gate
  exact h.fit.run.chain.no_cycle h.gate hc cg hl

theorem starts (ey : y = j) : StartFeed n f q i x := by
  have ne := h.one.resolve_right (fun ne => ne ey)
  apply (h.source_left ne).resolve_right
  intro end'
  obtain ⟨l,hl,el⟩ := (h.swap.direct ey).name
  by_cases e : l = i
  · subst l
    obtain ⟨C,hc,xc,cg,l,cl,_,fl⟩ := end'.arg h.fix
    have ne := h.opt.no_shared h.gate hc hl (Nat.le_of_eq h.single) cg
    have nl : l ≠ i := fun e => ne (e ▸ cl)
    rcases h.source (h.fit.run.chain.cover _ (cl.refs hc _)) fl nl with hs | he
    · exact h.direct_out hs ey (end'.absorb _)
    exact h.fit.run.chain.no_self hc (((h.unique_end he end').2.trans xc.symm) ▸ cl)
  exact h.direct_out (h.leading hl el e) ey (end'.absorb _)

theorem direct_partner (ey : y = j) (no : ¬ThreeDirect n) : g.reads x := by
  obtain ⟨l,hl,el⟩ := (h.swap.direct ey).name
  by_cases e : l = i
  · subst l
    exact (no ⟨q,h.prim.input,i,h.old_left,j,h.swap.old_left,h.qi,h.swap.qi,h.ij,
      ⟨_,h.gate,h.conj,h.arg⟩,⟨_,h.gate,h.conj,hl⟩,⟨_,h.before,h.original,ey ▸ h.ty⟩⟩).elim
  exact (h.unique_start h.triangle.left h.triangle.left (h.leading hl el e) (h.starts ey)).2 ▸ hl

theorem direct_mixer (ey : y = j) : Mixer n q i x := by
  rcases h.starts ey with hs | hs
  · obtain ⟨C,hc,cx,cq,l,cl,_,el⟩ := hs.arg h.mark
    have eq : l = i := by
      apply Classical.byContradiction
      intro ne
      rcases h.source (h.fit.run.chain.cover _ (cl.refs hc _)) el ne with ht | he
      · exact h.fit.run.chain.no_self hc
          (((h.unique_start h.triangle.left h.triangle.left ht (h.starts ey)).2.trans cx.symm) ▸ cl)
      exact h.direct_out (h.starts ey) ey (he.absorb _)
    exact .inl ⟨_,hc,cx,cq,eq ▸ cl⟩
  exact .inr hs

theorem sole_right (ey : y = j) : Sole n.G n.o j t := by
  refine ⟨h.swap.out h.swap.ident,fun C hc cj => ?_⟩
  rcases h.swap.reader hc cj h.swap.ident with e | e | hs | he
  · subst C
    have hold := h.swap.ident
    have hj : g.receives f j := cj.elim (fun a => .inl (a ▸ hold)) (fun a => .inr (a ▸ hold))
    exact (h.ij (Box.receives.eq h.arg h.mark (h.swap.direct ey) hj)).elim
  · exact e.1
  · exact (h.ij (h.unique_start h.triangle.left h.triangle.right (h.starts ey) (.inl hs)).1).elim
  exact (h.direct_out (h.starts ey) ey (he.absorb i).swap).elim

theorem only_left (ey : y = j) (hc : C ∈ n.G) (cq : C.reads q) (ne : C ≠ g) :
    C.dst = x := by
  have e := (h.second_use (h.starts ey)).2.1 C hc cq ne
  have nx : C.dst ≠ i := fun eq => h.fit.run.chain.sep (List.mem_append_left _ h.old_left)
    (mem_ids.mpr ⟨_,hc,eq⟩)
  rcases h.source (List.mem_append_right _ (mem_ids.mpr ⟨_,hc,rfl⟩)) e nx with hs | he
  · exact (h.unique_start h.triangle.left h.triangle.left hs (h.starts ey)).2
  exact (h.direct_out (h.starts ey) ey (he.absorb _)).elim

end Splice
end KnuthNet
