import KnuthConjecture.Network.EvenPairs

set_option autoImplicit false

/-! # A repeated paired conjunction requires a second reader on the same pair -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}


namespace SplitFeed
variable (h : SplitFeed σ τ n m k a q g p b f u i j t A x y B)
include h

theorem read_left : g.reads i := by
  obtain ⟨C,hc,eq,cc,cq,ci⟩ := h.together
  have ne : g ≠ C := by
    intro e
    have := h.xi
    rw [← eq,← e,h.fix] at this
    contradiction
  have no := (Net.two_uses h.gate h.arg hc cq ne (List.mem_append_left _ h.prim.input)
    (Nat.le_of_eq h.twice)).1
  have absent := h.entry.resolve_right (by
    rintro ⟨L,hl,el⟩;exact no (List.mem_flatten.mpr ⟨_,hl,el.mem_iff.mpr (by simp)⟩))
  have di := ((h.toObstructed.same_degree hc cc h.prim.input h.old_left h.qi cq ci).resolve_left
    (by intro hh;have := h.twice;omega)).2
  apply Classical.byContradiction
  intro ngi
  have sole : Sole n.G n.o i C := by
    refine ⟨h.out h.ident,?_⟩
    intro J hj ji
    rcases h.reader hj ji h.ident with e | e | hs | he
    · exact (ngi (e ▸ ji)).elim
    · exact (h.distinct e.2.symm).elim
    · exact h.fit.run.chain.same_box hj hc
        ((h.unique_start h.triangle.left h.triangle.left (.inl hs) h.start).2.trans eq.symm)
    exact (h.ij (h.unique_end he h.finish).1).elim
  obtain ⟨_,_,_,ha⟩ := h.toObstructed.block h.old_left hc cc ci
  obtain ⟨_,_,_,rep⟩ := ha.repeat di
  obtain ⟨_,_,_,_,_,_,_,sp⟩ := rep.some_splice
  obtain ⟨L,hl,_,_,_,el,_⟩ := sp.reaches sole
  exact absent (List.mem_flatten.mpr ⟨_,hl,el.mem_iff.mpr (by simp)⟩)

theorem duplicate :
    ∃ C, PairedAt n C q i ∧ PairedAt n g q i ∧ C ≠ g := by
  obtain ⟨C,hc,eq,cc,cq,ci⟩ := h.together
  refine ⟨_,⟨hc,cc,h.prim.input,h.old_left,h.qi,cq,ci⟩,
    ⟨h.gate,h.conj,h.prim.input,h.old_left,h.qi,h.arg,h.read_left⟩,?_⟩
  intro e
  have := h.xi
  rw [← eq,e,h.fix] at this
  contradiction

end SplitFeed

end KnuthNet
