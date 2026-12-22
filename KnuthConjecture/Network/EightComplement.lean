import KnuthConjecture.Network.EightEnd
import KnuthConjecture.Network.SixComplement

set_option autoImplicit false

/-! # The complement labelling at index four and potential twenty -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat}

theorem Fourth.and_ports (h : Fourth σ n a) : AndPorts n := by
  intro g hg hc q hq hq'
  refine ⟨h.and_once hg hc hq hq',?_⟩
  intro j hj hj'
  apply Classical.byContradiction
  intro ne
  have ha := h.and_partner hg hc hq (j := j) (by
    rcases hq' with rfl | rfl <;> rcases hj' with rfl | rfl <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩ | exact (ne rfl).elim)
  exact h.chain.sep hj (List.mem_filter.mp ha).1

theorem Fourth.complement (h : Fourth σ n a) (hb : Balanced σ) : LA n := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,_,bad⟩ := Eight.partition h hb no
  exact bad.impossible

#print axioms Fourth.complement

end KnuthNet
