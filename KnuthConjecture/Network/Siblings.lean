import KnuthConjecture.Network.TableSearch

set_option autoImplicit false

/-! # Two private inputs of the same gate -/

namespace KnuthNet

open KnuthMatrix

def Siblings (G : Program) (o i j : Nat) : Prop :=
  (refs G o).count i = 1 ∧ (refs G o).count j = 1 ∧
    ∃ g ∈ G, (i = g.a ∧ j = g.b) ∨ (i = g.b ∧ j = g.a)

theorem Siblings.swap {G : Program} {o i j : Nat} (h : Siblings G o i j) :
    Siblings G o j i := by
  obtain ⟨hi,hj,g,hg,h⟩ := h
  exact ⟨hj,hi,g,hg,h.symm.imp And.symm And.symm⟩

end KnuthNet
