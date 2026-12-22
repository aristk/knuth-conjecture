import KnuthConjecture.Network.SevenInner
import KnuthConjecture.Network.SevenOuter
import KnuthConjecture.Network.SevenShort

set_option autoImplicit false

/-! # The five-gate criterion for seven signs -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

/-- The extra signs must be signed products on disjoint pairs, with zero residual bias. -/
theorem Problem.split {k : Int} {P R : Extra} {L : List Nat}
    (h : Problem k L P R) (moves : Moves (answer k L P R) (L.map coord)) : Split k L P R := by
  rcases h.reduce moves with left|right|⟨p,q,e,bad,cheap⟩
  · exact h.separate left
  · exact (h.swap.separate right).swap
  cases r : q.u
  · exact (bad.outer r cheap).elim
  exact (bad.inner r cheap).elim

#print axioms Problem.split

end KnuthNet.Seven
