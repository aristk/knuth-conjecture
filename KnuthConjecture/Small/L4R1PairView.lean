import KnuthConjecture.Small.KnuthR1PairView

set_option autoImplicit false
namespace L4R1PairView

/-- The two-input restrictions at length four are the general pair view
with two spare coordinates. -/
noncomputable def MOD3PairViewData.of_computes
    (r : Nat)
    (_hr : r < 3)
    (c : Circuit)
    (hcomp :
      ∀ a : Nat → Bool,
        circuitOutput c a = MOD 3 r 4 a)
    {i j : Nat}
    (hi : i < 4)
    (hj : j < 4)
    (hij : i ≠ j) :
    MOD3PairViewData r c i j :=
  KnuthR1PairView.of_computes 4 r (by omega) c hcomp hi hj hij

end L4R1PairView
