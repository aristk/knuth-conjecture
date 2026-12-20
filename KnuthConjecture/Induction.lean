import KnuthConjecture.LowerBounds
import KnuthConjecture.Network.Transfer

/-! # Reduction of the exact count to the equality case -/

set_option autoImplicit false

namespace KnuthConjecture

/-- The assertion includes the lower bound and a matching circuit. -/
def Conjecture : Prop := ∀ n r, Minimum n r (predicted n r)

theorem conjecture_iff : Conjecture ↔ KnuthEquality.Knuth := by
  constructor
  · intro h n hn r
    have e := complexity_eq_iff.mpr (h n r)
    rwa [complexity_eq_L (by omega), predicted_eq hn] at e
  · intro h n r
    exact minimum_iff.mpr (KnuthEquality.all_lengths h n r)

#print axioms conjecture_iff

/-- For n ≥ 7 it suffices to classify normalized circuits of exactly 3n − 6 gates. -/
theorem conjecture_iff_cube : Conjecture ↔ KnuthEquality.CubeStep :=
  conjecture_iff.trans KnuthEquality.knuth_iff_cube

#print axioms conjecture_iff_cube

theorem conjecture_of_network (h : KnuthNet.NetworkStep) : Conjecture :=
  conjecture_iff.mpr (KnuthNet.knuth_of_network h)

#print axioms conjecture_of_network

end KnuthConjecture
