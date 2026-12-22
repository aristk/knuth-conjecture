import KnuthConjecture.Small.L4Canonical
import KnuthConjecture.Small.L4R4PrimaryTree

set_option autoImplicit false
namespace L4R4PrimaryExtraction
open L4Parity
open L4R4PrimaryTree
open L4Canonical

/-- A canonical circuit without an AND on two primaries has a branching
parity tree on at least three primaries. Proved in
`L4R4ConeANDResidualClosed.r4PrimaryExtraction40`. -/
def R4PrimaryExtraction40 (c : Circuit) : Prop :=
  Canonical40 c → NoInputAND c →
    ∃ T : SelectedPrimaryParityTree c, 3 ≤ T.leaves.length

/-- The arithmetic assembly needs the three-leaf degree bound only for the
    selected primary tree. This avoids quantifying over unrelated trees. -/
theorem noInputANDParity_of_selected_primary
    (c : Circuit)
    (hnoAnd : NoInputAND c)
    (T : SelectedPrimaryParityTree c)
    (hm : 3 ≤ T.leaves.length)
    (hp2 : NoInputAND_p_le_two c)
    (hthree : T.leaves.length = 3 → d1 c ≤ BX c)
    (hR9Lower : R9PortLower4 c)
    (hR9Upper : R9ParityUpper c) :
    L4Structural.NoInputANDParity c (q c) := by
  have hupper := hR9Upper T.tree.toParityTree
  have hx := xor_lower_bound_of_R9 c hR9Lower hupper
  exact
    ⟨T.leaves.length, p c, hm, hp2 hnoAnd, hx,
      fun hlen => q_ge_one_of_d1_le_BX c (hthree hlen)⟩

end L4R4PrimaryExtraction
