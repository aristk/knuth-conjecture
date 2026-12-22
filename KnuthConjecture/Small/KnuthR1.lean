import KnuthConjecture.Small.KnuthMenuLemmas
import KnuthConjecture.Small.KnuthR1Branching

set_option autoImplicit false
namespace KnuthR1
open L4GraphReducedMinimal L4ActualGraphCounts

theorem g4_edge_identity (n r : Nat) (hn : 4 ≤ n) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r n) c) :
    c.length = 2 * n - 2 + BAActual c + QActual n c + qN n c :=
  actual_g4_edge_identity n c (by omega) hmin.wf
    (graphReduced_of_lengthMinimal hmin (KnuthMenuLemmas.MOD3_profile r n (by omega)))
    (r1_degree_one_branching n r hn c hmin)

theorem size_lower_bound (n r : Nat) (hn : 4 ≤ n) (c : Circuit)
    (hwf : WFFrom 0 c) (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x) :
    2 * n - 2 ≤ c.length := by
  obtain ⟨d, hmin, hd⟩ := L4R1Complete.exists_lengthMinimalFor_of_witness _ c hwf hcomp
  have := g4_edge_identity n r hn d hmin
  omega

theorem slack_identity (n r : Nat) (hn : 4 ≤ n) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r n) c) :
    BAActual c + QActual n c + qN n c = c.length - (2 * n - 2) := by
  have := g4_edge_identity n r hn c hmin
  omega

theorem five_slack_eq_one (r : Nat) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r 5) c) (hlen : c.length = 9) :
    BAActual c + QActual 5 c + qN 5 c = 1 := by
  have := slack_identity 5 r (by omega) c hmin
  omega

end KnuthR1
