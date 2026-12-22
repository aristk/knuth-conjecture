import KnuthConjecture.Small.InputWeight
import KnuthConjecture.Small.L4GraphReducedMinimal

set_option autoImplicit false
namespace KnuthMenuLemmas
open L4GraphReducedMinimal

theorem MOD3_profile (r n : Nat) (hn : 2 ≤ n) : GraphTargetProfile n (MOD 3 r n) :=
  { not_const := MOD3_not_const r n hn
    not_proj := MOD3_not_proj r n hn
    essential := fun i hi => MOD3_essential r n i hn hi
    ignores_above := by
      intro i hi x b
      unfold MOD
      rw [popcountBelow_upd_ge n i hi b x] }

end KnuthMenuLemmas

namespace L4MODGraphProfile
open L4ActualGraphCounts
open L4GraphReducedMinimal

theorem MOD3_4_graphTargetProfile
    (r : Nat) (_hr : r < 3) : GraphTargetProfile 4 (MOD 3 r 4) :=
  KnuthMenuLemmas.MOD3_profile r 4 (by omega)

theorem graphReduced_of_lengthMinimal_MOD3_4
    (r : Nat)
    (hr : r < 3)
    (c : Circuit)
    (hmin :
      LengthMinimalFor (MOD 3 r 4) c) :
    GraphReduced 4 c := by
  exact
    graphReduced_of_lengthMinimal
      hmin
      (MOD3_4_graphTargetProfile r hr)

theorem actual_g4_size_lower_bound_of_lengthMinimal_MOD3_4
    (r : Nat)
    (hr : r < 3)
    (c : Circuit)
    (hmin :
      LengthMinimalFor (MOD 3 r 4) c)
    (hq :
      L4Parity.d1 c ≤ L4Parity.BX c + 1) :
    6 ≤ c.length := by
  exact
    actual_g4_size_lower_bound_four
      c
      hmin.wf
      (graphReduced_of_lengthMinimal_MOD3_4
        r hr c hmin)
      hq

end L4MODGraphProfile
