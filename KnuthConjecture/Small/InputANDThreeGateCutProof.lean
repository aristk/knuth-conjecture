import KnuthConjecture.Small.L4InputANDXorConsumerAllTrueImpossible
import KnuthConjecture.Small.L4InputANDXorConsumerFalsePhaseCut

set_option autoImplicit false
open L4Canonical
open L4Structural
open L4ActualGraphCounts
open L4R3CascadeLength
open L4InputANDXorConsumerFrontier
open L4InputANDXorConsumerAllTrueImpossible
open L4InputANDXorConsumerFalsePhaseCut

/--
Exact structural cut theorem for the input-AND / XOR-consumer branch of a
canonical six-gate `MOD(3,0,4)` circuit.

The complete second-reader package is extracted once.  The two input
polarities of the direct AND are then split.

* If the left polarity is `false`, fix the left raw input to `false` and use
  its second XOR reader.
* If the left polarity is `true` and the right polarity is `false`, fix the
  right raw input to `false` and use its second XOR reader.
* If both polarities are `true`, the explicit all-TRUE branch is impossible.

The FALSE branches already include the internal/output-boundary split,
bypass-first handling, restriction transport, and exact
`(ΔA, ΔX) = (1, 2)` bookkeeping.
-/
theorem inputAndThreeGateCut_of_canonical40
    (c : Circuit)
    (hcan : L4Canonical.Canonical40 c)
    (hconsumer : L4Structural.HasInputANDXorConsumer c) :
    L4Structural.InputANDThreeGateCut c := by
  apply canonical40_false_phase_gives_cut_of_allTrue c hcan hconsumer
  intro p q i j ri rj cc aq ari arj hpq hq hi hj hij hfnTrue hL hR hqfn hqread
    hri hrip hriq hriFn hriRead hrj hrjp hrjq hrjFn hrjRead
  exact canonical40_explicit_all_true_impossible
    c hcan hpq hq hi hj hij hfnTrue hL hR hqfn hqread
    hri hrip hriq hriFn hriRead hrj hrjp hrjq hrjFn hrjRead
