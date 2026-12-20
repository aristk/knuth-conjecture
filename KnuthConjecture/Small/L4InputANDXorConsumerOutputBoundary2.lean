import KnuthConjecture.Small.L4InputANDXorConsumerOutputBoundary

set_option autoImplicit false
namespace L4InputANDXorConsumerOutputBoundary2
open L4Canonical
open L4Structural
open L4R3CascadeLength
open L4R3RestrictionBridge
open L4InputANDXorConsumerForcedThird
open L4InputANDXorConsumerFrontier
open L4InputANDXorConsumerOutputBoundary
open L4GraphReducedMinimal
open L4R3Antichain

/-- Two distinct INTERNAL degenerate gates can be eliminated regardless of
which one is later.  This is only an order-normalizing wrapper around the
already certified descending-order eliminator. -/
theorem eliminate2_distinct_internal_length
    (c : Circuit) (hwf : WFFrom 0 c)
    (p r : Nat)
    (hp : p < c.length) (hr : r < c.length)
    (hpr : p ≠ r)
    (hpInternal : p + 1 < c.length)
    (hrInternal : r + 1 < c.length)
    (hdp : DegenAllX c p)
    (hdr : DegenAllX c r) :
    ∃ e : Circuit,
      WFFrom 0 e ∧
      (∀ x : Nat → Bool, circuitOutput e x = circuitOutput c x) ∧
      e.length + 2 = c.length := by
  by_cases h : p < r
  · exact L4InputANDXorConsumerProgress2.eliminate2_sorted_length
      c hwf r p hr h hrInternal hdr hdp
  · have hrp : r < p := by omega
    exact L4InputANDXorConsumerProgress2.eliminate2_sorted_length
      c hwf p r hp hrp hpInternal hdp hdr

end L4InputANDXorConsumerOutputBoundary2
