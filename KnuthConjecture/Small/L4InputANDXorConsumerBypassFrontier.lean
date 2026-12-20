import KnuthConjecture.Small.L4InputANDXorConsumerOutputBoundary2

set_option autoImplicit false
namespace L4InputANDXorConsumerBypassFrontier
open L4Canonical
open L4Structural
open L4R3CascadeLength
open L4R3RestrictionBridge
open L4R3Antichain

/-- In the remaining all-TRUE/output-consumer configuration, fixing the
blocking input to TRUE simultaneously makes the direct AND, its output XOR
consumer, and any distinct second raw-input reader degenerate.  Moreover the
AND and the second reader are internal while the consumer remains the output.

This theorem performs NO deletion; it is the exact precondition package for a
bypass-first proof. -/
theorem all_true_output_consumer_three_degenerate_before_bypass
    (c : Circuit)
    (hcan : Canonical40 c)
    {t p q r : Nat}
    (_ht : t < 4)
    (hblock : BlockedDirectAndAt c t p true)
    (hpq : p < q)
    (hq : q < c.length)
    (hqOut : q + 1 = c.length)
    (hreadQ : ReadsGateAt c q p)
    (hr : r < c.length)
    (hrq : r ≠ q)
    (hreadR :
      (c.getD r GATE_DEFAULT).lhs = .inp t ∨
      (c.getD r GATE_DEFAULT).rhs = .inp t) :
    let fixed := fixInput t true c
    WFFrom 0 fixed ∧
    fixed.length = c.length ∧
    p + 1 < fixed.length ∧
    r + 1 < fixed.length ∧
    q + 1 = fixed.length ∧
    DegenAllX fixed p ∧
    DegenAllX fixed q ∧
    DegenAllX fixed r := by
  let fixed := fixInput t true c
  change WFFrom 0 fixed ∧
    fixed.length = c.length ∧
    p + 1 < fixed.length ∧
    r + 1 < fixed.length ∧
    q + 1 = fixed.length ∧
    DegenAllX fixed p ∧
    DegenAllX fixed q ∧
    DegenAllX fixed r
  have hwfFixed : WFFrom 0 fixed :=
    WFFrom_fixInput 0 t true c hcan.1.1
  have hlenFixed : fixed.length = c.length :=
    fixInput_length t true c

  have hp : p < c.length := by omega
  have hpInternal : p + 1 < c.length := by omega
  have hrInternal : r + 1 < c.length := by
    have hrNeOut : r + 1 ≠ c.length := by
      intro hlast
      have : r = q := by omega
      exact hrq this
    omega

  obtain ⟨out, hout⟩ :=
    blockedDirectAnd_constant_after_fix c hcan.1.1 hblock
  have hdegP : DegenAllX fixed p :=
    Or.inl ⟨out, hout⟩

  have hqFixed : q < fixed.length := by
    simpa [hlenFixed] using hq
  have hreadQFixed : ReadsGateAt fixed q p :=
    fixInput_preserves_gate_read c t true hq hreadQ
  have hreadQGet := hreadQFixed
  unfold ReadsGateAt at hreadQGet
  rw [L4ActualGraphCounts.getD_eq_get_of_lt fixed q hqFixed GATE_DEFAULT]
    at hreadQGet
  have hdegQ : DegenAllX fixed q :=
    cascade_degenAllX fixed hwfFixed p out hout
      q hqFixed hreadQGet

  have hreadRGet := hreadR
  rw [L4ActualGraphCounts.getD_eq_get_of_lt c r hr GATE_DEFAULT]
    at hreadRGet
  have hdegR : DegenAllX fixed r :=
    fixInput_degenAllX t true c hcan.1.1 r hr hreadRGet

  refine ⟨hwfFixed, hlenFixed, ?_, ?_, ?_, hdegP, hdegQ, hdegR⟩
  · simpa [hlenFixed] using hpInternal
  · simpa [hlenFixed] using hrInternal
  · simpa [hlenFixed] using hqOut

end L4InputANDXorConsumerBypassFrontier
