import KnuthConjecture.Small.L4R3RestrictionBridge

set_option autoImplicit false
namespace L4InputANDXorConsumerProgress
open L4Canonical
open L4Structural
open L4SixGateActualSlack
open L4R3CascadeLength
open L4R3RestrictionBridge
open L4R3Antichain
open L4R3ReplaceGateAt
open L4R3EliminationAdapter

/-- An input-AND with an XOR consumer has exactly that one direct consumer
in a canonical counterexample.  In particular the AND cannot fan out to a
third gate to supply the missing third deletion. -/
theorem canonical40_inputAnd_xor_consumer_unique
    (c : Circuit)
    (hcan : L4Canonical.Canonical40 c)
    (hconsumer : L4Structural.HasInputANDXorConsumer c) :
    ∃ p q : Nat, ∃ a b cc aq : Bool, ∃ i j : Nat,
      p < q ∧ q < c.length ∧
      (c.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc ∧
      (c.getD p GATE_DEFAULT).lhs = Wire.inp i ∧
      (c.getD p GATE_DEFAULT).rhs = Wire.inp j ∧
      (c.getD q GATE_DEFAULT).fn = GateFn.xorLike aq ∧
      ReadsGateAt c q p ∧
      gateOutDeg c p = 1 ∧
      (∀ s : Nat, s < c.length → ReadsGateAt c s p → s = q) := by
  obtain ⟨p, hp, a, b, cc, i, j, hfn, hL, hR,
      q, hq, aq, hread, hqfn⟩ := hconsumer
  have hfnD :
      (c.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc := by
    rw [getD_eq_get_of_lt c p hp GATE_DEFAULT]
    exact hfn
  have hLD : (c.getD p GATE_DEFAULT).lhs = Wire.inp i := by
    rw [getD_eq_get_of_lt c p hp GATE_DEFAULT]
    exact hL
  have hRD : (c.getD p GATE_DEFAULT).rhs = Wire.inp j := by
    rw [getD_eq_get_of_lt c p hp GATE_DEFAULT]
    exact hR
  have hqfnD :
      (c.getD q GATE_DEFAULT).fn = GateFn.xorLike aq := by
    rw [getD_eq_get_of_lt c q hq GATE_DEFAULT]
    exact hqfn
  have hrefs : refsGateB (c.getD q GATE_DEFAULT) p = true := by
    rw [getD_eq_get_of_lt c q hq GATE_DEFAULT]
    exact hread
  have hqreads : ReadsGateAt c q p :=
    (refsGateB_true_iff_reads (c.getD q GATE_DEFAULT) p).1 hrefs
  have hlocal := WFFrom_getD_local 0 c hcan.1.1 q hq
  have hpq : p < q := by
    rcases hqreads with hl | hr
    · have h := hlocal.1
      rw [hl] at h
      simpa [wireRefOk] using h
    · have h := hlocal.2
      rw [hr] at h
      simpa [wireRefOk] using h
  have hpInternal : p + 1 < c.length := by omega
  have hdeg : gateOutDeg c p = 1 :=
    canonical40_internal_and_outDeg_eq_one
      c hcan hpInternal hfnD
  obtain ⟨u, hu, _huread, hunique⟩ :=
    exists_unique_gate_consumer_of_outDeg_one c hdeg
  have hqu : q = u := hunique q hq hqreads
  refine ⟨p, q, a, b, cc, aq, i, j,
    hpq, hq, hfnD, hLD, hRD, hqfnD, hqreads, hdeg, ?_⟩
  intro s hs hsread
  calc
    s = u := hunique s hs hsread
    _ = q := hqu.symm

end L4InputANDXorConsumerProgress
