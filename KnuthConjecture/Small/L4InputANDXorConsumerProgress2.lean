import KnuthConjecture.Small.L4FormulaUnrollBridge
import KnuthConjecture.Small.L4InputANDXorConsumerProgress

set_option autoImplicit false
namespace L4InputANDXorConsumerProgress2
open L4Canonical
open L4Structural
open L4SixGateActualSlack
open L4R3CascadeLength
open L4R3RestrictionBridge
open L4FormulaUnrollBridge
open L4R3Antichain
open L4R3ReplaceGateAt
open L4R3EliminationAdapter

theorem canonical40_inputAnd_xor_consumer_normal_form
    (c : Circuit)
    (hcan : Canonical40 c)
    (hconsumer : HasInputANDXorConsumer c) :
    ∃ p q i j : Nat, ∃ a b cc aq : Bool, ∃ w : Wire,
      p < q ∧ q < c.length ∧
      i < 4 ∧ j < 4 ∧ i ≠ j ∧
      (c.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc ∧
      (c.getD p GATE_DEFAULT).lhs = .inp i ∧
      (c.getD p GATE_DEFAULT).rhs = .inp j ∧
      (c.getD q GATE_DEFAULT).fn = GateFn.xorLike aq ∧
      (((c.getD q GATE_DEFAULT).lhs = .gate p ∧
        (c.getD q GATE_DEFAULT).rhs = w) ∨
       ((c.getD q GATE_DEFAULT).rhs = .gate p ∧
        (c.getD q GATE_DEFAULT).lhs = w)) ∧
      Source4Before q w ∧ w ≠ .gate p ∧
      gateOutDeg c p = 1 ∧
      (∀ s : Nat, s < c.length → ReadsGateAt c s p → s = q) := by
  obtain ⟨p, q, a, b, cc, aq, i, j,
    hpq, hq, hfn, hL, hR, hqfn, hread, hdeg, hunique⟩ :=
      L4InputANDXorConsumerProgress.canonical40_inputAnd_xor_consumer_unique
        c hcan hconsumer
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have hp : p < c.length := by omega
  obtain ⟨hpL, hpR, hpNe⟩ :=
    graphReduced4_sources_valid_distinct c hcan.1.1 hred hp
  have hi : i < 4 := by
    rw [hL] at hpL
    cases hpL with
    | inp _ hi' => exact hi'
  have hj : j < 4 := by
    rw [hR] at hpR
    cases hpR with
    | inp _ hj' => exact hj'
  have hij : i ≠ j := by
    intro heq
    apply hpNe
    rw [hL, hR, heq]
  obtain ⟨hqL, hqR, hqNe⟩ :=
    graphReduced4_sources_valid_distinct c hcan.1.1 hred hq
  rcases hread with hreadL | hreadR
  · refine ⟨p, q, i, j, a, b, cc, aq,
        (c.getD q GATE_DEFAULT).rhs,
        hpq, hq, hi, hj, hij, hfn, hL, hR, hqfn,
        Or.inl ⟨hreadL, rfl⟩, hqR, ?_, hdeg, hunique⟩
    intro hsame
    apply hqNe
    rw [hreadL, hsame]
  · refine ⟨p, q, i, j, a, b, cc, aq,
        (c.getD q GATE_DEFAULT).lhs,
        hpq, hq, hi, hj, hij, hfn, hL, hR, hqfn,
        Or.inr ⟨hreadR, rfl⟩, hqL, ?_, hdeg, hunique⟩
    intro hsame
    apply hqNe
    rw [hreadR, hsame]

theorem eliminate2_sorted_length
    (c : Circuit) (hwf : WFFrom 0 c)
    (later earlier : Nat)
    (hlater : later < c.length)
    (hearlier : earlier < later)
    (hlaterInternal : later + 1 < c.length)
    (hdLater : DegenAllX c later)
    (hdEarlier : DegenAllX c earlier) :
    ∃ e : Circuit,
      WFFrom 0 e ∧
      (∀ x : Nat → Bool,
        circuitOutput e x = circuitOutput c x) ∧
      e.length + 2 = c.length := by
  obtain ⟨c1, hwf1, _hmu1, hrun1, hlen1, _hcontent1⟩ :=
    eliminate_step_allX c hwf later hlater hdLater
  have hearlier1 : earlier < c1.length := by omega
  have hdEarlier1 : DegenAllX c1 earlier :=
    DegenAllX_transport c c1 later earlier hearlier hrun1 hdEarlier
  obtain ⟨c2, hwf2, _hmu2, hrun2, hlen2, _hcontent2⟩ :=
    eliminate_step_allX c1 hwf1 earlier hearlier1 hdEarlier1
  refine ⟨c2, hwf2, ?_, by omega⟩
  intro x
  have hlenRun : (runCircuitAux x [] c).length = c.length :=
    runCircuitAux_length x [] c
  have hlenRemoved :
      (removeAt later (runCircuitAux x [] c)).length = c.length - 1 := by
    rw [removeAt_length later _ (by rwa [hlenRun])]
    rw [hlenRun]
  unfold circuitOutput
  rw [hrun2 x, hrun1 x]
  rw [removeAt_getLastD_eq_of_ne_last
      (removeAt later (runCircuitAux x [] c)) false earlier]
  · exact removeAt_getLastD_eq_of_ne_last
      (runCircuitAux x [] c) false later
      (by rw [hlenRun]; exact hlaterInternal)
  · rw [hlenRemoved]
    omega

end L4InputANDXorConsumerProgress2
