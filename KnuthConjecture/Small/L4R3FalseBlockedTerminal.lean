import KnuthConjecture.Small.L4R3FalseBlockedMerge

set_option autoImplicit false
namespace L4R3FalseBlockedTerminal
open L4Canonical
open L4R3Antichain
open L4R3CascadeLength
open L4R3RestrictionBridge
open L4R3TrueBlockedOutput
open L4R3FalseBlockedCore
open L4R3FalseBlockedMerge
open L4SixGateActualSlack
open L4ActualGraphCounts

theorem blocked_direct_unique_consumer
    (c : Circuit)
    (hcan : Canonical40 c)
    {i q : Nat} {block : Bool}
    (hi : i < 4)
    (hq :
      BlockedDirectAndAt c i q block) :
    ∃ r : Nat,
      r < c.length ∧
      ReadsGateAt c r q ∧
      ∀ s : Nat,
        s < c.length →
        ReadsGateAt c s q →
        s = r := by
  rcases hq with
    ⟨hqLt, a, b, cc, hfn, hside⟩
  have hdirect :
      IsDirectAndConsumerAt c i q :=
    ⟨hqLt, a, b, cc, hfn,
      (by
        rcases hside with h | h
        · exact Or.inl h.1
        · exact Or.inr h.1)⟩
  have hqInt :=
    canonical40_direct_and_not_output
      c hcan hi hdirect
  obtain ⟨r, hr, hread, huniq⟩ :=
    canonical40_internal_and_has_unique_consumer
      c hcan hqInt hfn
  exact ⟨r, hr, hread, huniq⟩

theorem canonical40_two_direct_false_terminal_classification
    (c : Circuit)
    (hcan : Canonical40 c)
    {i q1 q2 : Nat}
    (hi : i < 4)
    (hq1Direct :
      IsDirectAndConsumerAt c i q1)
    (hq2Direct :
      IsDirectAndConsumerAt c i q2)
    (hq12 : q1 ≠ q2) :
    (∃ r1 r2 : Nat,
      r1 < c.length ∧
      r2 < c.length ∧
      r1 ≠ r2 ∧
      ReadsGateAt c r1 q1 ∧
      ReadsGateAt c r2 q2 ∧
      ((r1 + 1 = c.length ∧
          r2 + 1 < c.length) ∨
       (r2 + 1 = c.length ∧
          r1 + 1 < c.length))) ∨
    (∃ r s : Nat,
      r < c.length ∧
      s < c.length ∧
      ReadsGateAt c r q1 ∧
      ReadsGateAt c r q2 ∧
      r + 1 < c.length ∧
      ReadsGateAt c s r ∧
      s + 1 = c.length) := by
  obtain ⟨hq1, hq2⟩ :=
    canonical40_two_direct_false_blocked
      c hcan hi
      hq1Direct hq2Direct hq12
  obtain ⟨r1, hr1, hread1, huniq1⟩ :=
    blocked_direct_unique_consumer
      c hcan hi hq1
  obtain ⟨r2, hr2, hread2, huniq2⟩ :=
    blocked_direct_unique_consumer
      c hcan hi hq2
  by_cases hrEq : r1 = r2
  · subst r2
    by_cases hrOut : r1 + 1 = c.length
    · exact
        False.elim
          (false_blocked_common_output_impossible
            c hcan hi hq1 hq2 hq12
            hr1 hread1 hread2 hrOut)
    · have hrInt :
          r1 + 1 < c.length := by omega
      have hred :
          GraphReduced 4 c :=
        graphReduced_of_sixGateMOD3_4
          0 (by omega) c hcan.1
      have hpos :
          0 < gateOutDeg c r1 :=
        hred.gates_live r1 hrInt
      obtain ⟨s, hs, hreadS⟩ :=
        exists_gate_consumer_of_outDeg_pos
          c hpos
      by_cases hsOut : s + 1 = c.length
      · exact
          Or.inr
            ⟨r1, s, hr1, hs,
              hread1, hread2,
              hrInt, hreadS, hsOut⟩
      · have hsInt :
            s + 1 < c.length := by omega
        exact
          False.elim
            (false_blocked_common_internal_next_internal_impossible
              c hcan hi hq1 hq2 hq12
              hr1 hread1 hread2 hrInt
              hs hreadS hsInt)
  · by_cases hr1Out :
        r1 + 1 = c.length
    · have hr2Int :
          r2 + 1 < c.length := by omega
      exact
        Or.inl
          ⟨r1, r2, hr1, hr2,
            hrEq, hread1, hread2,
            Or.inl ⟨hr1Out, hr2Int⟩⟩
    · have hr1Int :
          r1 + 1 < c.length := by omega
      by_cases hr2Out :
          r2 + 1 = c.length
      · exact
          Or.inl
            ⟨r1, r2, hr1, hr2,
              hrEq, hread1, hread2,
              Or.inr ⟨hr2Out, hr1Int⟩⟩
      · have hr2Int :
            r2 + 1 < c.length := by omega
        exact
          False.elim
            (false_blocked_distinct_internal_consumers_impossible
              c hcan hi
              hq1 hq2 hq12
              hr1 hr2 hrEq
              hread1 hread2
              hr1Int hr2Int)

end L4R3FalseBlockedTerminal
