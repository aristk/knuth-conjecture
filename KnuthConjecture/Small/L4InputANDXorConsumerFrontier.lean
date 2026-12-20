import KnuthConjecture.Small.L4InputANDXorConsumerContraction

set_option autoImplicit false
namespace L4InputANDXorConsumerFrontier
open L4Canonical
open L4Structural
open L4SixGateActualSlack
open L4R3CascadeLength
open L4InputANDXorConsumerProgress2
open L4InputANDXorConsumerForcedThird
open L4InputANDXorConsumerContraction
open L4R3Antichain
open L4ActualGraphCounts

private theorem q_not_raw_left
    (c : Circuit) {p q i : Nat} {w : Wire}
    (hshape :
      ((c.getD q GATE_DEFAULT).lhs = .gate p ∧
        (c.getD q GATE_DEFAULT).rhs = w) ∨
      ((c.getD q GATE_DEFAULT).rhs = .gate p ∧
        (c.getD q GATE_DEFAULT).lhs = w))
    (hwi : w ≠ .inp i) :
    ¬ ((c.getD q GATE_DEFAULT).lhs = .inp i ∨
       (c.getD q GATE_DEFAULT).rhs = .inp i) := by
  intro hi
  rcases hshape with hs | hs <;>
  rcases hi with hi | hi <;> simp_all

/-- Fully explicit two-second-reader package. -/
theorem canonical40_two_second_xor_readers
    (c : Circuit) (hcan : Canonical40 c)
    (hconsumer : HasInputANDXorConsumer c) :
    ∃ p q i j : Nat, ∃ a b cc aq : Bool,
    ∃ ri rj : Nat, ∃ ari arj : Bool,
      p < q ∧ q < c.length ∧
      i < 4 ∧ j < 4 ∧ i ≠ j ∧
      (c.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc ∧
      (c.getD p GATE_DEFAULT).lhs = .inp i ∧
      (c.getD p GATE_DEFAULT).rhs = .inp j ∧
      (c.getD q GATE_DEFAULT).fn = GateFn.xorLike aq ∧
      ReadsGateAt c q p ∧
      inpOutDeg c i = 2 ∧ inpOutDeg c j = 2 ∧
      ri < c.length ∧ ri ≠ p ∧ ri ≠ q ∧
      (c.getD ri GATE_DEFAULT).fn = GateFn.xorLike ari ∧
      ((c.getD ri GATE_DEFAULT).lhs = .inp i ∨
       (c.getD ri GATE_DEFAULT).rhs = .inp i) ∧
      rj < c.length ∧ rj ≠ p ∧ rj ≠ q ∧
      (c.getD rj GATE_DEFAULT).fn = GateFn.xorLike arj ∧
      ((c.getD rj GATE_DEFAULT).lhs = .inp j ∨
       (c.getD rj GATE_DEFAULT).rhs = .inp j) := by
  obtain ⟨p, q, i, j, a, b, cc, aq, w,
    hpq, hq, hi, hj, hij, hfn, hL, hR, hqfn,
    hshape, _hwsrc, _hwne, hwi, hwj, _hunique⟩ :=
    canonical40_xor_consumer_reads_neither_raw_input c hcan hconsumer
  have hp : p < c.length := by omega
  have hqread : ReadsGateAt c q p := by
    rcases hshape with hs | hs
    · exact Or.inl hs.1
    · exact Or.inr hs.1
  have hdi : inpOutDeg c i = 2 :=
    canonical40_direct_and_left_degree_two
      c hcan hp hi hj hij hfn hL hR
  have hdj : inpOutDeg c j = 2 :=
    canonical40_direct_and_right_degree_two
      c hcan hp hi hj hij hfn hL hR
  obtain ⟨ri, hri, hrip, hriRead⟩ :=
    second_input_reader_of_degree_two c hdi hp (Or.inl hL)
  obtain ⟨rj, hrj, hrjp, hrjRead⟩ :=
    second_input_reader_of_degree_two c hdj hp (Or.inr hR)
  obtain ⟨ari, hriFn⟩ :=
    second_reader_is_xor c hcan hi hp hri hrip
      hfn (Or.inl hL) hriRead
  obtain ⟨arj, hrjFn⟩ :=
    second_reader_is_xor c hcan hj hp hrj hrjp
      hfn (Or.inr hR) hrjRead
  have hqNotI :
      ¬ ((c.getD q GATE_DEFAULT).lhs = .inp i ∨
         (c.getD q GATE_DEFAULT).rhs = .inp i) :=
    q_not_raw_left c hshape hwi
  have hqNotJ :
      ¬ ((c.getD q GATE_DEFAULT).lhs = .inp j ∨
         (c.getD q GATE_DEFAULT).rhs = .inp j) :=
    q_not_raw_left c hshape hwj
  have hriq : ri ≠ q := by
    intro h
    subst ri
    exact hqNotI hriRead
  have hrjq : rj ≠ q := by
    intro h
    subst rj
    exact hqNotJ hrjRead
  exact ⟨p, q, i, j, a, b, cc, aq, ri, rj, ari, arj,
    hpq, hq, hi, hj, hij, hfn, hL, hR, hqfn, hqread,
    hdi, hdj,
    hri, hrip, hriq, hriFn, hriRead,
    hrj, hrjp, hrjq, hrjFn, hrjRead⟩

/-- In the all-TRUE polarity branch, not all of q, ri and rj can be internal.
Thus this entire difficult branch is forced onto an output-gate boundary case. -/
theorem canonical40_all_true_forces_output_boundary
    (c : Circuit) (hcan : Canonical40 c)
    {p q i j ri rj : Nat} {cc aq ari arj : Bool}
    (hpq : p < q) (hq : q < c.length)
    (hi : i < 4) (_hj : j < 4)
    (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.andLike true true cc)
    (hL : (c.getD p GATE_DEFAULT).lhs = .inp i)
    (_hR : (c.getD p GATE_DEFAULT).rhs = .inp j)
    (_hqfn : (c.getD q GATE_DEFAULT).fn = GateFn.xorLike aq)
    (hqread : ReadsGateAt c q p)
    (hri : ri < c.length) (hrip : ri ≠ p) (hriq : ri ≠ q)
    (_hriFn : (c.getD ri GATE_DEFAULT).fn = GateFn.xorLike ari)
    (hriRead :
      (c.getD ri GATE_DEFAULT).lhs = .inp i ∨
      (c.getD ri GATE_DEFAULT).rhs = .inp i)
    (hrj : rj < c.length) (_hrjp : rj ≠ p) (_hrjq : rj ≠ q)
    (_hrjFn : (c.getD rj GATE_DEFAULT).fn = GateFn.xorLike arj)
    (_hrjRead :
      (c.getD rj GATE_DEFAULT).lhs = .inp j ∨
      (c.getD rj GATE_DEFAULT).rhs = .inp j) :
    q + 1 = c.length ∨ ri + 1 = c.length ∨ rj + 1 = c.length := by
  apply Classical.byContradiction
  intro hnone
  have hqInternal : q + 1 < c.length := by omega
  have hriInternal : ri + 1 < c.length := by omega
  have hrjInternal : rj + 1 < c.length := by omega
  have hp : p < c.length := by omega
  have hpInternal : p + 1 < c.length := by omega
  have hblockI : BlockedDirectAndAt c i p true :=
    ⟨hp, true, true, cc, hfn, Or.inl ⟨hL, rfl⟩⟩
  exact true_blocked_three_distinct_internal_impossible
    c hcan hi hblockI hpq hq hqread hri hrip hriq
    hpInternal hqInternal hriInternal hriRead

end L4InputANDXorConsumerFrontier
