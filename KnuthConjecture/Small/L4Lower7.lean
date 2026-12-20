import KnuthConjecture.Small.InputANDThreeGateCutProof
import KnuthConjecture.Small.L4InputANDNonlinearConsumer
import KnuthConjecture.Small.L4R4CompleteThreeLeafDegreeOneBound
import KnuthConjecture.Small.L4R4ShapeABranchStage
import KnuthConjecture.Small.L4ResidueSymmetry

set_option autoImplicit false
namespace L4Lower7
open L4Structural
open L4Canonical
open L4Parity

theorem noInputAND_iff_not_hasInputAND (c : Circuit) :
    NoInputAND c ↔ ¬ HasInputAND c := by
  unfold NoInputAND noInputANDB
  rw [List.all_eq_true]
  constructor
  · rintro hall ⟨k, hk, a, b, cc, i, j, hfn, hl, hr⟩
    have h := hall k (List.mem_range.2 hk)
    have hget : c.getD k GATE_DEFAULT = c.get ⟨k, hk⟩ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [hget] at h
    revert h hfn hl hr
    generalize c.get ⟨k, hk⟩ = g
    obtain ⟨fn, lhs, rhs⟩ := g
    intro hfn hl hr h
    simp only at hfn hl hr
    subst hfn hl hr
    simp [isInputANDGateB] at h
  · intro hnot k hk
    have hk' : k < c.length := List.mem_range.1 hk
    have hget : c.getD k GATE_DEFAULT = c.get ⟨k, hk'⟩ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
    have hne : ∀ (a b cc : Bool) (i j : Nat),
        (c.get ⟨k, hk'⟩).fn = GateFn.andLike a b cc →
        (c.get ⟨k, hk'⟩).lhs = Wire.inp i →
        (c.get ⟨k, hk'⟩).rhs = Wire.inp j → False :=
      fun a b cc i j hfn hl hr => hnot ⟨k, hk', a, b, cc, i, j, hfn, hl, hr⟩
    rw [hget]
    revert hne
    generalize c.get ⟨k, hk'⟩ = g
    obtain ⟨fn, lhs, rhs⟩ := g
    intro hne
    cases fn with
    | xorLike a => simp [isInputANDGateB]
    | andLike a b cc =>
      cases lhs with
      | inp i =>
        cases rhs with
        | inp j => exact (hne a b cc i j rfl rfl rfl).elim
        | gate _ => simp [isInputANDGateB]
        | const _ => simp [isInputANDGateB]
      | gate _ => simp [isInputANDGateB]
      | const _ => simp [isInputANDGateB]

/-- Every input AND either has an XOR consumer or has none; an unread or
    output input AND lands in the second case vacuously. -/
theorem inputAndCoverage (c : Circuit) :
    HasInputAND c → HasInputANDXorConsumer c ∨ HasInputANDNonlinearOnly c := by
  rintro ⟨p, hp, a, b, cc, i, j, hfn, hl, hr⟩
  by_cases hx : ∃ (q : Nat) (hq : q < c.length) (aq : Bool),
      refsGateB (c.get ⟨q, hq⟩) p ∧ (c.get ⟨q, hq⟩).fn = GateFn.xorLike aq
  · exact Or.inl ⟨p, hp, a, b, cc, i, j, hfn, hl, hr, hx⟩
  · refine Or.inr ⟨p, hp, a, b, cc, i, j, hfn, hl, hr, ?_⟩
    intro q hq href a2 hfn2
    exact hx ⟨q, hq, a2, href, hfn2⟩

theorem canonical40_false (c : Circuit) (hcan : Canonical40 c) : False := by
  by_cases hand : HasInputAND c
  · rcases inputAndCoverage c hand with hxor | hnl
    · exact critical4_input_and_impossible (sixGate_critical4Witness hcan.1)
        (inputAndThreeGateCut_of_canonical40 c hcan hxor) smallSpectrum30
    · exact L4InputANDNonlinearConsumer.inputANDNonlinearConsumerImpossible40_of_canonical40
        c hcan hnl
  · have hno : NoInputAND c := (noInputAND_iff_not_hasInputAND c).2 hand
    have hpar : NoInputANDParity c (q c) :=
      L4R4ThreeLeafEquality.noInputANDParity_of_contextual_R4 c hcan hno
        (canonical40_noInputAND_p_le_two c hcan)
        (L4R4ConeANDResidualClosed.r4PrimaryExtraction40 c)
        (L4R4CompleteThreeLeafDegreeOneBound.canonical40_three_leaf_degree_one_bound c)
    have hq : (sixGate_critical4Witness hcan.1).q = q c :=
      (L4SixGateActualSlack.canonical40_actual_zero_slack c hcan).2.2.symm
    exact critical4_no_input_and_impossible (sixGate_critical4Witness hcan.1)
      (by rw [hq]; exact hpar)

theorem no_six_gate_counterexample (c : Circuit)
    (h : SixGateCounterexample c) : False := by
  obtain ⟨c₀, hc₀⟩ := exists_canonical40_of_witness h
  exact canonical40_false c₀ hc₀

/-- **`L(4,0) ≥ 7`** over well-formed circuits. -/
theorem mod40_lower_seven : L4ResidueSymmetry.CircuitLower4 0 7 := by
  intro c hwf hcomp
  have h6 := L4R1Complete.MOD3_4_gate_lower_bound 0 (by omega) c hwf hcomp
  apply Classical.byContradiction
  intro hlt
  exact no_six_gate_counterexample c ⟨hwf, hcomp, by omega⟩

/-- **`L(4,1) ≥ 7`** over well-formed circuits. -/
theorem mod41_lower_seven : L4ResidueSymmetry.CircuitLower4 1 7 :=
  L4ResidueSymmetry.lower4_zero_to_one 7 mod40_lower_seven

end L4Lower7
