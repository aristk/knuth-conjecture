import KnuthConjecture.Small.L4R4ZeroCompanionANDRootClosure

set_option autoImplicit false
namespace L4R4PrimaryExtractionNext
open L4Canonical
open L4Parity
open L4R4PrimaryTree
open L4R4PrimaryExtraction
open L4R4PrimaryExtractionProgress
open L4R4SecondReaderAND
open R1Star
open CircuitTwoBadBridge

/-- If the actual companion reader consumes the retained root, it cannot
be the output gate: otherwise the computed function ignores the fourth,
distinct primary input `k`. The gate `q` may be XOR or AND. -/
theorem zero_companion_root_source_is_internal
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hgroot : F.g = F.root) :
    F.q + 1 < c.length := by
  have hwf : WF c := by
    simpa [WF] using hcan.1.1
  have hrootLen : F.root < c.length :=
    Nat.lt_trans (Nat.lt_succ_self F.root) F.root_lt
  let x : Nat → Bool := fun _ => false
  let y : Nat → Bool := upd x F.k (!(x F.k))
  have hagree : ∀ t : Nat, t ≠ F.k → x t = y t := by
    intro t ht
    simp [y, upd, ht]
  have hi : x F.i = y F.i :=
    hagree F.i F.k_ne_i.symm
  have hj : x F.j = y F.j :=
    hagree F.j F.k_ne_j.symm
  have hv : R1Star.computedWire c x (.inp F.v) =
      R1Star.computedWire c y (.inp F.v) := by
    simpa [R1Star.computedWire, getWire] using
      (hagree F.v F.v_ne_k)
  have hrootEq :
      gateValue c x F.root = gateValue c y F.root := by
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x hrootLen,
        CircuitTwoBadBridge.gateValue_eval c hwf y hrootLen,
        F.root_fn, F.root_l, F.root_r]
    have hinputs : (x F.i, x F.j) = (y F.i, y F.j) :=
      Prod.ext hi hj
    simpa only [R1Star.computedWire, getWire] using
      congrArg (fun ij : Bool × Bool =>
        evalGate (.xorLike F.rootBias) ij.1 ij.2) hinputs
  have hqEq : gateValue c x F.q = gateValue c y F.q := by
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x F.q_lt,
        CircuitTwoBadBridge.gateValue_eval c hwf y F.q_lt]
    rcases F.q_shape with h | h
    · rw [h.1, h.2, hgroot]
      simp only [R1Star.computedWire_gate, hv, hrootEq]
    · rw [h.1, h.2, hgroot]
      simp only [R1Star.computedWire_gate, hv, hrootEq]
  have huw : F.u ≠ F.w := by
    rcases F.w_other with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · rw [hu, hw]
      exact F.ij_ne
    · rw [hu, hw]
      exact F.ij_ne.symm
  have hwk : F.w ≠ F.k := by
    rcases F.w_other with ⟨_, hw⟩ | ⟨_, hw⟩
    · rw [hw]
      exact F.k_ne_j.symm
    · rw [hw]
      exact F.k_ne_i.symm
  have hmod : MOD 3 0 4 x ≠ MOD 3 0 4 y := by
    change MOD 3 0 4 x ≠
      MOD 3 0 4 (upd x F.k (!(x F.k)))
    exact L4Parity.mod40_flips_degree_one_input_on_diagonal
      x F.u_lt F.v_lt F.w_lt F.k_lt
      F.v_ne_u.symm huw F.k_ne_u.symm F.v_ne_w
      F.v_ne_k hwk (by simp [x])
  have hnotLast : F.q + 1 ≠ c.length := by
    intro hlast
    have hpos : 0 < c.length := by omega
    have hqlast : F.q = c.length - 1 := by omega
    have hout : circuitOutput c x = circuitOutput c y := by
      rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c x hpos,
          CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c y hpos,
          ← hqlast]
      exact hqEq
    apply hmod
    calc
      MOD 3 0 4 x = circuitOutput c x := (hcan.1.2.1 x).symm
      _ = circuitOutput c y := hout
      _ = MOD 3 0 4 y := hcan.1.2.1 y
  have hqLt : F.q < c.length := F.q_lt
  omega

/-- Exhaustive next-stage split, keeping the very same companion certificate.
The second branch excludes an output-level root-consuming companion.
It is a refinement, not an exclusion of the three open residuals. -/
theorem canonical40_primary_extraction_next_frontier
    (c : Circuit) (hcan : Canonical40 c)
    (hnoAnd : NoInputAND c) :
    (∃ T : SelectedPrimaryParityTree c, 3 ≤ T.leaves.length) ∨
    R4ZeroRootTwoLeafResidual40 c ∨
    (∃ F : R4ZeroCompanionSourceFrontier40 c,
      F.g ≠ F.root ∨ F.q + 1 < c.length) ∨
    R4IndependentConeANDResidual40 c := by
  rcases canonical40_primary_extraction_or_two_residuals c
      hcan hnoAnd with htree | hrest
  · exact Or.inl htree
  · rcases hrest with htwo | hcone
    · rcases canonical40_two_leaf_residual_root_zero_or_companion_frontier
        c hcan hnoAnd htwo with hroot0 | hfront
      · exact Or.inr (Or.inl hroot0)
      · obtain ⟨F⟩ := hfront
        apply Or.inr
        apply Or.inr
        apply Or.inl
        refine ⟨F, ?_⟩
        by_cases hgr : F.g = F.root
        · exact Or.inr
            (zero_companion_root_source_is_internal c hcan F hgr)
        · exact Or.inl hgr
    · exact Or.inr (Or.inr (Or.inr hcone))

/-- Refine the same companion witness: when its actual source is the retained
root, the reader is internal, is XOR, and forces the root to position one. -/
theorem canonical40_primary_extraction_root_companion_refined_frontier
    (c : Circuit) (hcan : Canonical40 c)
    (hnoAnd : NoInputAND c) :
    (∃ T : SelectedPrimaryParityTree c, 3 ≤ T.leaves.length) ∨
    R4ZeroRootTwoLeafResidual40 c ∨
    (∃ F : R4ZeroCompanionSourceFrontier40 c,
      F.g ≠ F.root ∨
        (F.g = F.root ∧ F.q + 1 < c.length ∧ F.root = 1 ∧
          ∃ qb : Bool,
            (c.getD F.q GATE_DEFAULT).fn = .xorLike qb)) ∨
    R4IndependentConeANDResidual40 c := by
  rcases canonical40_primary_extraction_next_frontier c hcan hnoAnd with
    htree | hrest
  · exact Or.inl htree
  · rcases hrest with hroot0 | hrest
    · exact Or.inr (Or.inl hroot0)
    · rcases hrest with hcomp | hcone
      · obtain ⟨F, hcase⟩ := hcomp
        rcases hcase with hne | hqLt
        · exact Or.inr (Or.inr (Or.inl ⟨F, Or.inl hne⟩))
        · by_cases hgr : F.g = F.root
          · obtain ⟨hrootOne, qb, hqFn⟩ :=
              zero_companion_root_source_forces_third_XOR_and_root_one
                c hcan F hgr
            exact Or.inr (Or.inr (Or.inl
              ⟨F, Or.inr ⟨hgr, hqLt, hrootOne, qb, hqFn⟩⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨F, Or.inl hgr⟩))
      · exact Or.inr (Or.inr (Or.inr hcone))

end L4R4PrimaryExtractionNext
