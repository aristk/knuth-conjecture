import KnuthConjecture.Small.KnuthMixedMerge
import KnuthConjecture.Small.KnuthUpper

set_option autoImplicit false
namespace KnuthFiveExact
open KnuthMenu KnuthMenuLemmas KnuthCritTransfer KnuthHeightLemma KnuthInputAndBranch
open KnuthMixedBranch KnuthMixedMerge L4GraphReducedMinimal

theorem five_false (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) : False := by
  by_cases hIa : ∃ G x y, G < C.length ∧
      (∃ α β γ, (C.getD G GATE_DEFAULT).fn = .andLike α β γ) ∧
      (C.getD G GATE_DEFAULT).lhs = .inp x ∧ (C.getD G GATE_DEFAULT).rhs = .inp y
  · obtain ⟨G, x, y, hG, ⟨α, β, γ, hfG⟩, hl, hr⟩ := hIa
    exact branch_Ia r hδ hmin hlen hG hfG hl hr
  have hnoAND : NoInputAnd C := fun g hg a b cc i j hfg hl hr =>
    hIa ⟨g, i, j, hg, ⟨a, b, cc, hfg⟩, hl, hr⟩
  by_cases hI : ∃ v q q', q < C.length ∧ q' < C.length ∧
      (∃ s, (C.getD q GATE_DEFAULT).fn = .xorLike s) ∧
      ((C.getD q GATE_DEFAULT).lhs = .inp v ∨ (C.getD q GATE_DEFAULT).rhs = .inp v) ∧
      (∃ a b cc, (C.getD q' GATE_DEFAULT).fn = .andLike a b cc) ∧
      ((C.getD q' GATE_DEFAULT).lhs = .inp v ∨ (C.getD q' GATE_DEFAULT).rhs = .inp v)
  · obtain ⟨v, q, q', hq, hq', ⟨s, hfq⟩, hqv, ⟨a, b, cc, hfq'⟩, hq'v⟩ := hI
    exact branch_Ib r hδ hmin hlen hnoAND hq hq' hfq hqv hfq' hq'v
  by_cases hIII : ∃ M z, M < C.length ∧
      (∃ α β γ, (C.getD M GATE_DEFAULT).fn = .andLike α β γ) ∧
      ((C.getD M GATE_DEFAULT).lhs = .inp z ∨ (C.getD M GATE_DEFAULT).rhs = .inp z)
  · obtain ⟨M, z, hM, ⟨α, β, γ, hfM⟩, hzM⟩ := hIII
    exact branch_III r hδ hmin hlen
      (fun v q q' hq hq' hx hqv ha hq'v => hI ⟨v, q, q', hq, hq', hx, hqv, ha, hq'v⟩) hM hfM hzM
  · exact branch_II r hδ hmin hlen
      (fun g hg a b cc i hfg hgi => hIII ⟨g, i, hg, ⟨a, b, cc, hfg⟩, hgi⟩)

/-- **The menu step at `n = 5`, `δ = 0`**: there is no counterexample to
`MenuStep 5` below `K(5,r) = 10`. -/
theorem menuStepDeltaZero_five : KnuthDeltaOne.MenuStepDeltaZero 5 := by
  intro r hδ c hmin hlt
  have hK : knuthK 5 r = 10 := by simp [knuthK, knuthDelta, hδ]
  exact (five_false r hδ hmin (by omega)).elim

/-- **`K(5,r) ≤ L(5,r)` for every `r`**: the menu step at `n = 5` over the
certified bases `n = 3, 4`. -/
theorem kLower_five : KLower 5 := by
  intro r c hwf hcomp
  obtain ⟨d0, hmin, hle⟩ := L4R1Complete.exists_lengthMinimalFor_of_witness _ c hwf hcomp
  apply Classical.byContradiction
  intro hlt
  obtain ⟨m, r', d, hm3, hmn, hdwf, hdcomp, hineq⟩ :=
    KnuthDeltaOne.menuStep_of_delta_zero 5 (by omega) menuStepDeltaZero_five r d0 hmin
      (by omega)
  have hm : m = 3 ∨ m = 4 := by omega
  rcases hm with rfl | rfl
  · have := kLower_three r' d hdwf hdcomp
    omega
  · have := kLower_four r' d hdwf hdcomp
    omega

/-- `L(5,r) = K(5,r)` for every `r`. -/
theorem L_5 (r : Nat) : L 5 r = knuthK 5 r :=
  KnuthUpper.L_eq_knuthK_of_KLower (by omega) kLower_five r

end KnuthFiveExact
