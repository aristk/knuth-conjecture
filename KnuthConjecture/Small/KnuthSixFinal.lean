import KnuthConjecture.Small.KnuthLiftBridge
import KnuthConjecture.Small.KnuthSixReassembly

set_option autoImplicit false
namespace KnuthSixFinal
open KnuthMenu KnuthMenuLemmas KnuthCritTransfer KnuthHeightLemma KnuthInputAndBranch
open KnuthMixedBranch L4GraphReducedMinimal

theorem six_false (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) : False := by
  by_cases hIa : ∃ G x y, G < C.length ∧
      (∃ α β γ, (C.getD G GATE_DEFAULT).fn = .andLike α β γ) ∧
      (C.getD G GATE_DEFAULT).lhs = .inp x ∧ (C.getD G GATE_DEFAULT).rhs = .inp y
  · obtain ⟨G, x, y, hG, ⟨α, β, γ, hfG⟩, hl, hr⟩ := hIa
    obtain ⟨Sx, Sy, T, h⟩ := KnuthSixInputAnd.inputAnd6_exists r hδ hmin hlen hG hfG hl hr
    exact KnuthSixInputAnd.branch_Ia6_of r hδ hmin hlen h
      (KnuthSixProfile.profileI_of r hδ hmin hlen h)
      (KnuthSixProfile.profileII_of r hδ hmin hlen h)
  have hnoAND : NoInputAnd C := fun g hg a b cc i j hfg hl hr =>
    hIa ⟨g, i, j, hg, ⟨a, b, cc, hfg⟩, hl, hr⟩
  by_cases hI : ∃ v q q', q < C.length ∧ q' < C.length ∧
      (∃ s, (C.getD q GATE_DEFAULT).fn = .xorLike s) ∧
      ((C.getD q GATE_DEFAULT).lhs = .inp v ∨ (C.getD q GATE_DEFAULT).rhs = .inp v) ∧
      (∃ a b cc, (C.getD q' GATE_DEFAULT).fn = .andLike a b cc) ∧
      ((C.getD q' GATE_DEFAULT).lhs = .inp v ∨ (C.getD q' GATE_DEFAULT).rhs = .inp v)
  · obtain ⟨v, q, q', hq, hq', ⟨s, hfq⟩, hqv, ⟨a, b, cc, hfq'⟩, hq'v⟩ := hI
    exact KnuthSixMixed.branch_Ib6 r hδ hmin hlen hnoAND hq hq' hfq hqv hfq' hq'v
  by_cases hIII : ∃ M z, M < C.length ∧
      (∃ α β γ, (C.getD M GATE_DEFAULT).fn = .andLike α β γ) ∧
      ((C.getD M GATE_DEFAULT).lhs = .inp z ∨ (C.getD M GATE_DEFAULT).rhs = .inp z)
  · obtain ⟨M, z, hM, ⟨α, β, γ, hfM⟩, hzM⟩ := hIII
    exact KnuthSix.branch_III r hδ hmin hlen
      (fun v q q' hq hq' hx hqv ha hq'v => hI ⟨v, q, q', hq, hq', hx, hqv, ha, hq'v⟩) hM hfM hzM
  · exact KnuthSix.branch_II r hδ hmin hlen
      (fun g hg a b cc i hfg hgi => hIII ⟨g, i, hg, ⟨a, b, cc, hfg⟩, hgi⟩)

/-- **The menu step at `n = 6`, `δ = 0`**: there is no counterexample to `MenuStep 6` below
`K(6,r) = 13`. -/
theorem menuStepDeltaZero_six : KnuthDeltaOne.MenuStepDeltaZero 6 := by
  intro r hδ c hmin hlt
  have hK : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  exact (six_false r hδ hmin (by omega)).elim

/-- **`K(6,r) ≤ L(6,r)` for every `r`**: the menu step at `n = 6` over the certified bases
`n = 3, 4, 5`. -/
theorem kLower_six : KLower 6 :=
  KnuthLiftBridge.kLower_of_menuStep KnuthGeneral.kBelow_six
    (KnuthDeltaOne.menuStep_of_delta_zero 6 (by omega) menuStepDeltaZero_six)

/-- `L(6,r) = K(6,r)` for every `r`. -/
theorem L_6 (r : Nat) : L 6 r = knuthK 6 r :=
  KnuthUpper.L_eq_knuthK_of_KLower (by omega) kLower_six r

end KnuthSixFinal
