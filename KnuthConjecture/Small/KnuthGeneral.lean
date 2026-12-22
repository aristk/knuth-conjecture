import KnuthConjecture.Small.KnuthFiveExact

set_option autoImplicit false
namespace KnuthGeneral
open KnuthMenu KnuthMenuLemmas L4GraphReducedMinimal L4ActualGraphCounts KnuthR1

/-- Knuth's lower bound at every `m` with `3 ≤ m < n`: the induction
hypothesis available to the menu step at `n`. -/
def KBelow (n : Nat) : Prop := ∀ m, 3 ≤ m → m < n → KLower m

theorem kBelow_six : KBelow 6 := by
  intro m hm hmn
  have h : m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases h with rfl | rfl | rfl
  · exact kLower_three
  · exact kLower_four
  · exact KnuthFiveExact.kLower_five

/-- **One-step induction with the hypothesis in the step**: the menu step at
`n` may use the lower bound at every smaller `m`. -/
theorem knuth_lower_of_menu_ih (hstep : ∀ n, 5 ≤ n → KBelow n → MenuStep n) :
    ∀ n, 3 ≤ n → KLower n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn r c hwf hcomp
    by_cases h3n : n = 3
    · subst h3n
      exact kLower_three r c hwf hcomp
    by_cases h4n : n = 4
    · subst h4n
      exact kLower_four r c hwf hcomp
    have hIH : KBelow n := fun m hm hmn => ih m hmn hm
    obtain ⟨d0, hmin, hle⟩ := L4R1Complete.exists_lengthMinimalFor_of_witness _ c hwf hcomp
    apply Classical.byContradiction
    intro hlt
    obtain ⟨m, r', d, hm3, hmn, hdwf, hdcomp, hineq⟩ :=
      hstep n (by omega) hIH r d0 hmin (by omega)
    have := ih m hmn hm3 r' d hdwf hdcomp
    omega

/-- **Knuth's lower bound from the `δ = 0` step at `n ≥ 6` with its hypothesis.** -/
theorem knuth_lower_all_of_delta_zero_ih
    (h : ∀ n, 6 ≤ n → KBelow n → KnuthDeltaOne.MenuStepDeltaZero n) :
    ∀ n, 3 ≤ n → KLower n :=
  knuth_lower_of_menu_ih fun n hn hIH => by
    by_cases h5 : n = 5
    · rw [h5]
      exact KnuthDeltaOne.menuStep_of_delta_zero 5 (by omega)
        KnuthFiveExact.menuStepDeltaZero_five
    · exact KnuthDeltaOne.menuStep_of_delta_zero n hn (h n (by omega) hIH)

/-- **Knuth's conjecture** (`L = K` for all `n ≥ 3`) from the `δ = 0` step at
`n ≥ 6`, where the step may use `K(m,·) ≤ L(m,·)` for all `m < n`. -/
theorem knuth_all_of_delta_zero_ih
    (h : ∀ n, 6 ≤ n → KBelow n → KnuthDeltaOne.MenuStepDeltaZero n) :
    ∀ n, 3 ≤ n → ∀ r, L n r = knuthK n r :=
  fun n hn r => KnuthUpper.L_eq_knuthK_of_KLower hn (knuth_lower_all_of_delta_zero_ih h n hn) r

/-- Below `K(n,r)` there is no menu witness, given the bound below `n`. -/
theorem no_menu_ih {n r : Nat} (hIH : KBelow n) {c : Circuit} (hlen : c.length < knuthK n r) :
    ¬ MenuWitness n r c := by
  rintro ⟨m, s, d, hm, hmn, hwf, hcomp, hsize⟩
  have := hIH m hm hmn s d hwf hcomp
  omega

/-- `K(n−1, r + 2b) = 3n − 8` for the bit `b` that leaves the noncritical class. -/
theorem exists_noncritical_fix (n r : Nat) (hn : 4 ≤ n) :
    ∃ b : Bool, knuthK (n - 1) (r + 2 * bn b) = 3 * n - 8 := by
  by_cases h : (n - 1 + r) % 3 = 0
  · refine ⟨true, ?_⟩
    unfold knuthK knuthDelta
    simp only [bn, ite_true]
    split <;> omega
  · refine ⟨false, ?_⟩
    unfold knuthK knuthDelta
    simp only [bn, Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.add_zero]
    split <;> omega

/-- **`3n − 6` gates are necessary** for `MOD₃^{n,r}`, every `r`, given the
bound at `n − 1`: gate 0 reads an input read twice, and fixing it to the bit
that leaves a noncritical class deletes both readers. -/
theorem size_ge_ih {n r : Nat} (hn : 4 ≤ n) (hK : KLower (n - 1)) (c : Circuit)
    (hwf : WFFrom 0 c) (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x) :
    3 * n - 6 ≤ c.length := by
  obtain ⟨d, hmin, hd⟩ := L4R1Complete.exists_lengthMinimalFor_of_witness _ c hwf hcomp
  obtain ⟨i, hi, hdeg, _⟩ := KnuthFiveLower.first_gate_has_repeated_input hn hmin
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let e := relabel (swapIdx i m) d
  have ewf : WFFrom 0 e := WFFrom_relabel _ _ _ hmin.wf
  have ecomp : ∀ x, circuitOutput e x = MOD 3 r (m + 1) x :=
    computes_swap r (m + 1) i m hi (by omega) d hmin.computes
  have edeg : 2 ≤ inpOutDeg e m := by simpa [e, inpOutDeg_swap] using hdeg
  obtain ⟨b, hb⟩ := exists_noncritical_fix (m + 1) r hn
  obtain ⟨z, zwf, zcomp, hz⟩ := KnuthFiveLower.fix_shorten_readers (by omega) ewf ecomp b
  have hzK := hK (r + 2 * bn b) z zwf zcomp
  have helen : e.length = d.length := relabel_length _ _
  simp only [Nat.add_sub_cancel] at hb hzK
  omega

theorem counterexample_structure_ih {n r : Nat} (hn : 5 ≤ n) (hδ : (n + r) % 3 ≠ 0)
    (hIH : KBelow n) {c : Circuit} (hmin : LengthMinimalFor (MOD 3 r n) c)
    (hlen : c.length < knuthK n r) :
    c.length = 3 * n - 6 ∧ BAActual c + QActual n c + qN n c = n - 4 ∧
    n - 1 ≤ Acount c ∧ Xcount c ≤ 2 * n - 5 ∧
    (∀ i, i < n → inpOutDeg c i = 1 ∨ inpOutDeg c i = 2) ∧
    (∃ i, i < n ∧ inpOutDeg c i = 2 ∧ refsInpB (c.getD 0 GATE_DEFAULT) i = true) := by
  have hK : knuthK n r = 3 * n - 5 := by
    unfold knuthK knuthDelta
    split <;> omega
  have hsize := size_ge_ih (by omega) (hIH (n - 1) (by omega) (by omega)) c hmin.wf hmin.computes
  have he : c.length = 3 * n - 6 := by omega
  have hno : ¬ MenuWitness n r c := no_menu_ih hIH hlen
  have hs := slack_identity n r (by omega) c hmin
  have hA : n - 1 ≤ Acount c := by
    have ht : TR r n = true := by
      rw [KnuthCofactorParity.TR_residue n (by omega)]
      simp [hδ]
    exact Acount_ge_of_computes_MOD3 c hmin.wf n r (by omega) ht hmin.computes
  have hX : Xcount c ≤ 2 * n - 5 := by
    have := Xcount_Acount_length c
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hle (i : Nat) (hi : i < m + 1) : inpOutDeg c i ≤ 2 := by
    have hcomp := computes_swap r (m + 1) i m hi (by omega) c hmin.computes
    have hwf := WFFrom_relabel (swapIdx i m) 0 c hmin.wf
    have hno' : ¬ MenuWitness (m + 1) r (relabel (swapIdx i m) c) :=
      fun h => hno (witness_of_swap h)
    have := delta_zero_outdeg_le_two (by omega) hwf hcomp hδ hno'
    simpa only [inpOutDeg_swap] using this
  refine ⟨he, by omega, hA, hX, ?_, ?_⟩
  · intro i hi
    have := inputs_live_of_lengthMinimal hmin (MOD3_profile r (m + 1) (by omega)) i hi
    have := hle i hi
    omega
  · obtain ⟨i, hi, hd, href⟩ := KnuthFiveLower.first_gate_has_repeated_input (by omega) hmin
    exact ⟨i, hi, by have := hle i hi; omega, href⟩

end KnuthGeneral
