import KnuthConjecture.Small.KnuthSixFinal

set_option autoImplicit false

/-!
# The critical step from the previous base, and `L(7,2) = 15`

The structural bound `KnuthGeneral.size_ge_ih` needs only `KLower (n - 1)`.
Transfer it to the full binary basis, including arbitrary output wires.
The upper witnesses then close the critical residue at every `n >= 4`.
The certified six-input base gives the unconditional seven-input instance.
-/

namespace KnuthSevenCritical

open KnuthMenu

/-- A bound at the previous size gives `3n - 6` for every full-basis circuit. -/
theorem b2_size_ge_previous {n r : Nat} (hn : 4 ≤ n) (hK : KLower (n - 1))
    (C : B2Circuit) (hwf : C.WF) (hc : ∀ x, C.output x = MOD 3 r n x) :
    3 * n - 6 ≤ C.gates.length := by
  obtain ⟨c, hcwf, hlen, hcc⟩ := exists_wf_le_of_b2 C hwf hc
    (KnuthMenuLemmas.MOD3_not_const r n (by omega))
    (fun i => by simpa using KnuthMenuLemmas.MOD3_not_proj r n (by omega) i false)
  have := KnuthGeneral.size_ge_ih hn hK c hcwf hcc
  omega

/-- The same bound for the minimum over all full-basis circuits. -/
theorem L_ge_previous {n : Nat} (hn : 4 ≤ n) (hK : KLower (n - 1)) (r : Nat) :
    3 * n - 6 ≤ L n r := by
  obtain ⟨C, hwf, _, hc⟩ := KnuthUpper.upper_witness n r (by omega)
  obtain ⟨D, hDwf, hDc, hDlen⟩ := (L_spec n r C hwf hc).2
  have := b2_size_ge_previous hn hK D hDwf hDc
  omega

/-- Only the previous size is needed to certify the critical residue. -/
theorem L_critical_of_previous {n r : Nat} (hn : 4 ≤ n)
    (hδ : (n + r) % 3 = 0) (hK : KLower (n - 1)) :
    L n r = 3 * n - 6 := by
  have hk : knuthK n r = 3 * n - 6 := by
    simp [knuthK, knuthDelta, hδ]
    omega
  apply Nat.le_antisymm
  · simpa only [hk] using KnuthUpper.L_le_knuthK n r (by omega)
  · exact L_ge_previous hn hK r

/-- All residues at seven inputs require at least fifteen gates. -/
theorem L_7_lower (r : Nat) : 15 ≤ L 7 r :=
  L_ge_previous (n := 7) (by omega) KnuthSixFinal.kLower_six r

/-- Every critical residue at seven inputs has exact complexity fifteen. -/
theorem L_7_critical (r : Nat) (hδ : (7 + r) % 3 = 0) : L 7 r = 15 :=
  L_critical_of_previous (by omega) hδ KnuthSixFinal.kLower_six

theorem L_7_2 : L 7 2 = 15 :=
  L_7_critical 2 (by omega)

#print axioms b2_size_ge_previous
#print axioms L_ge_previous
#print axioms L_critical_of_previous
#print axioms L_7_lower
#print axioms L_7_critical
#print axioms L_7_2

end KnuthSevenCritical
