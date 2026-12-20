import KnuthConjecture.Complement
import KnuthConjecture.Network.Transfer

/-! # Reduction of the exact count to the equality case -/

set_option autoImplicit false

namespace KnuthConjecture

/-- The assertion includes the lower bound and a matching circuit. -/
def Conjecture : Prop := ∀ n r, Minimum n r (predicted n r)

theorem conjecture_iff : Conjecture ↔ KnuthEquality.Knuth := by
  constructor
  · intro h n hn r
    have e := complexity_eq_iff.mpr (h n r)
    rwa [complexity_eq_L (by omega), predicted_eq hn] at e
  · intro h n r
    exact minimum_iff.mpr (KnuthEquality.all_lengths h n r)

#print axioms conjecture_iff

/-- For n ≥ 7 it suffices to classify normalized circuits of exactly 3n − 6 gates. -/
theorem conjecture_iff_cube : Conjecture ↔ KnuthEquality.CubeStep :=
  conjecture_iff.trans KnuthEquality.knuth_iff_cube

#print axioms conjecture_iff_cube

theorem conjecture_of_network (h : KnuthNet.NetworkStep) : Conjecture :=
  conjecture_iff.mpr (KnuthNet.knuth_of_network h)

#print axioms conjecture_of_network

open KnuthMenu KnuthGeneral L4GraphReducedMinimal

/-- The noncritical residue with n + r congruent to one. -/
def representative (n : Nat) := (2 * n + 1) % 3

theorem representative_class (n : Nat) : (n + representative n) % 3 = 1 := by
  unfold representative
  omega

#print axioms representative_class

theorem noncritical_eq {n r : Nat} (h : (n + r) % 3 ≠ 0) :
    complexity n r = complexity n (representative n) := by
  have := representative_class n
  by_cases h1 : (n + r) % 3 = 1
  · exact complexity_residue (by omega)
  exact complexity_complement (by omega)

#print axioms noncritical_eq

/-- The possible first failure, up to simultaneous complementation of all inputs. -/
structure Candidate (n : Nat) (c : Circuit) : Prop where
  length_ge : 7 ≤ n
  previous : KBelow n
  minimal : LengthMinimalFor (MOD 3 (representative n) n) c
  size : c.length = 3 * n - 6
  nonlinear : n - 1 ≤ Acount c
  linear : Xcount c ≤ 2 * n - 5
  input_degree : ∀ i, i < n → inpOutDeg c i = 1 ∨ inpOutDeg c i = 2
  repeated : ∃ i, i < n ∧ inpOutDeg c i = 2 ∧ refsInpB (c.getD 0 GATE_DEFAULT) i = true

private theorem candidate_of_failure {n r : Nat} (hn : 7 ≤ n) (hprev : KBelow n)
    (hδ : (n + r) % 3 ≠ 0) {c : Circuit} (hw : WFFrom 0 c)
    (hc : ∀ x, circuitOutput c x = MOD 3 r n x) (hlt : c.length < knuthK n r) :
    ∃ d : Circuit, Candidate n d := by
  have hr := representative_class n
  have hrep : (n + representative n) % 3 ≠ 0 := by omega
  have hsize : c.length < knuthK n (representative n) := by
    simpa [knuthK, knuthDelta, hδ, hrep] using hlt
  obtain ⟨d, hd, he, hl⟩ : ∃ d : Circuit, WFFrom 0 d ∧
      (∀ x, circuitOutput d x = MOD 3 (representative n) n x) ∧ d.length = c.length := by
    by_cases h : (n + r) % 3 = 1
    · refine ⟨c, hw, fun x => ?_, rfl⟩
      rw [hc]
      simp only [MOD, show r % 3 = representative n % 3 by omega]
    exact complement_circuit (by omega) hw hc
  obtain ⟨e, hm, hs⟩ := L4R1Complete.exists_lengthMinimalFor_of_witness _ d hd he
  obtain ⟨hg, _, ha, hx, hi, hj⟩ := counterexample_structure_ih
    (by omega) hrep hprev hm (by omega)
  exact ⟨e, hn, hprev, hm, hg, ha, hx, hi, hj⟩

#print axioms candidate_of_failure

theorem conjecture_iff_no_candidate :
    Conjecture ↔ ∀ (n : Nat) (c : Circuit), ¬ Candidate n c := by
  constructor
  · intro h n c k
    have := conjecture_iff_cube.mp h n k.length_ge (representative n) c
      k.minimal.wf k.minimal.computes k.size
    have := representative_class n
    omega
  intro h
  apply conjecture_iff.mpr
  apply knuth_all_of_delta_zero_ih
  intro n hn hprev
  by_cases h6 : n = 6
  · subst n
    exact KnuthSixFinal.menuStepDeltaZero_six
  intro r hδ c hm hlt
  obtain ⟨d, hd⟩ := candidate_of_failure (by omega) hprev hδ hm.wf hm.computes hlt
  exact (h n d hd).elim

#print axioms conjecture_iff_no_candidate

end KnuthConjecture
