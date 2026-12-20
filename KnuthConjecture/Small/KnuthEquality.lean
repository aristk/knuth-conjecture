import KnuthConjecture.Network.Chart
import KnuthConjecture.Small.KnuthSevenCritical
import KnuthConjecture.Small.KnuthTiny

set_option autoImplicit false

/-!
# Reduction to equality on triangle-free lists

For the independent cube, the lower bound in the previous dimension
already rules out sizes below 3n - 6. Thus only the equality assertion
from the joint induction is needed in the final transfer. Clamping
arbitrary extra inputs preserves the size and the answer. Essentiality
ensures the read count in the chart is exactly n.
-/

namespace KnuthEquality

open ValidateWeightedGENormalization (referencesInput)
open KnuthMenu KnuthChart KnuthSpectrum

/-- No three of the available real forms sum to zero. Repetitions
cannot witness a triangle since all the forms are nonzero. -/
def TriangleFree (σ : State145) : Prop :=
  ∀ i ∈ σ.Re, ∀ j ∈ σ.Re, ∀ k ∈ σ.Re,
    ∃ p ∈ σ.Fp, xor (σ.dir p i) (σ.dir p j) ≠ σ.dir p k

/-- The triangle-free conclusion of assertion P. -/
def Balanced (σ : State145) : Prop :=
  Critical σ.Fp.length (spec σ)

def Tight (σ : State145) : Prop :=
  16 ≤ phi11 σ ∧ pot11 σ = 6

/-- A sufficient portion of P for the transfer to the cube. -/
def EqualityStep : Prop :=
  ∀ σ : State145, Inst37 σ → Tight σ → TriangleFree σ → Balanced σ

/-- A full independent cube with an arbitrary choice of output residue. -/
def cube (n r : Nat) (c : Circuit) : State145 :=
  fullState145 (clampInputs n c) (fun _ => false) r (fun _ => false) n

theorem cube_correct {n r : Nat} {c : Circuit}
    (hc : ∀ x, circuitOutput c x = MOD 3 r n x) :
    CorrectOn (fun _ => false) r (List.range n) (clampInputs n c) := by
  apply correctOn_clampInputs
  intro x
  rw [hc, GMOD3_eq_MODOver_of_sign_false _ _ _ _ (by simp)]
  rfl

#print axioms cube_correct

theorem cube_inst {n r : Nat} (hn : 2 ≤ n) {c : Circuit} (hw : WFFrom 0 c)
    (hc : ∀ x, circuitOutput c x = MOD 3 r n x) : Inst37 (cube n r c) :=
  inst37_fullState n hn _ _ _ _ (WFFrom_clampInputs n 0 c hw)
    (inputsInUniverse_clampInputs n c)
    (CorrectOnCoset_of_CorrectOn _ _ _ _ _ _ (cube_correct hc))

#print axioms cube_inst

theorem cube_triangleFree (n r : Nat) (c : Circuit) : TriangleFree (cube n r c) := by
  intro i hi j hj k hk
  by_cases e : j = k
  · subst k
    exact ⟨i, hi, by simp [cube, fullState145, unitDir]⟩
  by_cases h : i = k
  · subst k
    exact ⟨j, hj, by simp [cube, fullState145, unitDir]⟩
  exact ⟨k, hk, by simp [cube, fullState145, unitDir, h, e]⟩

#print axioms cube_triangleFree

theorem all_read {n r : Nat} (hn : 2 ≤ n) {c : Circuit}
    (hc : ∀ x, circuitOutput c x = MOD 3 r n x) :
    ∀ i ∈ List.range n, referencesInput c i = true := by
  intro i hi
  apply Classical.byContradiction
  intro h
  obtain ⟨x, y, he, hd⟩ := KnuthMenuLemmas.MOD3_essential r n i hn (List.mem_range.mp hi)
  apply hd
  rw [← hc, ← hc]
  exact circuitOutput_congr37 _ _ _ (fun j hj => he j (fun e => h (e ▸ hj)))

#print axioms all_read

theorem cube_reads {n r : Nat} (hn : 2 ≤ n) {c : Circuit}
    (hc : ∀ x, circuitOutput c x = MOD 3 r n x) : reads145 (cube n r c) = n := by
  have hc' : ∀ x, circuitOutput (clampInputs n c) x = MOD 3 r n x := by
    intro x
    rw [cube_correct hc x, GMOD3_eq_MODOver_of_sign_false _ _ _ _ (by simp)]
    rfl
  change ((List.range n).filter (referencesInput (clampInputs n c))).length = _
  rw [List.filter_eq_self.mpr (all_read hn hc'), List.length_range]

#print axioms cube_reads

theorem cube_phi (n r : Nat) (c : Circuit) : phi11 (cube n r c) = 4 * (n : Int) := by
  simp [cube, fullState145, phi11, aux145]
  omega

#print axioms cube_phi

theorem cube_tight {n r : Nat} (hn : 4 ≤ n) {c : Circuit}
    (hc : ∀ x, circuitOutput c x = MOD 3 r n x) (hg : c.length = 3 * n - 6) :
    Tight (cube n r c) := by
  unfold Tight pot11 vWeight37
  rw [cube_phi, cube_reads (by omega) hc]
  have hlen : (cube n r c).c.length = c.length := clampInputs_length n c
  omega

#print axioms cube_tight

theorem cube_c0 {n r : Nat} {c : Circuit} (hi : Inst37 (cube n r c)) :
    spec (cube n r c) (zerosM145 (cube n r c).Fp.length) = -((n : Int) + r) := by
  rw [c0 (inst11_of_inst37 hi)]
  have sum (xs : List Nat) : (xs.map (wt37 (fun _ => false))).sum = (xs.length : Int) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      change 1 + _ = _
      omega
  change -(((List.range n).map (wt37 (fun _ => false))).sum + (r : Int)) = _
  rw [sum, List.length_range]

#print axioms cube_c0

theorem cube_balance {n r : Nat} {c : Circuit} (hi : Inst37 (cube n r c))
    (h : Balanced (cube n r c)) : (n + r) % 3 = 0 := by
  have he := h.1
  rw [cube_c0 hi] at he
  omega

#print axioms cube_balance

/-- The equality statement just on full cubes is equivalent to all exact values. -/
def CubeStep : Prop :=
  ∀ n, 7 ≤ n → ∀ r (c : Circuit), WFFrom 0 c →
    (∀ x, circuitOutput c x = MOD 3 r n x) →
    c.length = 3 * n - 6 → (n + r) % 3 = 0

def Knuth : Prop := ∀ n, 3 ≤ n → ∀ r, L n r = knuthK n r

theorem cube_of_equality (h : EqualityStep) : CubeStep := by
  intro n hn r c hw hc hg
  have hi := cube_inst (by omega) hw hc
  exact cube_balance hi (h _ hi (cube_tight (by omega) hc hg) (cube_triangleFree n r c))

#print axioms cube_of_equality

theorem knuth_of_cube (h : CubeStep) : Knuth := by
  apply KnuthGeneral.knuth_all_of_delta_zero_ih
  intro n hn hIH
  by_cases h6 : n = 6
  · subst n
    exact KnuthSixFinal.menuStepDeltaZero_six
  intro r hδ c hm hlt
  have hg := (KnuthGeneral.counterexample_structure_ih (by omega) hδ hIH hm hlt).1
  exact False.elim (hδ (h n (by omega) r c hm.wf hm.computes hg))

#print axioms knuth_of_cube

theorem knuth_iff_cube : Knuth ↔ CubeStep := by
  refine ⟨?_, knuth_of_cube⟩
  intro h n hn r c hw hc hg
  obtain ⟨C, hwf, hcomp⟩ := KnuthTiny.witness n r
  have hlo := (L_spec n r C hwf hcomp).1 (unembed c) (unembed_wf c (by omega) hw)
    (fun x => by rw [unembed_output c (by omega)]; exact hc x)
  rw [h n (by omega) r, unembed_length, knuthK, knuthDelta] at hlo
  split at hlo <;> omega

#print axioms knuth_iff_cube

theorem knuth_of_equality (h : EqualityStep) : Knuth :=
  knuth_of_cube (cube_of_equality h)

#print axioms knuth_of_equality

def formula (n r : Nat) : Nat := if n ≤ 1 then 0 else if n = 2 then 1 else knuthK n r

theorem all_lengths (h : Knuth) (n r : Nat) : KnuthTiny.Exact n r (formula n r) := by
  rcases show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega with rfl | rfl | rfl | hn
  · exact KnuthTiny.exact_zero r
  · exact KnuthTiny.exact_one r
  · exact KnuthTiny.exact_two r
  · apply (KnuthTiny.exact_iff (by omega)).2
    simpa [formula, show ¬ n ≤ 1 by omega, show n ≠ 2 by omega] using h n hn r

#print axioms all_lengths

theorem formula_of_equality (h : EqualityStep) (n r : Nat) :
    KnuthTiny.LFree n r = formula n r :=
  (KnuthTiny.LFree_spec n r).unique (all_lengths (knuth_of_equality h) n r)

#print axioms formula_of_equality

end KnuthEquality
