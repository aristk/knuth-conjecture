import KnuthConjecture.Small.L4R1Counting

set_option autoImplicit false
namespace L4R1Complete
open R1Star
open CircuitTwoBadBridge
open L4R1Extraction
open L4R1Counting
open L4GraphReducedMinimal
open L4MODGraphProfile
open L4Canonical

theorem d1_flag_formula (c : Circuit) :
    L4Parity.d1 c =
      (if inpOutDeg c 0 = 1 then 1 else 0) +
      (if inpOutDeg c 1 = 1 then 1 else 0) +
      (if inpOutDeg c 2 = 1 then 1 else 0) +
      (if inpOutDeg c 3 = 1 then 1 else 0) := by
  have hrange : List.range 4 = [0, 1, 2, 3] := by
    decide
  by_cases h0 : inpOutDeg c 0 = 1 <;>
    by_cases h1 : inpOutDeg c 1 = 1 <;>
    by_cases h2 : inpOutDeg c 2 = 1 <;>
    by_cases h3 : inpOutDeg c 3 = 1 <;>
    simp [L4Parity.d1, hrange, h0, h1, h2, h3]

theorem r1_degree_one_branching_MOD3_4
    (r : Nat)
    (hr : r < 3)
    (c : Circuit)
    (hmin :
      LengthMinimalFor (MOD 3 r 4) c) :
    L4Parity.d1 c ≤ L4Parity.BX c + 1 := by
  have hwf : WF c := by
    simpa [WF] using hmin.wf
  by_cases h0 : inpOutDeg c 0 = 1
  ·
    by_cases h1 : inpOutDeg c 1 = 1
    ·
      by_cases h2 : inpOutDeg c 2 = 1
      ·
        by_cases h3 : inpOutDeg c 3 = 1
        ·
          have hgood :=
            four_degree_one_have_three_good
              r hr c hmin h0 h1 h2 h3
          have hBX : 3 ≤ L4Parity.BX c := by
            rcases hgood with h | h | h | h <;>
              exact
                BX_ge_three_of_three_good
                  r hr c hmin.computes hwf
                  (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega)
                  h.1 h.2.1 h.2.2
          have hd1 :
              L4Parity.d1 c = 4 := by
            unfold L4Parity.d1
            have hrange : List.range 4 = [0, 1, 2, 3] := by
              decide
            rw [hrange]
            simp [h0, h1, h2, h3]
          omega
        ·
          have hgood :=
            three_degree_one_have_two_good
              r hr c hmin
              (i := 0) (j := 1) (k := 2)
              (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
              h0 h1 h2
          have hBX : 2 ≤ L4Parity.BX c := by
            rcases hgood with h | h | h <;>
              exact
                BX_ge_two_of_two_good
                  r hr c hmin.computes hwf
                  (by omega) (by omega) (by omega)
                  h.1 h.2
          have hd1 :
              L4Parity.d1 c = 3 := by
            rw [d1_flag_formula]
            simp [h0, h1, h2, h3]
          omega
      ·
        by_cases h3 : inpOutDeg c 3 = 1
        ·
          have hgood :=
            three_degree_one_have_two_good
              r hr c hmin
              (i := 0) (j := 1) (k := 3)
              (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
              h0 h1 h3
          have hBX : 2 ≤ L4Parity.BX c := by
            rcases hgood with h | h | h <;>
              exact
                BX_ge_two_of_two_good
                  r hr c hmin.computes hwf
                  (by omega) (by omega) (by omega)
                  h.1 h.2
          have hd1 :
              L4Parity.d1 c = 3 := by
            rw [d1_flag_formula]
            simp [h0, h1, h2, h3]
          omega
        ·
          have hgood :=
            two_degree_one_have_good
              r hr c hmin
              (i := 0) (j := 1)
              (by omega) (by omega) (by omega)
              h0 h1
          have hBX : 1 ≤ L4Parity.BX c := by
            rcases hgood with hg | hg <;> exact BX_ge_one_of_good c hg
          have hd1 :
              L4Parity.d1 c = 2 := by
            rw [d1_flag_formula]
            simp [h0, h1, h2, h3]
          omega
    ·
      by_cases h2 : inpOutDeg c 2 = 1
      ·
        by_cases h3 : inpOutDeg c 3 = 1
        ·
          have hgood :=
            three_degree_one_have_two_good
              r hr c hmin
              (i := 0) (j := 2) (k := 3)
              (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
              h0 h2 h3
          have hBX : 2 ≤ L4Parity.BX c := by
            rcases hgood with h | h | h <;>
              exact
                BX_ge_two_of_two_good
                  r hr c hmin.computes hwf
                  (by omega) (by omega) (by omega)
                  h.1 h.2
          have hd1 :
              L4Parity.d1 c = 3 := by
            rw [d1_flag_formula]
            simp [h0, h1, h2, h3]
          omega
        ·
          have hgood :=
            two_degree_one_have_good
              r hr c hmin
              (i := 0) (j := 2)
              (by omega) (by omega) (by omega)
              h0 h2
          have hBX : 1 ≤ L4Parity.BX c := by
            rcases hgood with hg | hg <;> exact BX_ge_one_of_good c hg
          have hd1 :
              L4Parity.d1 c = 2 := by
            rw [d1_flag_formula]
            simp [h0, h1, h2, h3]
          omega
      ·
        by_cases h3 : inpOutDeg c 3 = 1
        ·
          have hgood :=
            two_degree_one_have_good
              r hr c hmin
              (i := 0) (j := 3)
              (by omega) (by omega) (by omega)
              h0 h3
          have hBX : 1 ≤ L4Parity.BX c := by
            rcases hgood with hg | hg <;> exact BX_ge_one_of_good c hg
          have hd1 :
              L4Parity.d1 c = 2 := by
            rw [d1_flag_formula]
            simp [h0, h1, h2, h3]
          omega
        ·
          have hd1 :
              L4Parity.d1 c = 1 := by
            rw [d1_flag_formula]
            simp [h0, h1, h2, h3]
          omega
  ·
    by_cases h1 : inpOutDeg c 1 = 1
    ·
      by_cases h2 : inpOutDeg c 2 = 1
      ·
        by_cases h3 : inpOutDeg c 3 = 1
        ·
          have hgood :=
            three_degree_one_have_two_good
              r hr c hmin
              (i := 1) (j := 2) (k := 3)
              (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
              h1 h2 h3
          have hBX : 2 ≤ L4Parity.BX c := by
            rcases hgood with h | h | h <;>
              exact
                BX_ge_two_of_two_good
                  r hr c hmin.computes hwf
                  (by omega) (by omega) (by omega)
                  h.1 h.2
          have hd1 :
              L4Parity.d1 c = 3 := by
            rw [d1_flag_formula]
            simp [h0, h1, h2, h3]
          omega
        ·
          have hgood :=
            two_degree_one_have_good
              r hr c hmin
              (i := 1) (j := 2)
              (by omega) (by omega) (by omega)
              h1 h2
          have hBX : 1 ≤ L4Parity.BX c := by
            rcases hgood with hg | hg <;> exact BX_ge_one_of_good c hg
          have hd1 :
              L4Parity.d1 c = 2 := by
            rw [d1_flag_formula]
            simp [h0, h1, h2, h3]
          omega
      ·
        by_cases h3 : inpOutDeg c 3 = 1
        ·
          have hgood :=
            two_degree_one_have_good
              r hr c hmin
              (i := 1) (j := 3)
              (by omega) (by omega) (by omega)
              h1 h3
          have hBX : 1 ≤ L4Parity.BX c := by
            rcases hgood with hg | hg <;> exact BX_ge_one_of_good c hg
          have hd1 :
              L4Parity.d1 c = 2 := by
            rw [d1_flag_formula]
            simp [h0, h1, h2, h3]
          omega
        ·
          have hd1 :
              L4Parity.d1 c = 1 := by
            rw [d1_flag_formula]
            simp [h0, h1, h2, h3]
          omega
    ·
      by_cases h2 : inpOutDeg c 2 = 1
      ·
        by_cases h3 : inpOutDeg c 3 = 1
        ·
          have hgood :=
            two_degree_one_have_good
              r hr c hmin
              (i := 2) (j := 3)
              (by omega) (by omega) (by omega)
              h2 h3
          have hBX : 1 ≤ L4Parity.BX c := by
            rcases hgood with hg | hg <;> exact BX_ge_one_of_good c hg
          have hd1 :
              L4Parity.d1 c = 2 := by
            rw [d1_flag_formula]
            simp [h0, h1, h2, h3]
          omega
        ·
          have hd1 :
              L4Parity.d1 c = 1 := by
            rw [d1_flag_formula]
            simp [h0, h1, h2, h3]
          omega
      ·
        by_cases h3 : inpOutDeg c 3 = 1
        ·
          have hd1 :
              L4Parity.d1 c = 1 := by
            rw [d1_flag_formula]
            simp [h0, h1, h2, h3]
          omega
        ·
          have hd1 :
              L4Parity.d1 c = 0 := by
            rw [d1_flag_formula]
            simp [h0, h1, h2, h3]
          omega

theorem lengthMinimal_MOD3_4_ge_six
    (r : Nat)
    (hr : r < 3)
    (c : Circuit)
    (hmin :
      LengthMinimalFor (MOD 3 r 4) c) :
    6 ≤ c.length := by
  exact
    actual_g4_size_lower_bound_of_lengthMinimal_MOD3_4
      r hr c hmin
      (r1_degree_one_branching_MOD3_4
        r hr c hmin)

theorem exists_lengthMinimalFor_of_witness
    (f : (Nat → Bool) → Bool)
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x = f x) :
    ∃ d : Circuit,
      LengthMinimalFor f d ∧
      d.length ≤ c.length := by
  let P : Nat → Prop :=
    fun k =>
      ∃ d : Circuit,
        WFFrom 0 d ∧
        (∀ x : Nat → Bool,
          circuitOutput d x = f x) ∧
        d.length = k
  have hc : P c.length := by
    exact ⟨c, hwf, hcomp, rfl⟩
  obtain ⟨m, hm, hminimal⟩ :=
    exists_min_of_witness P c.length hc
  rcases hm with
    ⟨d, hwfD, hcompD, hlenD⟩
  have hdc : d.length ≤ c.length := by
    rw [hlenD]
    exact hminimal c.length hc
  have hminD : LengthMinimalFor f d := by
    refine
      { wf := hwfD
        computes := hcompD
        minimal := ?_ }
    intro e hwfE hcompE
    have he : P e.length := by
      exact ⟨e, hwfE, hcompE, rfl⟩
    have hme := hminimal e.length he
    simpa [hlenD] using hme
  exact ⟨d, hminD, hdc⟩

theorem MOD3_4_gate_lower_bound
    (r : Nat)
    (hr : r < 3)
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          MOD 3 r 4 x) :
    6 ≤ c.length := by
  obtain ⟨d, hmin, hdc⟩ :=
    exists_lengthMinimalFor_of_witness
      (MOD 3 r 4) c hwf hcomp
  have hd6 :
      6 ≤ d.length :=
    lengthMinimal_MOD3_4_ge_six
      r hr d hmin
  omega

end L4R1Complete
