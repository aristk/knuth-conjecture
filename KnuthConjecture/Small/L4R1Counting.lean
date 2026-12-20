import KnuthConjecture.Small.L4R1GoodCollision

set_option autoImplicit false
namespace L4R1Counting
open R1Star
open CircuitTwoBadBridge
open L4R1PairView
open L4R1Extraction
open L4R1GoodCollision
open L4GraphReducedMinimal
open L4ActualGraphCounts

def bxPositions (c : Circuit) : List Nat :=
  (List.range c.length).filter
    (fun k =>
      L4Parity.isXorGateB
          (c.getD k GATE_DEFAULT) &&
        decide (2 ≤ gateOutDeg c k))

theorem bxPositions_length
    (c : Circuit) :
    (bxPositions c).length = L4Parity.BX c := by rfl

theorem good_branch_mem_bxPositions
    (c : Circuit)
    {i p : Nat}
    (bias : Bool)
    (_P : PrivateXorInto c i p)
    (hp : p < c.length)
    (hfn :
      (c.getD p GATE_DEFAULT).fn =
        GateFn.xorLike bias)
    (hdeg : 2 ≤ gateOutDeg c p) :
    p ∈ bxPositions c := by
  unfold bxPositions
  have hfn' :
      ((c[p]?).getD GATE_DEFAULT).fn =
        GateFn.xorLike bias := by
    simpa only [List.getD_eq_getElem?_getD] using hfn
  have hxor :
      L4Parity.isXorGateB ((c[p]?).getD GATE_DEFAULT) = true := by
    simp [L4Parity.isXorGateB, hfn']
  have hdeg' : decide (2 ≤ gateOutDeg c p) = true := by
    simp [hdeg]
  apply List.mem_filter.2
  constructor
  · simp [hp]
  · simp [L4Parity.isXorGateB, hfn', hdeg']

theorem list_length_ge_one_of_mem
    {α : Type}
    {xs : List α} {a : α}
    (ha : a ∈ xs) :
    1 ≤ xs.length := by
  cases xs with
  | nil =>
      simp at ha
  | cons x xs =>
      simp

theorem list_length_ge_two_of_mem_ne
    {α : Type}
    {xs : List α} {a b : α}
    (ha : a ∈ xs)
    (hb : b ∈ xs)
    (hab : a ≠ b) :
    2 ≤ xs.length := by
  cases xs with
  | nil =>
      simp at ha
  | cons x xs =>
      cases xs with
      | nil =>
          simp at ha hb
          exact False.elim (hab (ha.trans hb.symm))
      | cons y ys =>
          simp

theorem list_length_ge_three_of_mem_pairwise
    {α : Type}
    {xs : List α} {a b c : α}
    (ha : a ∈ xs)
    (hb : b ∈ xs)
    (hc : c ∈ xs)
    (hab : a ≠ b)
    (hac : a ≠ c)
    (hbc : b ≠ c) :
    3 ≤ xs.length := by
  cases xs with
  | nil =>
      simp at ha
  | cons x xs =>
      cases xs with
      | nil =>
          simp at ha hb
          exact False.elim (hab (ha.trans hb.symm))
      | cons y ys =>
          cases ys with
          | nil =>
              simp at ha hb hc
              rcases ha with ha | ha
              · rcases hb with hb | hb
                · exact False.elim (hab (ha.trans hb.symm))
                · rcases hc with hc | hc
                  · exact False.elim (hac (ha.trans hc.symm))
                  · exact False.elim (hbc (hb.trans hc.symm))
              · rcases hb with hb | hb
                · rcases hc with hc | hc
                  · exact False.elim (hbc (hb.trans hc.symm))
                  · exact False.elim (hac (ha.trans hc.symm))
                · exact False.elim (hab (ha.trans hb.symm))
          | cons z zs =>
              simp

theorem bad_inputs_eq_MOD3_4
    (r : Nat) (hr : r < 3)
    (c : Circuit)
    (hmin :
      LengthMinimalFor (MOD 3 r 4) c)
    {i j : Nat}
    (hi : i < 4)
    (hj : j < 4)
    (Bi : BadWitness c i)
    (Bj : BadWitness c j) :
    i = j := by
  by_cases hij : i = j
  · exact hij
  · let D :=
      MOD3PairViewData.of_computes
        r hr c hmin.computes
        hi hj hij
    have hwf : WF c := by
      simpa [WF] using hmin.wf
    exact
      False.elim
        (two_bad_impossible_from_circuit
          c hwf hij D.view Bi Bj
          D.left D.middle)

theorem degree_one_good_or_bad'
    (r : Nat) (hr : r < 3)
    (c : Circuit)
    (hmin :
      LengthMinimalFor (MOD 3 r 4) c)
    {i : Nat}
    (hi : i < 4)
    (hinput : inpOutDeg c i = 1) :
    HasGoodBranch c i ∨
      ∃ _B : BadWitness c i, True := by
  cases degree_one_good_or_bad
      r hr c hmin hi hinput with
  | inl hgood =>
      exact Or.inl hgood
  | inr hbad =>
      cases hbad with
      | intro B =>
          exact Or.inr ⟨B, trivial⟩

theorem two_degree_one_have_good
    (r : Nat) (hr : r < 3)
    (c : Circuit)
    (hmin :
      LengthMinimalFor (MOD 3 r 4) c)
    {i j : Nat}
    (hi : i < 4)
    (hj : j < 4)
    (hij : i ≠ j)
    (hdi : inpOutDeg c i = 1)
    (hdj : inpOutDeg c j = 1) :
    HasGoodBranch c i ∨
      HasGoodBranch c j := by
  rcases degree_one_good_or_bad'
      r hr c hmin hi hdi with
    hgi | ⟨Bi, _⟩
  · exact Or.inl hgi
  · rcases degree_one_good_or_bad'
        r hr c hmin hj hdj with
      hgj | ⟨Bj, _⟩
    · exact Or.inr hgj
    · exact False.elim
        (hij
          (bad_inputs_eq_MOD3_4
            r hr c hmin hi hj Bi Bj))

theorem three_degree_one_have_two_good
    (r : Nat) (hr : r < 3)
    (c : Circuit)
    (hmin :
      LengthMinimalFor (MOD 3 r 4) c)
    {i j k : Nat}
    (hi : i < 4)
    (hj : j < 4)
    (hk : k < 4)
    (hij : i ≠ j)
    (hik : i ≠ k)
    (hjk : j ≠ k)
    (hdi : inpOutDeg c i = 1)
    (hdj : inpOutDeg c j = 1)
    (hdk : inpOutDeg c k = 1) :
    (HasGoodBranch c i ∧ HasGoodBranch c j) ∨
    (HasGoodBranch c i ∧ HasGoodBranch c k) ∨
    (HasGoodBranch c j ∧ HasGoodBranch c k) := by
  rcases degree_one_good_or_bad'
      r hr c hmin hi hdi with
    hgi | ⟨Bi, _⟩
  · rcases degree_one_good_or_bad'
        r hr c hmin hj hdj with
      hgj | ⟨Bj, _⟩
    · exact Or.inl ⟨hgi, hgj⟩
    · rcases degree_one_good_or_bad'
          r hr c hmin hk hdk with
        hgk | ⟨Bk, _⟩
      · exact Or.inr (Or.inl ⟨hgi, hgk⟩)
      · exact False.elim
          (hjk
            (bad_inputs_eq_MOD3_4
              r hr c hmin hj hk Bj Bk))
  · rcases degree_one_good_or_bad'
        r hr c hmin hj hdj with
      hgj | ⟨Bj, _⟩
    · rcases degree_one_good_or_bad'
          r hr c hmin hk hdk with
        hgk | ⟨Bk, _⟩
      · exact Or.inr (Or.inr ⟨hgj, hgk⟩)
      · exact False.elim
          (hik
            (bad_inputs_eq_MOD3_4
              r hr c hmin hi hk Bi Bk))
    · exact False.elim
        (hij
          (bad_inputs_eq_MOD3_4
            r hr c hmin hi hj Bi Bj))

theorem four_degree_one_have_three_good
    (r : Nat) (hr : r < 3)
    (c : Circuit)
    (hmin :
      LengthMinimalFor (MOD 3 r 4) c)
    (hd0 : inpOutDeg c 0 = 1)
    (hd1 : inpOutDeg c 1 = 1)
    (hd2 : inpOutDeg c 2 = 1)
    (hd3 : inpOutDeg c 3 = 1) :
    (HasGoodBranch c 0 ∧
      HasGoodBranch c 1 ∧
      HasGoodBranch c 2) ∨
    (HasGoodBranch c 0 ∧
      HasGoodBranch c 1 ∧
      HasGoodBranch c 3) ∨
    (HasGoodBranch c 0 ∧
      HasGoodBranch c 2 ∧
      HasGoodBranch c 3) ∨
    (HasGoodBranch c 1 ∧
      HasGoodBranch c 2 ∧
      HasGoodBranch c 3) := by
  rcases degree_one_good_or_bad'
      r hr c hmin (i := 0) (by omega) hd0 with
    hg0 | ⟨B0, _⟩
  · rcases degree_one_good_or_bad'
        r hr c hmin (i := 1) (by omega) hd1 with
      hg1 | ⟨B1, _⟩
    · rcases degree_one_good_or_bad'
          r hr c hmin (i := 2) (by omega) hd2 with
        hg2 | ⟨B2, _⟩
      · exact Or.inl ⟨hg0, hg1, hg2⟩
      · rcases degree_one_good_or_bad'
            r hr c hmin (i := 3) (by omega) hd3 with
          hg3 | ⟨B3, _⟩
        · exact Or.inr (Or.inl ⟨hg0, hg1, hg3⟩)
        · exact False.elim
            ((by omega : (2 : Nat) ≠ 3)
              (bad_inputs_eq_MOD3_4
                r hr c hmin
                (by omega) (by omega) B2 B3))
    · rcases degree_one_good_or_bad'
          r hr c hmin (i := 2) (by omega) hd2 with
        hg2 | ⟨B2, _⟩
      · rcases degree_one_good_or_bad'
            r hr c hmin (i := 3) (by omega) hd3 with
          hg3 | ⟨B3, _⟩
        · exact Or.inr (Or.inr
            (Or.inl ⟨hg0, hg2, hg3⟩))
        · exact False.elim
            ((by omega : (1 : Nat) ≠ 3)
              (bad_inputs_eq_MOD3_4
                r hr c hmin
                (by omega) (by omega) B1 B3))
      · exact False.elim
          ((by omega : (1 : Nat) ≠ 2)
            (bad_inputs_eq_MOD3_4
              r hr c hmin
              (by omega) (by omega) B1 B2))
  · rcases degree_one_good_or_bad'
        r hr c hmin (i := 1) (by omega) hd1 with
      hg1 | ⟨B1, _⟩
    · rcases degree_one_good_or_bad'
          r hr c hmin (i := 2) (by omega) hd2 with
        hg2 | ⟨B2, _⟩
      · rcases degree_one_good_or_bad'
            r hr c hmin (i := 3) (by omega) hd3 with
          hg3 | ⟨B3, _⟩
        · exact Or.inr (Or.inr
            (Or.inr ⟨hg1, hg2, hg3⟩))
        · exact False.elim
            ((by omega : (0 : Nat) ≠ 3)
              (bad_inputs_eq_MOD3_4
                r hr c hmin
                (by omega) (by omega) B0 B3))
      · exact False.elim
          ((by omega : (0 : Nat) ≠ 2)
            (bad_inputs_eq_MOD3_4
              r hr c hmin
              (by omega) (by omega) B0 B2))
    · exact False.elim
        ((by omega : (0 : Nat) ≠ 1)
          (bad_inputs_eq_MOD3_4
            r hr c hmin
            (by omega) (by omega) B0 B1))

theorem BX_ge_one_of_good
    (c : Circuit)
    {i : Nat}
    (hgood : HasGoodBranch c i) :
    1 ≤ L4Parity.BX c := by
  rcases hgood with
    ⟨p, bias, P, hp, hfn, hdeg⟩
  have hmem :=
    good_branch_mem_bxPositions
      c bias P hp hfn hdeg
  rw [← bxPositions_length c]
  exact list_length_ge_one_of_mem hmem

theorem BX_ge_two_of_two_good
    (r : Nat) (hr : r < 3)
    (c : Circuit)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          MOD 3 r 4 x)
    (hwf : WF c)
    {i j : Nat}
    (hi : i < 4)
    (hj : j < 4)
    (hij : i ≠ j)
    (hgi : HasGoodBranch c i)
    (hgj : HasGoodBranch c j) :
    2 ≤ L4Parity.BX c := by
  rcases hgi with
    ⟨p, bi, Pi, hp, hfni, hdegi⟩
  rcases hgj with
    ⟨q, bj, Pj, hq, hfnj, hdegj⟩
  have hpq :
      p ≠ q :=
    good_branch_positions_distinct
      r hr c hcomp hwf
      hi hj hij
      ⟨bi, Pi, hp, hfni, hdegi⟩
      ⟨bj, Pj, hq, hfnj, hdegj⟩
  have hpmem :=
    good_branch_mem_bxPositions
      c bi Pi hp hfni hdegi
  have hqmem :=
    good_branch_mem_bxPositions
      c bj Pj hq hfnj hdegj
  rw [← bxPositions_length c]
  exact
    list_length_ge_two_of_mem_ne
      hpmem hqmem hpq

theorem BX_ge_three_of_three_good
    (r : Nat) (hr : r < 3)
    (c : Circuit)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          MOD 3 r 4 x)
    (hwf : WF c)
    {i j k : Nat}
    (hi : i < 4)
    (hj : j < 4)
    (hk : k < 4)
    (hij : i ≠ j)
    (hik : i ≠ k)
    (hjk : j ≠ k)
    (hgi : HasGoodBranch c i)
    (hgj : HasGoodBranch c j)
    (hgk : HasGoodBranch c k) :
    3 ≤ L4Parity.BX c := by
  rcases hgi with
    ⟨p, bi, Pi, hp, hfni, hdegi⟩
  rcases hgj with
    ⟨q, bj, Pj, hq, hfnj, hdegj⟩
  rcases hgk with
    ⟨s, bk, Pk, hs, hfnk, hdegk⟩
  have hpq :
      p ≠ q :=
    good_branch_positions_distinct
      r hr c hcomp hwf
      hi hj hij
      ⟨bi, Pi, hp, hfni, hdegi⟩
      ⟨bj, Pj, hq, hfnj, hdegj⟩
  have hps :
      p ≠ s :=
    good_branch_positions_distinct
      r hr c hcomp hwf
      hi hk hik
      ⟨bi, Pi, hp, hfni, hdegi⟩
      ⟨bk, Pk, hs, hfnk, hdegk⟩
  have hqs :
      q ≠ s :=
    good_branch_positions_distinct
      r hr c hcomp hwf
      hj hk hjk
      ⟨bj, Pj, hq, hfnj, hdegj⟩
      ⟨bk, Pk, hs, hfnk, hdegk⟩
  have hpmem :=
    good_branch_mem_bxPositions
      c bi Pi hp hfni hdegi
  have hqmem :=
    good_branch_mem_bxPositions
      c bj Pj hq hfnj hdegj
  have hsmem :=
    good_branch_mem_bxPositions
      c bk Pk hs hfnk hdegk
  rw [← bxPositions_length c]
  exact
    list_length_ge_three_of_mem_pairwise
      hpmem hqmem hsmem hpq hps hqs

end L4R1Counting
