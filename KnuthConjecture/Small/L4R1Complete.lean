import KnuthConjecture.Small.KnuthR1Branching

set_option autoImplicit false
namespace L4R1Complete
open L4GraphReducedMinimal
open L4MODGraphProfile
open L4Canonical

/-- The filtered list gives the distinct degree-one inputs in increasing order. -/
private theorem degree_one_inputs (c : Circuit) :
    ∃ xs : List Nat, xs.length = L4Parity.d1 c ∧ xs.Nodup ∧
      ∀ i ∈ xs, i < 4 ∧ inpOutDeg c i = 1 :=
  ⟨(List.range 4).filter (fun i => decide (inpOutDeg c i = 1)), rfl,
    List.nodup_range.filter _, fun i hi => by simpa using hi⟩

theorem degree_one_pair (c : Circuit) (hd : L4Parity.d1 c = 2) :
    ∃ i j, i < 4 ∧ j < 4 ∧ i ≠ j ∧ inpOutDeg c i = 1 ∧ inpOutDeg c j = 1 := by
  obtain ⟨xs, len, nd, mem⟩ := degree_one_inputs c
  have a : 0 < xs.length := by omega
  have b : 1 < xs.length := by omega
  obtain ⟨hi, di⟩ := mem _ (List.getElem_mem a)
  obtain ⟨hj, dj⟩ := mem _ (List.getElem_mem b)
  exact ⟨xs[0], xs[1], hi, hj, List.pairwise_iff_getElem.mp nd _ _ a b (by omega), di, dj⟩

theorem degree_one_triple (c : Circuit) (hd : L4Parity.d1 c = 3) :
    ∃ i j k, i < 4 ∧ j < 4 ∧ k < 4 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      inpOutDeg c i = 1 ∧ inpOutDeg c j = 1 ∧ inpOutDeg c k = 1 := by
  obtain ⟨xs, len, nd, mem⟩ := degree_one_inputs c
  have a : 0 < xs.length := by omega
  have b : 1 < xs.length := by omega
  have d : 2 < xs.length := by omega
  obtain ⟨hi, di⟩ := mem _ (List.getElem_mem a)
  obtain ⟨hj, dj⟩ := mem _ (List.getElem_mem b)
  obtain ⟨hk, dk⟩ := mem _ (List.getElem_mem d)
  have ne := List.pairwise_iff_getElem.mp nd
  exact ⟨xs[0], xs[1], xs[2], hi, hj, hk, ne _ _ a b (by omega),
    ne _ _ a d (by omega), ne _ _ b d (by omega), di, dj, dk⟩

/-- Two distinct inputs outside the list leave at most two inside it. -/
theorem d1_le_two (c : Circuit) {i j : Nat} (hi : i < 4) (hj : j < 4) (ne : i ≠ j)
    (di : inpOutDeg c i ≠ 1) (dj : inpOutDeg c j ≠ 1) : L4Parity.d1 c ≤ 2 := by
  let p (k : Nat) := decide (inpOutDeg c k = 1)
  let rest := (List.range 4).filter (fun k => decide (¬p k))
  have large := L4R1Counting.list_length_ge_two_of_mem_ne
    (show i ∈ rest by simp [rest, p, hi, di]) (show j ∈ rest by simp [rest, p, hj, dj]) ne
  have h := List.length_eq_countP_add_countP (l := List.range 4) p
  simp only [List.length_range, List.countP_eq_length_filter] at h
  change 4 = L4Parity.d1 c + rest.length at h
  omega

theorem other_degree_one (c : Circuit) (hd : L4Parity.d1 c = 3)
    {i j : Nat} (hi : i < 4) (di : inpOutDeg c i = 2) (hj : j < 4) (ne : j ≠ i) :
    inpOutDeg c j = 1 := by
  apply Classical.byContradiction
  intro dj
  have := d1_le_two c hi hj ne.symm (by omega) dj
  omega

theorem r1_degree_one_branching_MOD3_4
    (r : Nat)
    (_hr : r < 3)
    (c : Circuit)
    (hmin :
      LengthMinimalFor (MOD 3 r 4) c) :
    L4Parity.d1 c ≤ L4Parity.BX c + 1 := by
  exact KnuthR1.r1_degree_one_branching 4 r (by omega) c hmin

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
