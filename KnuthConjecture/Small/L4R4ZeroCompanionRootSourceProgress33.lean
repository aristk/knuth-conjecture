import KnuthConjecture.Small.L4R4ZeroCompanionRootSourceProgress32

set_option autoImplicit false
namespace L4R4SecondReaderAND
open L4Canonical
open L4Parity

private theorem no_gate_reader_of_named_wires
    (gd : GateDef) (p : Nat) (left right : Wire)
    (hl : gd.lhs = left) (hr : gd.rhs = right)
    (hleft : left ≠ .gate p) (hright : right ≠ .gate p) :
    ¬ (gd.lhs = .gate p ∨ gd.rhs = .gate p) := by
  intro h
  rcases h with h | h
  · exact hleft (hl.symm.trans h)
  · exact hright (hr.symm.trans h)

/-- The actual output operands are forced from the saved 0,1,2,3,4
configuration, not supplied as an additional premise. -/
theorem zero_companion_root_source_actual_output_pair
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hgroot : F.g = F.root) :
    (((c.getD 5 GATE_DEFAULT).lhs = .gate 4 ∧
       (c.getD 5 GATE_DEFAULT).rhs = .gate F.root) ∨
      ((c.getD 5 GATE_DEFAULT).lhs = .gate F.root ∧
       (c.getD 5 GATE_DEFAULT).rhs = .gate 4)) ∨
    (((c.getD 5 GATE_DEFAULT).lhs = .gate 4 ∧
       (c.getD 5 GATE_DEFAULT).rhs = .gate 0) ∨
      ((c.getD 5 GATE_DEFAULT).lhs = .gate 0 ∧
       (c.getD 5 GATE_DEFAULT).rhs = .gate 4)) := by
  obtain ⟨B, a3, b3, cc3,
      hrootOne, hqTwo, hfirstFour, hblockThree,
      hthreeFn, hthreeShape⟩ :=
    zero_companion_root_source_gate_three_pair_shape c hcan F hgroot
  have hlen : c.length = 6 := hcan.1.2.2
  have hreadRootQ :
      (c.getD 2 GATE_DEFAULT).lhs = .gate F.root ∨
      (c.getD 2 GATE_DEFAULT).rhs = .gate F.root := by
    rcases F.q_shape with h | h
    · exact Or.inr (by simpa [hqTwo, hgroot] using h.2)
    · exact Or.inl (by simpa [hqTwo, hgroot] using h.1)
  have hzeroNoRoot :
      ¬ ((c.getD 0 GATE_DEFAULT).lhs = .gate F.root ∨
         (c.getD 0 GATE_DEFAULT).rhs = .gate F.root) := by
    rcases F.zero_shape with h | h
    · exact no_gate_reader_of_named_wires _ _ _ _
        h.1 h.2 (by simp) (by simp)
    · exact no_gate_reader_of_named_wires _ _ _ _
        h.1 h.2 (by simp) (by simp)
  have hrootNoRoot :
      ¬ ((c.getD 1 GATE_DEFAULT).lhs = .gate F.root ∨
         (c.getD 1 GATE_DEFAULT).rhs = .gate F.root) := by
    simpa only [hrootOne] using
      (no_gate_reader_of_named_wires
        (c.getD F.root GATE_DEFAULT) F.root
        (.inp F.i) (.inp F.j)
        F.root_l F.root_r (by simp) (by simp))
  have hzeroNoZero :
      ¬ ((c.getD 0 GATE_DEFAULT).lhs = .gate 0 ∨
         (c.getD 0 GATE_DEFAULT).rhs = .gate 0) := by
    rcases F.zero_shape with h | h
    · exact no_gate_reader_of_named_wires _ _ _ _
        h.1 h.2 (by simp) (by simp)
    · exact no_gate_reader_of_named_wires _ _ _ _
        h.1 h.2 (by simp) (by simp)
  have hrootNoZero :
      ¬ ((c.getD 1 GATE_DEFAULT).lhs = .gate 0 ∨
         (c.getD 1 GATE_DEFAULT).rhs = .gate 0) := by
    simpa only [hrootOne] using
      (no_gate_reader_of_named_wires
        (c.getD F.root GATE_DEFAULT) 0
        (.inp F.i) (.inp F.j)
        F.root_l F.root_r (by simp) (by simp))
  have hqNoZero :
      ¬ ((c.getD 2 GATE_DEFAULT).lhs = .gate 0 ∨
         (c.getD 2 GATE_DEFAULT).rhs = .gate 0) := by
    rcases F.q_shape with h | h
    · have hl : (c.getD 2 GATE_DEFAULT).lhs = .inp F.v := by
        simpa only [hqTwo] using h.1
      have hr : (c.getD 2 GATE_DEFAULT).rhs = .gate F.root := by
        simpa only [hqTwo, hgroot] using h.2
      exact no_gate_reader_of_named_wires _ _ _ _ hl hr
        (by simp) (by simp [hrootOne])
    · have hl : (c.getD 2 GATE_DEFAULT).lhs = .gate F.root := by
        simpa only [hqTwo, hgroot] using h.1
      have hr : (c.getD 2 GATE_DEFAULT).rhs = .inp F.v := by
        simpa only [hqTwo] using h.2
      exact no_gate_reader_of_named_wires _ _ _ _ hl hr
        (by simp [hrootOne]) (by simp)
  obtain ⟨_hrootOneAgain, qb, hqFn⟩ :=
    zero_companion_root_source_forces_third_XOR_and_root_one
      c hcan F hgroot
  obtain ⟨a4, b4, cc4, hfourFn, hfourShape, hreadFour⟩ :=
    zero_companion_same_B_gate_four_shape c hcan F B
      hqFn hfirstFour hblockThree
  have hfourNoRoot :
      ¬ ((c.getD 4 GATE_DEFAULT).lhs = .gate F.root ∨
         (c.getD 4 GATE_DEFAULT).rhs = .gate F.root) := by
    rcases hfourShape with h | h
    · exact no_gate_reader_of_named_wires _ _ _ _
        h.1 h.2 (by simp) (by simp [hrootOne])
    · exact no_gate_reader_of_named_wires _ _ _ _
        h.1 h.2 (by simp [hrootOne]) (by simp)
  have hfourNoZero :
      ¬ ((c.getD 4 GATE_DEFAULT).lhs = .gate 0 ∨
         (c.getD 4 GATE_DEFAULT).rhs = .gate 0) := by
    rcases hfourShape with h | h
    · exact no_gate_reader_of_named_wires _ _ _ _
        h.1 h.2 (by simp) (by simp)
    · exact no_gate_reader_of_named_wires _ _ _ _
        h.1 h.2 (by simp) (by simp)
  have hdegZero : gateOutDeg c 0 = 1 := by
    apply F.first 0 F.zeroBias (by omega)
    exact F.zero_fn
  rcases hthreeShape with hq0 | h0q | hqRoot | hrootQ
  · have hthreeNoRoot :
        ¬ ((c.getD 3 GATE_DEFAULT).lhs = .gate F.root ∨
           (c.getD 3 GATE_DEFAULT).rhs = .gate F.root) := by
      exact no_gate_reader_of_named_wires _ _ _ _ hq0.1 hq0.2
        (by simp [hqTwo, hrootOne]) (by simp [hrootOne])
    have hreadRootFive := gate_degree_two_forces_output_reader
      c F.root hlen F.root_deg hreadRootQ
      hzeroNoRoot hrootNoRoot hthreeNoRoot hfourNoRoot
    exact Or.inl
      (last_pair_of_two_distinct_gate_readers c (by omega)
        hreadFour hreadRootFive)
  · have hthreeNoRoot :
        ¬ ((c.getD 3 GATE_DEFAULT).lhs = .gate F.root ∨
           (c.getD 3 GATE_DEFAULT).rhs = .gate F.root) := by
      exact no_gate_reader_of_named_wires _ _ _ _ h0q.1 h0q.2
        (by simp [hrootOne]) (by simp [hqTwo, hrootOne])
    have hreadRootFive := gate_degree_two_forces_output_reader
      c F.root hlen F.root_deg hreadRootQ
      hzeroNoRoot hrootNoRoot hthreeNoRoot hfourNoRoot
    exact Or.inl
      (last_pair_of_two_distinct_gate_readers c (by omega)
        hreadFour hreadRootFive)
  · have hthreeNoZero :
        ¬ ((c.getD 3 GATE_DEFAULT).lhs = .gate 0 ∨
           (c.getD 3 GATE_DEFAULT).rhs = .gate 0) := by
      exact no_gate_reader_of_named_wires _ _ _ _ hqRoot.1 hqRoot.2
        (by simp [hqTwo]) (by simp [hrootOne])
    have hnoBeforeFive : ∀ t : Nat, t < 5 →
        ¬ ((c.getD t GATE_DEFAULT).lhs = .gate 0 ∨
           (c.getD t GATE_DEFAULT).rhs = .gate 0) := by
      intro t ht
      have htCases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
      rcases htCases with h | h | h | h | h
      · simpa only [h] using hzeroNoZero
      · simpa only [h] using hrootNoZero
      · simpa only [h] using hqNoZero
      · simpa only [h] using hthreeNoZero
      · simpa only [h] using hfourNoZero
    have hreadZeroFive := gate_degree_one_forces_output_reader
      c 0 hlen hdegZero hnoBeforeFive
    exact Or.inr
      (last_pair_of_two_distinct_gate_readers c (by omega)
        hreadFour hreadZeroFive)
  · have hthreeNoZero :
        ¬ ((c.getD 3 GATE_DEFAULT).lhs = .gate 0 ∨
           (c.getD 3 GATE_DEFAULT).rhs = .gate 0) := by
      exact no_gate_reader_of_named_wires _ _ _ _ hrootQ.1 hrootQ.2
        (by simp [hrootOne]) (by simp [hqTwo])
    have hnoBeforeFive : ∀ t : Nat, t < 5 →
        ¬ ((c.getD t GATE_DEFAULT).lhs = .gate 0 ∨
           (c.getD t GATE_DEFAULT).rhs = .gate 0) := by
      intro t ht
      have htCases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
      rcases htCases with h | h | h | h | h
      · simpa only [h] using hzeroNoZero
      · simpa only [h] using hrootNoZero
      · simpa only [h] using hqNoZero
      · simpa only [h] using hthreeNoZero
      · simpa only [h] using hfourNoZero
    have hreadZeroFive := gate_degree_one_forces_output_reader
      c 0 hlen hdegZero hnoBeforeFive
    exact Or.inr
      (last_pair_of_two_distinct_gate_readers c (by omega)
        hreadFour hreadZeroFive)

/-- Eliminate the entire retained g=root branch using the actual graph
and the already established semantic impossibility, with no extra output
shape premise and with the original F certificate. -/
theorem zero_companion_root_source_impossible
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hgroot : F.g = F.root) : False := by
  exact zero_companion_root_source_output_pair_impossible c hcan F hgroot
    (zero_companion_root_source_actual_output_pair c hcan F hgroot)

end L4R4SecondReaderAND
