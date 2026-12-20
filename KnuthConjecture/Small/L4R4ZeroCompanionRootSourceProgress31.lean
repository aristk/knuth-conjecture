import KnuthConjecture.Small.L4R4ZeroCompanionRootSourceOutput

set_option autoImplicit false
namespace L4R4SecondReaderAND
open L4Canonical
open L4Parity
open CircuitTwoBadBridge

/-- For a six-gate well-formed circuit, a live output of gate four
can only be consumed at index five. This uses list-level consumer
existence and well-formed forward references, not gate enumeration. -/
theorem live_gate_four_is_read_by_five
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hlen : c.length = 6)
    (hlive : 0 < gateOutDeg c 4) :
    (c.getD 5 GATE_DEFAULT).lhs = .gate 4 ∨
    (c.getD 5 GATE_DEFAULT).rhs = .gate 4 := by
  obtain ⟨t, ht, hread⟩ :=
    L4SixGateActualSlack.exists_gate_consumer_of_outDeg_pos c hlive
  have hvalid := WFFrom_getD 0 c hwf t ht
  have hfourLtT : 4 < t := by
    rcases hread with hleft | hright
    · have hsrc : wireRefOk t (.gate 4) := by
        simpa only [hleft, Nat.zero_add] using hvalid.1
      simpa only [wireRefOk] using hsrc
    · have hsrc : wireRefOk t (.gate 4) := by
        simpa only [hright, Nat.zero_add] using hvalid.2
      simpa only [wireRefOk] using hsrc
  have htFive : t = 5 := by omega
  simpa only [htFive] using hread

/-- An internal AND at position four has a nonzero actual fanout,
so its final consumer is gate five. The concrete AND polarities
and the source of its other operand are irrelevant to this fact. -/
theorem canonical40_internal_AND_four_read_by_five
    (c : Circuit) (hcan : Canonical40 c)
    {a b cc : Bool}
    (hfourFn :
      (c.getD 4 GATE_DEFAULT).fn = .andLike a b cc) :
    (c.getD 5 GATE_DEFAULT).lhs = .gate 4 ∨
    (c.getD 5 GATE_DEFAULT).rhs = .gate 4 := by
  have hlen : c.length = 6 := hcan.1.2.2
  have hfourInternal : 4 + 1 < c.length := by omega
  have hdeg : gateOutDeg c 4 = 1 :=
    L4SixGateActualSlack.canonical40_internal_and_outDeg_eq_one
      c hcan hfourInternal hfourFn
  exact live_gate_four_is_read_by_five
    c hcan.1.1 hlen (by omega)

/-- Keep B supplied by the positional theorem; do not re-extract a
potentially unrelated first-nonlinear-reader witness. Once B.first=4
and B.blocker=gate 3, the fourth gate has exactly the inputs k and
gate 3 and must feed the actual output gate five. -/
theorem zero_companion_same_B_gate_four_shape
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k)
    {qb : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .xorLike qb)
    (hfirstFour : B.first = 4)
    (hblockThree : B.blocker = .gate 3) :
    ∃ a b cc : Bool,
      (c.getD 4 GATE_DEFAULT).fn = .andLike a b cc ∧
      (((c.getD 4 GATE_DEFAULT).lhs = .inp F.k ∧
        (c.getD 4 GATE_DEFAULT).rhs = .gate 3) ∨
       ((c.getD 4 GATE_DEFAULT).lhs = .gate 3 ∧
        (c.getD 4 GATE_DEFAULT).rhs = .inp F.k)) ∧
      ((c.getD 5 GATE_DEFAULT).lhs = .gate 4 ∨
       (c.getD 5 GATE_DEFAULT).rhs = .gate 4) := by
  obtain ⟨a, b, cc, hfirstFn, hfirstK⟩ :=
    zero_companion_third_xor_forces_raw_first_and
      c hcan F B hqFn
  have hfourFn :
      (c.getD 4 GATE_DEFAULT).fn = .andLike a b cc := by
    simpa only [hfirstFour] using hfirstFn
  have hfourK :
      (c.getD 4 GATE_DEFAULT).lhs = .inp F.k ∨
      (c.getD 4 GATE_DEFAULT).rhs = .inp F.k := by
    simpa only [hfirstFour] using hfirstK
  have hfirstBlocker :
      (c.getD B.first GATE_DEFAULT).lhs = B.blocker ∨
      (c.getD B.first GATE_DEFAULT).rhs = B.blocker := by
    rcases B.blocker_operand with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  have hfourBlocker :
      (c.getD 4 GATE_DEFAULT).lhs = .gate 3 ∨
      (c.getD 4 GATE_DEFAULT).rhs = .gate 3 := by
    simpa only [hfirstFour, hblockThree] using hfirstBlocker
  have hshape :
      ((c.getD 4 GATE_DEFAULT).lhs = .inp F.k ∧
        (c.getD 4 GATE_DEFAULT).rhs = .gate 3) ∨
      ((c.getD 4 GATE_DEFAULT).lhs = .gate 3 ∧
        (c.getD 4 GATE_DEFAULT).rhs = .inp F.k) := by
    rcases hfourK with hkL | hkR
    · rcases hfourBlocker with hgL | hgR
      · have hbad : Wire.inp F.k = Wire.gate 3 :=
          hkL.symm.trans hgL
        cases hbad
      · exact Or.inl ⟨hkL, hgR⟩
    · rcases hfourBlocker with hgL | hgR
      · exact Or.inr ⟨hgL, hkR⟩
      · have hbad : Wire.inp F.k = Wire.gate 3 :=
          hkR.symm.trans hgR
        cases hbad
  exact ⟨a, b, cc, hfourFn, hshape,
    canonical40_internal_AND_four_read_by_five c hcan hfourFn⟩

end L4R4SecondReaderAND
