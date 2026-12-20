import KnuthConjecture.Small.L4R4ZeroCompanionRootSourceProgress31

set_option autoImplicit false
namespace L4R4SecondReaderAND
open L4Canonical
open L4Parity

private theorem no_gate_ref_boolean
    (gd : GateDef) (p : Nat)
    (hn : ¬ (gd.lhs = .gate p ∨ gd.rhs = .gate p)) :
    refsGateB gd p = false := by
  cases h : refsGateB gd p with
  | false => rfl
  | true =>
      exact False.elim
        (hn ((L4SixGateActualSlack.refsGateB_true_iff_reads gd p).1 h))

/-- A named already-existing reader at 2 and actual degree two force
the only remaining possible reader, given the negative readers at 0,1,3,4,
to occur at output position 5. This is positional LIST arithmetic. -/
theorem gate_degree_two_forces_output_reader
    (c : Circuit) (p : Nat)
    (hlen : c.length = 6)
    (hdeg : gateOutDeg c p = 2)
    (hreadTwo :
      (c.getD 2 GATE_DEFAULT).lhs = .gate p ∨
      (c.getD 2 GATE_DEFAULT).rhs = .gate p)
    (hn0 : ¬ ((c.getD 0 GATE_DEFAULT).lhs = .gate p ∨
      (c.getD 0 GATE_DEFAULT).rhs = .gate p))
    (hn1 : ¬ ((c.getD 1 GATE_DEFAULT).lhs = .gate p ∨
      (c.getD 1 GATE_DEFAULT).rhs = .gate p))
    (hn3 : ¬ ((c.getD 3 GATE_DEFAULT).lhs = .gate p ∨
      (c.getD 3 GATE_DEFAULT).rhs = .gate p))
    (hn4 : ¬ ((c.getD 4 GATE_DEFAULT).lhs = .gate p ∨
      (c.getD 4 GATE_DEFAULT).rhs = .gate p)) :
    (c.getD 5 GATE_DEFAULT).lhs = .gate p ∨
    (c.getD 5 GATE_DEFAULT).rhs = .gate p := by
  have h0 := no_gate_ref_boolean (c.getD 0 GATE_DEFAULT) p hn0
  have h1 := no_gate_ref_boolean (c.getD 1 GATE_DEFAULT) p hn1
  have h2 :
      refsGateB (c.getD 2 GATE_DEFAULT) p = true :=
    (L4SixGateActualSlack.refsGateB_true_iff_reads
      (c.getD 2 GATE_DEFAULT) p).2 hreadTwo
  have h3 := no_gate_ref_boolean (c.getD 3 GATE_DEFAULT) p hn3
  have h4 := no_gate_ref_boolean (c.getD 4 GATE_DEFAULT) p hn4
  by_cases hlast :
      (c.getD 5 GATE_DEFAULT).lhs = .gate p ∨
      (c.getD 5 GATE_DEFAULT).rhs = .gate p
  · exact hlast
  · have h5 := no_gate_ref_boolean (c.getD 5 GATE_DEFAULT) p hlast
    have hone : gateOutDeg c p = 1 := by
      simp only [gateOutDeg, hlen, List.range_succ,
        List.filter_append, List.length_append,
        List.filter_cons, List.filter_nil,
        h0, h1, h2, h3, h4, h5]
      simp
    omega

/-- A private gate whose first five gate definitions contain no consumer
must be read by gate five; consumer existence and uniqueness are inherited
from the project's proved library. -/
theorem gate_degree_one_forces_output_reader
    (c : Circuit) (p : Nat)
    (hlen : c.length = 6)
    (hdeg : gateOutDeg c p = 1)
    (hno : ∀ t : Nat, t < 5 →
      ¬ ((c.getD t GATE_DEFAULT).lhs = .gate p ∨
         (c.getD t GATE_DEFAULT).rhs = .gate p)) :
    (c.getD 5 GATE_DEFAULT).lhs = .gate p ∨
    (c.getD 5 GATE_DEFAULT).rhs = .gate p := by
  obtain ⟨q, hq, hread, _⟩ :=
    L4SixGateActualSlack.exists_unique_gate_consumer_of_outDeg_one
      c hdeg
  have hqNot : ¬ q < 5 := by
    intro hsmall
    exact hno q hsmall hread
  have hqFive : q = 5 := by omega
  simpa only [hqFive] using hread

/-- If the last gate reads two different actual gates, they must be
its two physical source operands, in one of the two orientations. -/
theorem last_pair_of_two_distinct_gate_readers
    (c : Circuit) {p t : Nat}
    (hpt : p ≠ t)
    (hp :
      (c.getD 5 GATE_DEFAULT).lhs = .gate p ∨
      (c.getD 5 GATE_DEFAULT).rhs = .gate p)
    (ht :
      (c.getD 5 GATE_DEFAULT).lhs = .gate t ∨
      (c.getD 5 GATE_DEFAULT).rhs = .gate t) :
    ((c.getD 5 GATE_DEFAULT).lhs = .gate p ∧
      (c.getD 5 GATE_DEFAULT).rhs = .gate t) ∨
    ((c.getD 5 GATE_DEFAULT).lhs = .gate t ∧
      (c.getD 5 GATE_DEFAULT).rhs = .gate p) := by
  rcases hp with hpL | hpR
  · rcases ht with htL | htR
    · have hwire : Wire.gate p = Wire.gate t := hpL.symm.trans htL
      have heq : p = t := by
        injection hwire
      exact False.elim (hpt heq)
    · exact Or.inl ⟨hpL, htR⟩
  · rcases ht with htL | htR
    · exact Or.inr ⟨htL, hpR⟩
    · have hwire : Wire.gate p = Wire.gate t := hpR.symm.trans htR
      have heq : p = t := by
        injection hwire
      exact False.elim (hpt heq)

end L4R4SecondReaderAND
