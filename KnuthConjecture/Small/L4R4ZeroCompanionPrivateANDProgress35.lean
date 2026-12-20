import KnuthConjecture.Small.L4R4ZeroCompanionANDRootClosure

set_option autoImplicit false
namespace L4R4SecondReaderAND
open L4Canonical
open L4Parity
open R1Star
open CircuitTwoBadBridge

def privateANDTripleFlip
    (x : Nat → Bool) (u v w : Nat) : Nat → Bool :=
  fun t => if t = u ∨ t = v ∨ t = w then !(x t) else x t

private theorem privateANDTripleFlip_at
    (x : Nat → Bool) (u v w t : Nat)
    (ht : t = u ∨ t = v ∨ t = w) :
    privateANDTripleFlip x u v w t = !x t := by
  simp [privateANDTripleFlip, ht]

theorem privateANDTripleFlip_off
    (x : Nat → Bool) (u v w t : Nat)
    (hu : t ≠ u) (hv : t ≠ v) (hw : t ≠ w) :
    privateANDTripleFlip x u v w t = x t := by
  simp [privateANDTripleFlip, hu, hv, hw]

private theorem zero_companion_private_named_flip_invariant
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (x : Nat → Bool) :
    gateValue c x 0 =
        gateValue c (privateANDTripleFlip x F.u F.v F.w) 0 ∧
      gateValue c x F.root =
        gateValue c (privateANDTripleFlip x F.u F.v F.w) F.root := by
  let y := privateANDTripleFlip x F.u F.v F.w
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hrootLt : F.root < c.length :=
    Nat.lt_trans (Nat.lt_succ_self F.root) F.root_lt
  have hzeroLt : 0 < c.length := Nat.lt_trans F.root_pos hrootLt
  have huFlip : y F.u = !(x F.u) := by
    simpa [y] using
      (privateANDTripleFlip_at x F.u F.v F.w F.u (Or.inl rfl))
  have hvFlip : y F.v = !(x F.v) := by
    simpa [y] using
      (privateANDTripleFlip_at x F.u F.v F.w F.v (Or.inr (Or.inl rfl)))
  have hwFlip : y F.w = !(x F.w) := by
    simpa [y] using
      (privateANDTripleFlip_at x F.u F.v F.w F.w (Or.inr (Or.inr rfl)))
  have hiFlip : y F.i = !(x F.i) := by
    rcases F.w_other with ⟨hui, hwj⟩ | ⟨huj, hwi⟩
    · simpa [hui.symm] using huFlip
    · simpa [hwi.symm] using hwFlip
  have hjFlip : y F.j = !(x F.j) := by
    rcases F.w_other with ⟨hui, hwj⟩ | ⟨huj, hwi⟩
    · simpa [hwj.symm] using hwFlip
    · simpa [huj.symm] using huFlip
  have hzero : gateValue c x 0 = gateValue c y 0 := by
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x hzeroLt,
        CircuitTwoBadBridge.gateValue_eval c hwf y hzeroLt]
    rcases F.zero_shape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [F.zero_fn, hl, hr]
      change evalGate (.xorLike F.zeroBias) (x F.u) (x F.v) =
        evalGate (.xorLike F.zeroBias) (y F.u) (y F.v)
      rw [huFlip, hvFlip]
      exact (xorLike_both_operands_complement
        F.zeroBias (x F.u) (x F.v)).symm
    · rw [F.zero_fn, hl, hr]
      change evalGate (.xorLike F.zeroBias) (x F.v) (x F.u) =
        evalGate (.xorLike F.zeroBias) (y F.v) (y F.u)
      rw [hvFlip, huFlip]
      exact (xorLike_both_operands_complement
        F.zeroBias (x F.v) (x F.u)).symm
  have hroot : gateValue c x F.root = gateValue c y F.root := by
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x hrootLt,
        CircuitTwoBadBridge.gateValue_eval c hwf y hrootLt,
        F.root_fn, F.root_l, F.root_r]
    change evalGate (.xorLike F.rootBias) (x F.i) (x F.j) =
      evalGate (.xorLike F.rootBias) (y F.i) (y F.j)
    rw [hiFlip, hjFlip]
    exact (xorLike_both_operands_complement
      F.rootBias (x F.i) (x F.j)).symm
  exact ⟨hzero, hroot⟩

theorem zero_companion_pre_reader_flip_invariant
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (x : Nat → Bool) :
    ∀ p : Nat, p < F.q →
      gateValue c x p =
        gateValue c (privateANDTripleFlip x F.u F.v F.w) p := by
  let y := privateANDTripleFlip x F.u F.v F.w
  have hwf : WF c := by simpa [WF] using hcan.1.1
  obtain ⟨pInputK, hpInputK, hreadsK, hcut⟩ :=
    zero_companion_primary_reader_cut c F
  have hnamed := zero_companion_private_named_flip_invariant c hcan F x
  have hzero : gateValue c x 0 = gateValue c y 0 := hnamed.1
  have hroot : gateValue c x F.root = gateValue c y F.root := hnamed.2
  have hvalues : ∀ p : Nat, p < F.q →
      gateValue c x p = gateValue c y p := by
    intro p
    induction p using Nat.strongRecOn with
    | ind p ih =>
        intro hpq
        by_cases hpZero : p = 0
        · subst p
          exact hzero
        by_cases hpRoot : p = F.root
        · subst p
          exact hroot
        have hpLen : p < c.length := Nat.lt_trans hpq F.q_lt
        have hnoU : ¬ CircuitTwoBadBridge.gateReads c p (.inp F.u) := by
          intro hread
          rcases (hcut p hpLen).1 hread with h0 | hr
          · exact hpZero h0
          · exact hpRoot hr
        have hnoV : ¬ CircuitTwoBadBridge.gateReads c p (.inp F.v) := by
          intro hread
          rcases (hcut p hpLen).2.1 hread with h0 | hq
          · exact hpZero h0
          · exact (Nat.ne_of_lt hpq) hq
        have hnoW : ¬ CircuitTwoBadBridge.gateReads c p (.inp F.w) := by
          intro hread
          exact hpRoot ((hcut p hpLen).2.2.1 hread)
        have hwire : ∀ z : Wire,
            CircuitTwoBadBridge.gateReads c p z →
            R1Star.computedWire c x z = R1Star.computedWire c y z := by
          intro z hread
          cases z with
          | const b => rfl
          | inp t =>
              have htu : t ≠ F.u := by
                intro heq
                subst t
                exact hnoU hread
              have htv : t ≠ F.v := by
                intro heq
                subst t
                exact hnoV hread
              have htw : t ≠ F.w := by
                intro heq
                subst t
                exact hnoW hread
              change x t = y t
              exact (privateANDTripleFlip_off x F.u F.v F.w t
                htu htv htw).symm
          | gate r =>
              have hr : r < p :=
                CircuitTwoBadBridge.lt_of_gateReads_gate c hwf hpLen hread
              have hrq : r < F.q := Nat.lt_trans hr hpq
              simpa only [CircuitTwoBadBridge.computedWire_gate] using
                ih r hr (by omega : r < F.q)
        have hL := hwire _ (Or.inl rfl :
          CircuitTwoBadBridge.gateReads c p (c.getD p GATE_DEFAULT).lhs)
        have hR := hwire _ (Or.inr rfl :
          CircuitTwoBadBridge.gateReads c p (c.getD p GATE_DEFAULT).rhs)
        calc
          gateValue c x p =
              evalGate (c.getD p GATE_DEFAULT).fn
                (R1Star.computedWire c x (c.getD p GATE_DEFAULT).lhs)
                (R1Star.computedWire c x (c.getD p GATE_DEFAULT).rhs) :=
            CircuitTwoBadBridge.gateValue_eval c hwf x hpLen
          _ = evalGate (c.getD p GATE_DEFAULT).fn
                (R1Star.computedWire c y (c.getD p GATE_DEFAULT).lhs)
                (R1Star.computedWire c y (c.getD p GATE_DEFAULT).rhs) := by
            rw [hL, hR]
          _ = gateValue c y p :=
            (CircuitTwoBadBridge.gateValue_eval c hwf y hpLen).symm
  exact hvalues

/-- In the private-source branch the source cannot itself read any of
the three flipped primary inputs u, v, w. -/
theorem zero_companion_private_source_no_named_raw_operands
    (c : Circuit) (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1) :
    (¬ ((c.getD F.g GATE_DEFAULT).lhs = .inp F.u ∨
        (c.getD F.g GATE_DEFAULT).rhs = .inp F.u)) ∧
    (¬ ((c.getD F.g GATE_DEFAULT).lhs = .inp F.v ∨
        (c.getD F.g GATE_DEFAULT).rhs = .inp F.v)) ∧
    (¬ ((c.getD F.g GATE_DEFAULT).lhs = .inp F.w ∨
        (c.getD F.g GATE_DEFAULT).rhs = .inp F.w)) := by
  obtain ⟨pInputK, hpInputK, hreadsK, hcut⟩ :=
    zero_companion_primary_reader_cut c F
  have hglt : F.g < c.length := Nat.lt_trans F.g_lt_q F.q_lt
  have hgNeZero : F.g ≠ 0 := Nat.ne_of_gt F.g_pos
  have hgNeQ : F.g ≠ F.q := Nat.ne_of_lt F.g_lt_q
  have hnoU : ¬ ((c.getD F.g GATE_DEFAULT).lhs = .inp F.u ∨
      (c.getD F.g GATE_DEFAULT).rhs = .inp F.u) := by
    intro h
    rcases (hcut F.g hglt).1 h with hzero | hroot
    · exact hgNeZero hzero
    · exact hpriv.1 hroot
  have hnoV : ¬ ((c.getD F.g GATE_DEFAULT).lhs = .inp F.v ∨
      (c.getD F.g GATE_DEFAULT).rhs = .inp F.v) := by
    intro h
    rcases (hcut F.g hglt).2.1 h with hzero | hq
    · exact hgNeZero hzero
    · exact hgNeQ hq
  have hnoW : ¬ ((c.getD F.g GATE_DEFAULT).lhs = .inp F.w ∨
      (c.getD F.g GATE_DEFAULT).rhs = .inp F.w) := by
    intro h
    exact hpriv.1 ((hcut F.g hglt).2.2.1 h)
  exact ⟨hnoU, hnoV, hnoW⟩

end L4R4SecondReaderAND
