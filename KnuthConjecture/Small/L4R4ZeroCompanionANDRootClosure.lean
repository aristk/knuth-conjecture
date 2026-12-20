import KnuthConjecture.Small.L4R4XorActualRootCancellation

set_option autoImplicit false
namespace L4R4SecondReaderAND
open L4Canonical
open L4Parity
open R1Star
open CircuitTwoBadBridge

/-- If the retained root and the gate-zero companion each read two distinct
flipped primary inputs, both gate values stay unchanged.  When the companion
reader is an AND using the retained root as its second operand, blocking the
root at the appropriate input polarity also preserves the actual q value.
No implicit assumption is made about q being the output or a private gate. -/
theorem zero_companion_and_root_block_preserves_named_gates
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    {a b cc : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .andLike a b cc)
    (hgroot : F.g = F.root)
    (x y : Nat → Bool)
    (huFlip : y F.u = !(x F.u))
    (hvFlip : y F.v = !(x F.v))
    (hwFlip : y F.w = !(x F.w))
    (hblocked :
      (((c.getD F.q GATE_DEFAULT).lhs = .inp F.v ∧
        (c.getD F.q GATE_DEFAULT).rhs = .gate F.root) ∧
        gateValue c x F.root = b) ∨
      (((c.getD F.q GATE_DEFAULT).lhs = .gate F.root ∧
        (c.getD F.q GATE_DEFAULT).rhs = .inp F.v) ∧
        gateValue c x F.root = a)) :
    gateValue c x 0 = gateValue c y 0 ∧
    gateValue c x F.root = gateValue c y F.root ∧
    gateValue c x F.q = gateValue c y F.q := by
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hrootLt : F.root < c.length :=
    Nat.lt_trans (Nat.lt_succ_self F.root) F.root_lt
  have hzeroLt : 0 < c.length := by omega
  have hiFlip : y F.i = !(x F.i) := by
    rcases F.w_other with ⟨hui, hwj⟩ | ⟨huj, hwi⟩
    · simpa [hui] using huFlip
    · simpa [hwi] using hwFlip
  have hjFlip : y F.j = !(x F.j) := by
    rcases F.w_other with ⟨hui, hwj⟩ | ⟨huj, hwi⟩
    · simpa [hwj] using hwFlip
    · simpa [huj] using huFlip
  have hzeroEq : gateValue c x 0 = gateValue c y 0 := by
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x hzeroLt,
        CircuitTwoBadBridge.gateValue_eval c hwf y hzeroLt]
    rcases F.zero_shape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [F.zero_fn, hl, hr]
      change evalGate (.xorLike F.zeroBias) (x F.u) (x F.v) =
        evalGate (.xorLike F.zeroBias) (y F.u) (y F.v)
      rw [huFlip, hvFlip]
      exact (xorLike_both_operands_complement F.zeroBias (x F.u) (x F.v)).symm
    · rw [F.zero_fn, hl, hr]
      change evalGate (.xorLike F.zeroBias) (x F.v) (x F.u) =
        evalGate (.xorLike F.zeroBias) (y F.v) (y F.u)
      rw [huFlip, hvFlip]
      exact (xorLike_both_operands_complement F.zeroBias (x F.v) (x F.u)).symm
  have hrootEq : gateValue c x F.root = gateValue c y F.root := by
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x hrootLt,
        CircuitTwoBadBridge.gateValue_eval c hwf y hrootLt,
        F.root_fn, F.root_l, F.root_r]
    change evalGate (.xorLike F.rootBias) (x F.i) (x F.j) =
      evalGate (.xorLike F.rootBias) (y F.i) (y F.j)
    rw [hiFlip, hjFlip]
    exact (xorLike_both_operands_complement F.rootBias (x F.i) (x F.j)).symm
  have hqEq : gateValue c x F.q = gateValue c y F.q := by
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x F.q_lt,
        CircuitTwoBadBridge.gateValue_eval c hwf y F.q_lt]
    rcases hblocked with ⟨⟨hl, hr⟩, hb⟩ | ⟨⟨hl, hr⟩, ha⟩
    · rw [hqFn, hl, hr]
      change evalGate (.andLike a b cc) (x F.v) (gateValue c x F.root) =
        evalGate (.andLike a b cc) (y F.v) (gateValue c y F.root)
      rw [← hrootEq, hb]
      exact (L4Parity.andLike_blocked_right a b cc (x F.v)).trans
        (L4Parity.andLike_blocked_right a b cc (y F.v)).symm
    · rw [hqFn, hl, hr]
      change evalGate (.andLike a b cc) (gateValue c x F.root) (x F.v) =
        evalGate (.andLike a b cc) (gateValue c y F.root) (y F.v)
      rw [← hrootEq, ha]
      exact (L4Parity.andLike_blocked_left a b cc (x F.v)).trans
        (L4Parity.andLike_blocked_left a b cc (y F.v)).symm
  exact ⟨hzeroEq, hrootEq, hqEq⟩

/-- The four named direct-reader budgets make a three-gate value certificate
sufficient for equality of the final output.  In particular this induction
never assumes that a blocked AND is blocked under an arbitrary `prior`: each
named value is an ACTUAL gateValue, and the remaining values follow from
well-formedness, source-index descent, and the actual raw-input reader cut. -/
theorem zero_companion_three_named_values_determine_output
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (x y : Nat → Bool)
    (hoff : ∀ t : Nat, t ≠ F.u → t ≠ F.v → t ≠ F.w → x t = y t)
    (hzero : gateValue c x 0 = gateValue c y 0)
    (hroot : gateValue c x F.root = gateValue c y F.root)
    (hq : gateValue c x F.q = gateValue c y F.q) :
    circuitOutput c x = circuitOutput c y := by
  have hwf : WF c := by simpa [WF] using hcan.1.1
  obtain ⟨pInputK, hpInputK, hreadsK, hcut⟩ :=
    zero_companion_primary_reader_cut c F
  have hvalues : ∀ p : Nat, p < c.length →
      gateValue c x p = gateValue c y p := by
    intro p
    induction p using Nat.strongRecOn with
    | ind p ih =>
        intro hp
        by_cases hpZero : p = 0
        · subst p
          exact hzero
        by_cases hpRoot : p = F.root
        · subst p
          exact hroot
        by_cases hpQ : p = F.q
        · subst p
          exact hq
        have hnoU : ¬ CircuitTwoBadBridge.gateReads c p (.inp F.u) := by
          intro hread
          rcases (hcut p hp).1 hread with h0 | hr
          · exact hpZero h0
          · exact hpRoot hr
        have hnoV : ¬ CircuitTwoBadBridge.gateReads c p (.inp F.v) := by
          intro hread
          rcases (hcut p hp).2.1 hread with h0 | hq'
          · exact hpZero h0
          · exact hpQ hq'
        have hnoW : ¬ CircuitTwoBadBridge.gateReads c p (.inp F.w) := by
          intro hread
          exact hpRoot ((hcut p hp).2.2.1 hread)
        have hwire : ∀ (z : Wire),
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
              exact hoff t htu htv htw
          | gate r =>
              have hr : r < p :=
                CircuitTwoBadBridge.lt_of_gateReads_gate c hwf hp hread
              simpa only [CircuitTwoBadBridge.computedWire_gate] using
                ih r hr (by omega)
        have hL := hwire _ (Or.inl rfl :
          CircuitTwoBadBridge.gateReads c p (c.getD p GATE_DEFAULT).lhs)
        have hR := hwire _ (Or.inr rfl :
          CircuitTwoBadBridge.gateReads c p (c.getD p GATE_DEFAULT).rhs)
        calc
          gateValue c x p =
              evalGate (c.getD p GATE_DEFAULT).fn
                (R1Star.computedWire c x (c.getD p GATE_DEFAULT).lhs)
                (R1Star.computedWire c x (c.getD p GATE_DEFAULT).rhs) :=
            CircuitTwoBadBridge.gateValue_eval c hwf x hp
          _ = evalGate (c.getD p GATE_DEFAULT).fn
                (R1Star.computedWire c y (c.getD p GATE_DEFAULT).lhs)
                (R1Star.computedWire c y (c.getD p GATE_DEFAULT).rhs) := by
            rw [hL, hR]
          _ = gateValue c y p :=
            (CircuitTwoBadBridge.gateValue_eval c hwf y hp).symm
  have hlen : 0 < c.length := by omega
  rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c x hlen,
      CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c y hlen]
  exact hvalues (c.length - 1) (by omega)

private def zeroCompanionTripleFlip
    (x : Nat → Bool) (u v w : Nat) : Nat → Bool :=
  fun t => if t = u ∨ t = v ∨ t = w then !(x t) else x t

/-- The actual-graph triple-flip obstruction, with no assumption about the
position or fanout of q.  This theorem uses only the *actual* blocking value
of root on x, the named root/zero/q sources, and the certified input-reader
cut.  It does not yet choose a MOD-sensitive x with this blocker phase. -/
theorem zero_companion_and_root_blocker_output_invariant
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    {a b cc : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .andLike a b cc)
    (hgroot : F.g = F.root)
    (x : Nat → Bool)
    (hblocked :
      (((c.getD F.q GATE_DEFAULT).lhs = .inp F.v ∧
        (c.getD F.q GATE_DEFAULT).rhs = .gate F.root) ∧
        gateValue c x F.root = b) ∨
      (((c.getD F.q GATE_DEFAULT).lhs = .gate F.root ∧
        (c.getD F.q GATE_DEFAULT).rhs = .inp F.v) ∧
        gateValue c x F.root = a)) :
    circuitOutput c x =
      circuitOutput c (zeroCompanionTripleFlip x F.u F.v F.w) := by
  let y := zeroCompanionTripleFlip x F.u F.v F.w
  have huFlip : y F.u = !(x F.u) := by
    simp [y, zeroCompanionTripleFlip]
  have hvFlip : y F.v = !(x F.v) := by
    simp [y, zeroCompanionTripleFlip]
  have hwFlip : y F.w = !(x F.w) := by
    simp [y, zeroCompanionTripleFlip]
  have hoff : ∀ t : Nat, t ≠ F.u → t ≠ F.v → t ≠ F.w →
      x t = y t := by
    intro t htu htv htw
    simp [y, zeroCompanionTripleFlip, htu, htv, htw]
  obtain ⟨hzero, hroot, hq⟩ :=
    zero_companion_and_root_block_preserves_named_gates
      c hcan F hqFn hgroot x y huFlip hvFlip hwFlip hblocked
  exact zero_companion_three_named_values_determine_output
    c hcan F x y hoff hzero hroot hq

/-- A MOD-sensitive triple flip with the retained two-raw-input root fixed to
an ARBITRARY requested Boolean value.  Choosing the phase controls whether
the single true bit of {u,v,w} occurs on u or on v.  The fourth input k is
true, giving weights two and three under the triple flip. -/
private theorem zero_companion_root_block_MOD_witness
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (block : Bool) :
    ∃ x : Nat → Bool,
      gateValue c x F.root = block ∧
      MOD 3 0 4 x ≠
        MOD 3 0 4 (zeroCompanionTripleFlip x F.u F.v F.w) := by
  have huw : F.u ≠ F.w := by
    rcases F.w_other with ⟨hui, hwj⟩ | ⟨huj, hwi⟩
    · simpa [hui, hwj] using F.ij_ne
    · simpa [huj, hwi] using F.ij_ne.symm
  have hwk : F.w ≠ F.k := by
    rcases F.w_other with ⟨_, hwj⟩ | ⟨_, hwi⟩
    · simpa [hwj] using F.k_ne_j.symm
    · simpa [hwi] using F.k_ne_i.symm
  let phase := xor block F.rootBias
  let x : Nat → Bool := fun t =>
    if t = F.k then true
    else if t = F.u then phase
    else if t = F.v then !phase
    else false
  let y := zeroCompanionTripleFlip x F.u F.v F.w
  have hxu : x F.u = phase := by
    simp [x, F.k_ne_u.symm]
  have hxv : x F.v = !phase := by
    simp [x, F.v_ne_k, F.v_ne_u]
  have hxw : x F.w = false := by
    simp [x, hwk, huw.symm, F.v_ne_w.symm]
  have hxk : x F.k = true := by simp [x]
  have hyu : y F.u = !(x F.u) := by
    simp [y, zeroCompanionTripleFlip]
  have hyv : y F.v = !(x F.v) := by
    simp [y, zeroCompanionTripleFlip]
  have hyw : y F.w = !(x F.w) := by
    simp [y, zeroCompanionTripleFlip]
  have hyk : y F.k = true := by
    simp [y, zeroCompanionTripleFlip,
      F.k_ne_u, F.v_ne_k.symm, hwk.symm, hxk]
  have hrootLt : F.root < c.length :=
    Nat.lt_trans (Nat.lt_succ_self F.root) F.root_lt
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hrootBlock : gateValue c x F.root = block := by
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x hrootLt,
        F.root_fn, F.root_l, F.root_r]
    rcases F.w_other with ⟨hui, hwj⟩ | ⟨huj, hwi⟩
    · rw [← hui, ← hwj]
      change evalGate (.xorLike F.rootBias) (x F.u) (x F.w) = block
      rw [hxu, hxw]
      simp [evalGate, phase]
    · rw [← hwi, ← huj]
      change evalGate (.xorLike F.rootBias) (x F.w) (x F.u) = block
      rw [hxu, hxw]
      simp [evalGate, phase]
  have hpopX : popcountBelow 4 x =
      bitCountCut (x F.u) + bitCountCut (x F.v) +
        bitCountCut (x F.w) + bitCountCut (x F.k) :=
    popcountBelow4_eq_named_cut x F.u_lt F.v_lt F.w_lt F.k_lt
      F.v_ne_u.symm huw F.k_ne_u.symm
      F.v_ne_w F.v_ne_k hwk
  have hpopY : popcountBelow 4 y =
      bitCountCut (y F.u) + bitCountCut (y F.v) +
        bitCountCut (y F.w) + bitCountCut (y F.k) :=
    popcountBelow4_eq_named_cut y F.u_lt F.v_lt F.w_lt F.k_lt
      F.v_ne_u.symm huw F.k_ne_u.symm
      F.v_ne_w F.v_ne_k hwk
  have hxweight : popcountBelow 4 x = 2 := by
    rw [hpopX, hxu, hxv, hxw, hxk]
    cases phase <;> rfl
  have hyweight : popcountBelow 4 y = 3 := by
    rw [hpopY, hyu, hyv, hyw, hyk, hxu, hxv, hxw]
    cases phase <;> rfl
  have hxmod : MOD 3 0 4 x = false := by simp [MOD, hxweight]
  have hymod : MOD 3 0 4 y = true := by simp [MOD, hyweight]
  refine ⟨x, hrootBlock, ?_⟩
  intro heq
  have hbad : (false : Bool) = true := by
    calc
      false = MOD 3 0 4 x := hxmod.symm
      _ = MOD 3 0 4 y := heq
      _ = true := hymod
  cases hbad

/-- Full mathematical closure of the named s=0 / q=AND / g=root subcase.
The only input cases are the TWO operand orientations at the single actual
q gate.  There is no circuit/wiring search and no circuit-wide truth table. -/
theorem zero_companion_AND_root_source_impossible
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    {a b cc : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .andLike a b cc)
    (hgroot : F.g = F.root) : False := by
  rcases F.q_shape with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have hrRoot : (c.getD F.q GATE_DEFAULT).rhs = .gate F.root := by
      simpa only [hgroot] using hr
    obtain ⟨x, hblock, hdiff⟩ :=
      zero_companion_root_block_MOD_witness c hcan F b
    have hout := zero_companion_and_root_blocker_output_invariant
      c hcan F hqFn hgroot x (Or.inl ⟨⟨hl, hrRoot⟩, hblock⟩)
    apply hdiff
    calc
      MOD 3 0 4 x = circuitOutput c x := (hcan.1.2.1 x).symm
      _ = circuitOutput c (zeroCompanionTripleFlip x F.u F.v F.w) := hout
      _ = MOD 3 0 4 (zeroCompanionTripleFlip x F.u F.v F.w) :=
        hcan.1.2.1 _
  · have hlRoot : (c.getD F.q GATE_DEFAULT).lhs = .gate F.root := by
      simpa only [hgroot] using hl
    obtain ⟨x, hblock, hdiff⟩ :=
      zero_companion_root_block_MOD_witness c hcan F a
    have hout := zero_companion_and_root_blocker_output_invariant
      c hcan F hqFn hgroot x (Or.inr ⟨⟨hlRoot, hr⟩, hblock⟩)
    apply hdiff
    calc
      MOD 3 0 4 x = circuitOutput c x := (hcan.1.2.1 x).symm
      _ = circuitOutput c (zeroCompanionTripleFlip x F.u F.v F.w) := hout
      _ = MOD 3 0 4 (zeroCompanionTripleFlip x F.u F.v F.w) :=
        hcan.1.2.1 _

/-- Consequently a companion reader using the retained root can only be a
third XOR, and the existing bad-witness index argument places root at 1.
This is a reduction of the SAME frontier witness; no extractor is rerun. -/
theorem zero_companion_root_source_forces_third_XOR_and_root_one
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hgroot : F.g = F.root) :
    F.root = 1 ∧
      ∃ qb : Bool, (c.getD F.q GATE_DEFAULT).fn = .xorLike qb := by
  have hqXOR : ∃ qb : Bool,
      (c.getD F.q GATE_DEFAULT).fn = .xorLike qb := by
    cases hqFn : (c.getD F.q GATE_DEFAULT).fn with
    | xorLike qb => exact ⟨qb, rfl⟩
    | andLike a b cc =>
        exact False.elim
          (zero_companion_AND_root_source_impossible
            c hcan F hqFn hgroot)
  obtain ⟨qb, hqFn⟩ := hqXOR
  obtain ⟨B⟩ := F.k_bad
  have hrootOne :=
    zero_companion_third_xor_forces_root_one c hcan F B hqFn
  exact ⟨hrootOne, qb, hqFn⟩

end L4R4SecondReaderAND
