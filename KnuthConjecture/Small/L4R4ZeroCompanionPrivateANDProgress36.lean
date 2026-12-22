import KnuthConjecture.Small.L4R4ZeroCompanionPrivateANDProgress35

set_option autoImplicit false
namespace L4R4SecondReaderAND
open L4Canonical
open L4Parity
open R1Star
open CircuitTwoBadBridge

private theorem private_triple_flip_weight_two
    {c : Circuit} (x : Nat → Bool) (F : R4ZeroCompanionSourceFrontier40 c)
    (hweight : bitCountCut (x F.u) + bitCountCut (x F.v) +
        bitCountCut (x F.w) = 1) :
    bitCountCut ((privateANDTripleFlip x F.u F.v F.w) F.u) +
      bitCountCut ((privateANDTripleFlip x F.u F.v F.w) F.v) +
        bitCountCut ((privateANDTripleFlip x F.u F.v F.w) F.w) = 2 := by
  have hu : (privateANDTripleFlip x F.u F.v F.w) F.u = !x F.u := by
    simp [privateANDTripleFlip]
  have hv : (privateANDTripleFlip x F.u F.v F.w) F.v = !x F.v := by
    simp [privateANDTripleFlip]
  have hw : (privateANDTripleFlip x F.u F.v F.w) F.w = !x F.w := by
    simp [privateANDTripleFlip]
  rw [hu, hv, hw]
  have flip (b : Bool) : bitCountCut (!b) + bitCountCut b = 1 := by cases b <;> rfl
  have := flip (x F.u)
  have := flip (x F.v)
  have := flip (x F.w)
  omega

/-- If a saved bad-witness blocker is a gate before q, the triple-flip
invariant preserves its attained value on a forbidden weight-two cofactor. -/
theorem zero_companion_bad_gate_blocker_not_pre_reader
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k) {r : Nat}
    (hblocker : B.blocker = .gate r) :
    F.q ≤ r ∧ r < B.first := by
  obtain ⟨s, hblockerS, hsFirst, _⟩ :=
    bad_witness_blocker_is_earlier_gate c hcan F.k_lt B
  have hrs : r = s := Wire.gate.inj (hblocker.symm.trans hblockerS)
  have hrFirst : r < B.first := by simpa [hrs] using hsFirst
  have hnotBefore : ¬ r < F.q := by
    intro hrq
    obtain ⟨x, hxk, hweight, hblock⟩ :=
      zero_companion_bad_blocker_has_singleton_cofactor c hcan F B
    let y := privateANDTripleFlip x F.u F.v F.w
    have hwk : F.w ≠ F.k := by
      rcases F.w_other with ⟨_, hw⟩ | ⟨_, hw⟩
      · rw [hw]
        exact F.k_ne_j.symm
      · rw [hw]
        exact F.k_ne_i.symm
    have hyk : y F.k = false := by
      have hku : F.k ≠ F.u := F.k_ne_u
      have hkv : F.k ≠ F.v := F.v_ne_k.symm
      have hkw : F.k ≠ F.w := hwk.symm
      simpa [y] using
        (privateANDTripleFlip_off x F.u F.v F.w F.k hku hkv hkw).trans hxk
    have hweightY : bitCountCut (y F.u) + bitCountCut (y F.v) +
        bitCountCut (y F.w) = 2 := by
      simpa [y] using private_triple_flip_weight_two x F hweight
    have hrSame := zero_companion_pre_reader_flip_invariant
      c hcan F x r hrq
    have hblockSame : R1Star.computedWire c x B.blocker =
        R1Star.computedWire c y B.blocker := by
      rw [hblocker, R1Star.computedWire_gate, R1Star.computedWire_gate]
      exact hrSame
    have hblockY : R1Star.computedWire c y B.blocker = B.blockValue :=
      hblockSame.symm.trans hblock
    exact zero_companion_bad_blocker_avoids_nonone
      c hcan F B y hyk (by omega) hblockY
  have hqle : F.q ≤ r := Nat.le_of_not_gt hnotBefore
  exact ⟨hqle, hrFirst⟩

private theorem private_and_fixed_v_mod_pair
    {c : Circuit} (F : R4ZeroCompanionSourceFrontier40 c)
    (phase : Bool) :
    let x : Nat → Bool := fun t => if t = F.v then phase else false
    let y : Nat → Bool :=
      fun t => if t = F.v then phase else if t = F.u ∨ t = F.w then true else false
    x F.k = false ∧ y F.k = false ∧
    x F.v = phase ∧ y F.v = phase ∧
    x F.u = false ∧ y F.u = true ∧
    x F.w = false ∧ y F.w = true ∧
    MOD 3 0 4 x ≠ MOD 3 0 4 y := by
  let x : Nat → Bool := fun t => if t = F.v then phase else false
  let y : Nat → Bool :=
    fun t => if t = F.v then phase else if t = F.u ∨ t = F.w then true else false
  have huw : F.u ≠ F.w := by
    rcases F.w_other with ⟨hui, hwj⟩ | ⟨huj, hwi⟩
    · rw [hui, hwj]
      exact F.ij_ne
    · rw [huj, hwi]
      exact F.ij_ne.symm
  have hwk : F.w ≠ F.k := by
    rcases F.w_other with ⟨_, hwj⟩ | ⟨_, hwi⟩
    · rw [hwj]
      exact F.k_ne_j.symm
    · rw [hwi]
      exact F.k_ne_i.symm
  have hxk : x F.k = false := by simp [x, F.v_ne_k.symm]
  have hyk : y F.k = false := by
    simp [y, F.v_ne_k.symm, F.k_ne_u, hwk.symm]
  have hxv : x F.v = phase := by simp [x]
  have hyv : y F.v = phase := by simp [y]
  have hxu : x F.u = false := by simp [x, F.v_ne_u.symm]
  have hyu : y F.u = true := by simp [y, F.v_ne_u.symm, huw]
  have hxw : x F.w = false := by simp [x, F.v_ne_w.symm]
  have hyw : y F.w = true := by simp [y, F.v_ne_w.symm, huw.symm]
  have hcountX : popcountBelow 4 x = bitCountCut phase := by
    rw [popcountBelow4_eq_named_cut x
      F.v_lt F.u_lt F.w_lt F.k_lt
      F.v_ne_u F.v_ne_w F.v_ne_k huw
      F.k_ne_u.symm hwk]
    simp [hxv, hxu, hxw, hxk, bitCountCut]
  have hcountY : popcountBelow 4 y = bitCountCut phase + 2 := by
    rw [popcountBelow4_eq_named_cut y
      F.v_lt F.u_lt F.w_lt F.k_lt
      F.v_ne_u F.v_ne_w F.v_ne_k huw
      F.k_ne_u.symm hwk]
    simp [hyv, hyu, hyw, hyk, bitCountCut]
  refine ⟨hxk, hyk, hxv, hyv, hxu, hyu, hxw, hyw, ?_⟩
  cases phase with
  | false =>
    unfold MOD
    rw [hcountX, hcountY]
    simp [bitCountCut]
  | true =>
    unfold MOD
    rw [hcountX, hcountY]
    simp [bitCountCut]

theorem zero_companion_private_and_zero_feeds_source_impossible
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1)
    (hfeed : CircuitTwoBadBridge.gateReads c F.g (.gate 0))
    {a b cc : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .andLike a b cc) : False := by
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hzFan : gateOutDeg c 0 = 1 := by
    exact F.first 0 F.zeroBias F.root_pos F.zero_fn
  have hzeroLt : 0 < c.length := by
    have hrootLt : F.root < c.length :=
      Nat.lt_trans (Nat.lt_succ_self F.root) F.root_lt
    exact Nat.lt_trans F.root_pos hrootLt
  have hglt : F.g < c.length := Nat.lt_trans F.g_lt_q F.q_lt
  have hqReadsG :
      (c.getD F.q GATE_DEFAULT).lhs = .gate F.g ∨
      (c.getD F.q GATE_DEFAULT).rhs = .gate F.g := by
    rcases F.q_shape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Or.inr hr
    · exact Or.inl hl
  obtain ⟨_, _, _, hcut⟩ := zero_companion_primary_reader_cut c F
  have hrootLt : F.root < c.length := by
    exact Nat.lt_trans (Nat.lt_succ_self F.root) F.root_lt
  have hpairs : ∀ p : Nat, p < c.length →
      ((c.getD p GATE_DEFAULT).lhs = .gate 0 ∨
       (c.getD p GATE_DEFAULT).rhs = .gate 0) → p = F.g := by
    intro p hp hread
    exact R1Star.gate_reader_unique_of_outDeg_one
      c 0 p F.g hzFan hp hglt hread hfeed
  have hqreader : ∀ p : Nat, p < c.length →
      ((c.getD p GATE_DEFAULT).lhs = .gate F.g ∨
       (c.getD p GATE_DEFAULT).rhs = .gate F.g) → p = F.q := by
    intro p hp hread
    exact R1Star.gate_reader_unique_of_outDeg_one
      c F.g p F.q hpriv.2 hp F.q_lt hread hqReadsG
  rcases F.q_shape with ⟨hqL, hqR⟩ | ⟨hqL, hqR⟩
  · let phase := a
    let x : Nat → Bool := fun t => if t = F.v then phase else false
    let y : Nat → Bool :=
      fun t => if t = F.v then phase else if t = F.u ∨ t = F.w then true else false
    have hwitness := private_and_fixed_v_mod_pair F phase
    change x F.k = false ∧ y F.k = false ∧
      x F.v = phase ∧ y F.v = phase ∧
      x F.u = false ∧ y F.u = true ∧
      x F.w = false ∧ y F.w = true ∧
      MOD 3 0 4 x ≠ MOD 3 0 4 y at hwitness
    obtain ⟨hxk, hyk, hxv, hyv, hxu, hyu, hxw, hyw, hmod⟩ := hwitness
    have hoff : ∀ t : Nat, t ≠ F.u → t ≠ F.w → x t = y t := by
      intro t htu htw
      by_cases htv : t = F.v
      · simp [x, y, htv]
      · simp [x, y, htv, htu, htw]
    have hrootEq : gateValue c x F.root = gateValue c y F.root := by
      rw [CircuitTwoBadBridge.gateValue_eval c hwf x hrootLt,
          CircuitTwoBadBridge.gateValue_eval c hwf y hrootLt,
          F.root_fn, F.root_l, F.root_r]
      rcases F.w_other with ⟨hui, hwj⟩ | ⟨huj, hwi⟩
      · have hiX : x F.i = false := by simpa [hui] using hxu
        have hjX : x F.j = false := by simpa [hwj] using hxw
        have hiY : y F.i = true := by simpa [hui] using hyu
        have hjY : y F.j = true := by simpa [hwj] using hyw
        change evalGate (.xorLike F.rootBias) (x F.i) (x F.j) =
          evalGate (.xorLike F.rootBias) (y F.i) (y F.j)
        rw [hiX, hjX, hiY, hjY]
        exact (xorLike_both_operands_complement
          F.rootBias false false).symm
      · have hiX : x F.i = false := by simpa [hwi] using hxw
        have hjX : x F.j = false := by simpa [huj] using hxu
        have hiY : y F.i = true := by simpa [hwi] using hyw
        have hjY : y F.j = true := by simpa [huj] using hyu
        change evalGate (.xorLike F.rootBias) (x F.i) (x F.j) =
          evalGate (.xorLike F.rootBias) (y F.i) (y F.j)
        rw [hiX, hjX, hiY, hjY]
        exact (xorLike_both_operands_complement
          F.rootBias false false).symm
    have hqEq : gateValue c x F.q = gateValue c y F.q := by
      rw [CircuitTwoBadBridge.gateValue_eval c hwf x F.q_lt,
          CircuitTwoBadBridge.gateValue_eval c hwf y F.q_lt,
          hqFn, hqL, hqR]
      change evalGate (.andLike a b cc)
          (R1Star.computedWire c x (.inp F.v))
          (R1Star.computedWire c x (.gate F.g)) =
        evalGate (.andLike a b cc)
          (R1Star.computedWire c y (.inp F.v))
          (R1Star.computedWire c y (.gate F.g))
      rw [CircuitTwoBadBridge.computedWire_gate c x F.g,
          CircuitTwoBadBridge.computedWire_gate c y F.g]
      change evalGate (.andLike a b cc) (x F.v) (gateValue c x F.g) =
        evalGate (.andLike a b cc) (y F.v) (gateValue c y F.g)
      rw [hxv, hyv]
      exact (L4Parity.andLike_blocked_left a b cc _).trans
        (L4Parity.andLike_blocked_left a b cc _).symm
    have hvalues : ∀ p : Nat, p < c.length → p ≠ 0 → p ≠ F.g →
        gateValue c x p = gateValue c y p := by
      intro p
      induction p using Nat.strongRecOn with
      | ind p ih =>
          intro hp hp0 hpg
          by_cases hpr : p = F.root
          · subst p
            exact hrootEq
          by_cases hpq : p = F.q
          · subst p
            exact hqEq
          have hnoU : ¬ CircuitTwoBadBridge.gateReads c p (.inp F.u) := by
            intro hread
            rcases (hcut p hp).1 hread with hzero | hroot
            · exact hp0 hzero
            · exact hpr hroot
          have hnoW : ¬ CircuitTwoBadBridge.gateReads c p (.inp F.w) := by
            intro hread
            exact hpr ((hcut p hp).2.2.1 hread)
          have hwire : ∀ z : Wire,
              CircuitTwoBadBridge.gateReads c p z →
              R1Star.computedWire c x z = R1Star.computedWire c y z := by
            intro z hread
            cases z with
            | const _ => rfl
            | inp t =>
                have htu : t ≠ F.u := by
                  intro heq
                  subst t
                  exact hnoU hread
                have htw : t ≠ F.w := by
                  intro heq
                  subst t
                  exact hnoW hread
                exact hoff t htu htw
            | gate r =>
                by_cases hr0 : r = 0
                · subst r
                  have hreader := hpairs p hp hread
                  exact False.elim (hpg hreader)
                by_cases hrg : r = F.g
                · subst r
                  have hreader := hqreader p hp hread
                  exact False.elim (hpq hreader)
                by_cases hrr : r = F.root
                · subst r
                  simpa only [CircuitTwoBadBridge.computedWire_gate] using hrootEq
                by_cases hrq : r = F.q
                · subst r
                  simpa only [CircuitTwoBadBridge.computedWire_gate] using hqEq
                have hrp : r < p :=
                  CircuitTwoBadBridge.lt_of_gateReads_gate c hwf hp hread
                simpa only [CircuitTwoBadBridge.computedWire_gate] using
                  ih r hrp (by omega) (by omega) (by omega)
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
    have hlen : c.length = 6 := hcan.1.2.2
    have hpos : 0 < c.length := by omega
    have hlastZero : c.length - 1 ≠ 0 := by omega
    have hlastG : c.length - 1 ≠ F.g := by
      have hqLen := F.q_lt
      have hgq := F.g_lt_q
      omega
    have hout : circuitOutput c x = circuitOutput c y := by
      rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c x hpos,
          CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c y hpos]
      exact hvalues (c.length - 1) (by omega) hlastZero hlastG
    exact hmod ((hcan.1.2.1 x).symm.trans
      (hout.trans (hcan.1.2.1 y)))
  · let phase := b
    let x : Nat → Bool := fun t => if t = F.v then phase else false
    let y : Nat → Bool :=
      fun t => if t = F.v then phase else if t = F.u ∨ t = F.w then true else false
    have hwitness := private_and_fixed_v_mod_pair F phase
    change x F.k = false ∧ y F.k = false ∧
      x F.v = phase ∧ y F.v = phase ∧
      x F.u = false ∧ y F.u = true ∧
      x F.w = false ∧ y F.w = true ∧
      MOD 3 0 4 x ≠ MOD 3 0 4 y at hwitness
    obtain ⟨hxk, hyk, hxv, hyv, hxu, hyu, hxw, hyw, hmod⟩ := hwitness
    have hoff : ∀ t : Nat, t ≠ F.u → t ≠ F.w → x t = y t := by
      intro t htu htw
      by_cases htv : t = F.v
      · simp [x, y, htv]
      · simp [x, y, htv, htu, htw]
    have hrootEq : gateValue c x F.root = gateValue c y F.root := by
      rw [CircuitTwoBadBridge.gateValue_eval c hwf x hrootLt,
          CircuitTwoBadBridge.gateValue_eval c hwf y hrootLt,
          F.root_fn, F.root_l, F.root_r]
      rcases F.w_other with ⟨hui, hwj⟩ | ⟨huj, hwi⟩
      · have hiX : x F.i = false := by simpa [hui] using hxu
        have hjX : x F.j = false := by simpa [hwj] using hxw
        have hiY : y F.i = true := by simpa [hui] using hyu
        have hjY : y F.j = true := by simpa [hwj] using hyw
        change evalGate (.xorLike F.rootBias) (x F.i) (x F.j) =
          evalGate (.xorLike F.rootBias) (y F.i) (y F.j)
        rw [hiX, hjX, hiY, hjY]
        exact (xorLike_both_operands_complement
          F.rootBias false false).symm
      · have hiX : x F.i = false := by simpa [hwi] using hxw
        have hjX : x F.j = false := by simpa [huj] using hxu
        have hiY : y F.i = true := by simpa [hwi] using hyw
        have hjY : y F.j = true := by simpa [huj] using hyu
        change evalGate (.xorLike F.rootBias) (x F.i) (x F.j) =
          evalGate (.xorLike F.rootBias) (y F.i) (y F.j)
        rw [hiX, hjX, hiY, hjY]
        exact (xorLike_both_operands_complement
          F.rootBias false false).symm
    have hqEq : gateValue c x F.q = gateValue c y F.q := by
      rw [CircuitTwoBadBridge.gateValue_eval c hwf x F.q_lt,
          CircuitTwoBadBridge.gateValue_eval c hwf y F.q_lt,
          hqFn, hqL, hqR]
      change evalGate (.andLike a b cc)
          (R1Star.computedWire c x (.gate F.g))
          (R1Star.computedWire c x (.inp F.v)) =
        evalGate (.andLike a b cc)
          (R1Star.computedWire c y (.gate F.g))
          (R1Star.computedWire c y (.inp F.v))
      rw [CircuitTwoBadBridge.computedWire_gate c x F.g,
          CircuitTwoBadBridge.computedWire_gate c y F.g]
      change evalGate (.andLike a b cc) (gateValue c x F.g) (x F.v) =
        evalGate (.andLike a b cc) (gateValue c y F.g) (y F.v)
      rw [hxv, hyv]
      exact (L4Parity.andLike_blocked_right a b cc _).trans
        (L4Parity.andLike_blocked_right a b cc _).symm
    have hvalues : ∀ p : Nat, p < c.length → p ≠ 0 → p ≠ F.g →
        gateValue c x p = gateValue c y p := by
      intro p
      induction p using Nat.strongRecOn with
      | ind p ih =>
          intro hp hp0 hpg
          by_cases hpr : p = F.root
          · subst p
            exact hrootEq
          by_cases hpq : p = F.q
          · subst p
            exact hqEq
          have hnoU : ¬ CircuitTwoBadBridge.gateReads c p (.inp F.u) := by
            intro hread
            rcases (hcut p hp).1 hread with hzero | hroot
            · exact hp0 hzero
            · exact hpr hroot
          have hnoW : ¬ CircuitTwoBadBridge.gateReads c p (.inp F.w) := by
            intro hread
            exact hpr ((hcut p hp).2.2.1 hread)
          have hwire : ∀ z : Wire,
              CircuitTwoBadBridge.gateReads c p z →
              R1Star.computedWire c x z = R1Star.computedWire c y z := by
            intro z hread
            cases z with
            | const _ => rfl
            | inp t =>
                have htu : t ≠ F.u := by
                  intro heq
                  subst t
                  exact hnoU hread
                have htw : t ≠ F.w := by
                  intro heq
                  subst t
                  exact hnoW hread
                exact hoff t htu htw
            | gate r =>
                by_cases hr0 : r = 0
                · subst r
                  have hreader := hpairs p hp hread
                  exact False.elim (hpg hreader)
                by_cases hrg : r = F.g
                · subst r
                  have hreader := hqreader p hp hread
                  exact False.elim (hpq hreader)
                by_cases hrr : r = F.root
                · subst r
                  simpa only [CircuitTwoBadBridge.computedWire_gate] using hrootEq
                by_cases hrq : r = F.q
                · subst r
                  simpa only [CircuitTwoBadBridge.computedWire_gate] using hqEq
                have hrp : r < p :=
                  CircuitTwoBadBridge.lt_of_gateReads_gate c hwf hp hread
                simpa only [CircuitTwoBadBridge.computedWire_gate] using
                  ih r hrp (by omega) (by omega) (by omega)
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
    have hlen : c.length = 6 := hcan.1.2.2
    have hpos : 0 < c.length := by omega
    have hlastZero : c.length - 1 ≠ 0 := by omega
    have hlastG : c.length - 1 ≠ F.g := by
      have hqLen := F.q_lt
      have hgq := F.g_lt_q
      omega
    have hout : circuitOutput c x = circuitOutput c y := by
      rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c x hpos,
          CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c y hpos]
      exact hvalues (c.length - 1) (by omega) hlastZero hlastG
    exact hmod ((hcan.1.2.1 x).symm.trans
      (hout.trans (hcan.1.2.1 y)))

/-- A q-reader cannot depend syntactically on the bad input k: then q
would be an AND depending on k at or before its saved first nonlinear gate,
but every blocker lies at or after q and strictly before that first gate. -/
theorem zero_companion_private_and_source_independent_k
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    {a b cc : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .andLike a b cc) :
    ¬ R1Star.SynDepends c F.k (.gate F.g) := by
  obtain ⟨B⟩ := F.k_bad
  obtain ⟨r, hblocker, hrFirst, _⟩ :=
    bad_witness_blocker_is_earlier_gate c hcan F.k_lt B
  have hqLe : F.q ≤ r :=
    (zero_companion_bad_gate_blocker_not_pre_reader
      c hcan F B hblocker).1
  have hqReadsG :
      (c.getD F.q GATE_DEFAULT).lhs = .gate F.g ∨
      (c.getD F.q GATE_DEFAULT).rhs = .gate F.g := by
    rcases F.q_shape with ⟨_, hr⟩ | ⟨hl, _⟩
    · exact Or.inr hr
    · exact Or.inl hl
  intro hdep
  have hdepQ : R1Star.SynDepends c F.k (.gate F.q) := by
    rcases hqReadsG with hl | hr
    · apply R1Star.SynDepends.gate_l
      rw [hl]
      exact hdep
    · apply R1Star.SynDepends.gate_r
      rw [hr]
      exact hdep
  have hfirstLe : B.first ≤ F.q :=
    B.first_min F.q F.q_lt ⟨a, b, cc, hqFn⟩ hdepQ
  omega

/-- The private source g has two different, positive, earlier gate sources.
All four direct input wires are exhausted, and gate zero is excluded by the
semantic cut; GraphReduced supplies two valid distinct sources. -/
theorem zero_companion_private_and_source_has_two_positive_gate_inputs
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hpriv : F.g ≠ F.root ∧ gateOutDeg c F.g = 1)
    {a b cc : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .andLike a b cc) :
    ∃ d e : Nat,
      0 < d ∧ d < F.g ∧ 0 < e ∧ e < F.g ∧ d ≠ e ∧
      (c.getD F.g GATE_DEFAULT).lhs = .gate d ∧
      (c.getD F.g GATE_DEFAULT).rhs = .gate e := by
  have hnoZero : ¬ CircuitTwoBadBridge.gateReads c F.g (.gate 0) := by
    intro hfeed
    exact zero_companion_private_and_zero_feeds_source_impossible
      c hcan F hpriv hfeed hqFn
  have hnoK := zero_companion_private_and_source_independent_k
    c hcan F hqFn
  have hnoNamed := zero_companion_private_source_no_named_raw_operands
    c F hpriv
  have hnoRaw : ∀ t : Nat, t < 4 →
      ¬ CircuitTwoBadBridge.gateReads c F.g (.inp t) := by
    intro t ht hread
    have huw : F.u ≠ F.w := by
      rcases F.w_other with ⟨hui, hwj⟩ | ⟨huj, hwi⟩
      · rw [hui, hwj]
        exact F.ij_ne
      · rw [huj, hwi]
        exact F.ij_ne.symm
    have hwk : F.w ≠ F.k := by
      rcases F.w_other with ⟨_, hwj⟩ | ⟨_, hwi⟩
      · rw [hwj]
        exact F.k_ne_j.symm
      · rw [hwi]
        exact F.k_ne_i.symm
    have huv : F.u ≠ F.v := F.v_ne_u.symm
    have huk : F.u ≠ F.k := F.k_ne_u.symm
    have hvw : F.v ≠ F.w := F.v_ne_w
    have hvk : F.v ≠ F.k := F.v_ne_k
    have hu4 : F.u < 4 := F.u_lt
    have hv4 : F.v < 4 := F.v_lt
    have hw4 : F.w < 4 := F.w_lt
    have hk4 : F.k < 4 := F.k_lt
    have hcase : t = F.u ∨ t = F.v ∨ t = F.w ∨ t = F.k := by
      omega
    rcases hcase with hu | hv | hw | hk
    · subst t
      exact hnoNamed.1 hread
    · subst t
      exact hnoNamed.2.1 hread
    · subst t
      exact hnoNamed.2.2 hread
    · subst t
      apply hnoK
      rcases hread with hl | hr
      · apply R1Star.SynDepends.gate_l
        rw [hl]
        exact R1Star.SynDepends.inp
      · apply R1Star.SynDepends.gate_r
        rw [hr]
        exact R1Star.SynDepends.inp
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hglt : F.g < c.length := Nat.lt_trans F.g_lt_q F.q_lt
  obtain ⟨hleftValid, hrightValid, hdistinct⟩ :=
    L4FormulaUnrollBridge.graphReduced4_sources_valid_distinct
      c hcan.1.1 hred hglt
  have hsource (z : Wire)
      (hz : CircuitTwoBadBridge.gateReads c F.g z)
      (hvalid : L4FormulaUnrollBridge.Source4Before F.g z) :
      ∃ d : Nat, 0 < d ∧ d < F.g ∧ z = .gate d := by
    rcases L4R4ConeANDSemanticEscape.source4Before_shape
        F.g z hvalid with ⟨t, ht, hraw⟩ | ⟨d, hd, hgate⟩
    · exact False.elim (hnoRaw t ht (by rw [hraw] at hz; exact hz))
    · have hdNeZero : d ≠ 0 := by
        intro hd0
        apply hnoZero
        rw [hgate, hd0] at hz
        exact hz
      exact ⟨d, Nat.pos_of_ne_zero hdNeZero, hd, hgate⟩
  obtain ⟨d, hdPos, hdLt, hdWire⟩ :=
    hsource _ (Or.inl rfl) hleftValid
  obtain ⟨e, hePos, heLt, heWire⟩ :=
    hsource _ (Or.inr rfl) hrightValid
  have hde : d ≠ e := by
    intro heq
    apply hdistinct
    rw [hdWire, heWire, heq]
  exact ⟨d, e, hdPos, hdLt, hePos, heLt, hde, hdWire, heWire⟩

end L4R4SecondReaderAND
