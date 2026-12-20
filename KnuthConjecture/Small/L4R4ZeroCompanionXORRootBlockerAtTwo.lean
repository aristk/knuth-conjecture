import KnuthConjecture.Small.L4R4XorActualRootCancellation

set_option autoImplicit false
namespace L4R4SecondReaderAND
open L4Canonical
open L4Parity
open R1Star
open CircuitTwoBadBridge

/-- A bad-witness blocker cannot be an arbitrary AND of the two retained
two-primary-input parities.  Both parity signals are invariant under the
simultaneous complement u,v,w.  The witness first attains its blocker at
cofactor weight one; the complement attains the SAME blocker at weight two,
which the existing MOD-sensitive-flip theorem forbids. -/
theorem zero_companion_bad_blocker_not_pair_xor_AND
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k)
    {r : Nat} {a b cc : Bool}
    (hr : r < c.length)
    (hblocker : B.blocker = .gate r)
    (hrFn : (c.getD r GATE_DEFAULT).fn = .andLike a b cc)
    (hrShape :
      ((c.getD r GATE_DEFAULT).lhs = .gate 0 ∧
       (c.getD r GATE_DEFAULT).rhs = .gate F.root) ∨
      ((c.getD r GATE_DEFAULT).lhs = .gate F.root ∧
       (c.getD r GATE_DEFAULT).rhs = .gate 0)) :
    False := by
  obtain ⟨x, hxk, hweight, hblockX⟩ :=
    zero_companion_bad_blocker_has_singleton_cofactor c hcan F B
  let y : Nat → Bool := fun t =>
    if t = F.u ∨ t = F.v ∨ t = F.w then !(x t) else x t
  have huFlip : y F.u = !(x F.u) := by simp [y]
  have hvFlip : y F.v = !(x F.v) := by simp [y]
  have hwFlip : y F.w = !(x F.w) := by simp [y]
  have hkStay : y F.k = false := by
    have hkw : F.k ≠ F.w := by
      rcases F.w_other with ⟨_, hj⟩ | ⟨_, hi⟩
      · simpa [hj] using F.k_ne_j
      · simpa [hi] using F.k_ne_i
    simp [y, F.k_ne_u, F.v_ne_k.symm, hkw, hxk]
  have hunit (t : Bool) :
      (if !t then (1 : Nat) else 0) +
      (if t then (1 : Nat) else 0) = 1 := by
    cases t <;> rfl
  have hweight' :
      (if x F.u then (1 : Nat) else 0) +
      (if x F.v then (1 : Nat) else 0) +
      (if x F.w then (1 : Nat) else 0) = 1 := by
    -- Unfold the private bit-count function *definitionally*; its name is
    -- intentionally NOT referenced from this downstream module.
    change
      (if x F.u then (1 : Nat) else 0) +
      (if x F.v then (1 : Nat) else 0) +
      (if x F.w then (1 : Nat) else 0) = 1 at hweight
    exact hweight
  have hnotOne :
      (if y F.u then (1 : Nat) else 0) +
      (if y F.v then (1 : Nat) else 0) +
      (if y F.w then (1 : Nat) else 0) ≠ 1 := by
    rw [huFlip, hvFlip, hwFlip]
    have hcu := hunit (x F.u)
    have hcv := hunit (x F.v)
    have hcw := hunit (x F.w)
    omega
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hzeroLen : 0 < c.length := by omega
  have hrootLen : F.root < c.length :=
    Nat.lt_trans (Nat.lt_succ_self F.root) F.root_lt
  have hzeroEq : gateValue c x 0 = gateValue c y 0 := by
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x hzeroLen,
        CircuitTwoBadBridge.gateValue_eval c hwf y hzeroLen]
    rcases F.zero_shape with ⟨hl, hright⟩ | ⟨hl, hright⟩
    · rw [F.zero_fn, hl, hright]
      change evalGate (.xorLike F.zeroBias) (x F.u) (x F.v) =
        evalGate (.xorLike F.zeroBias) (y F.u) (y F.v)
      rw [huFlip, hvFlip]
      exact
        (xorLike_both_operands_complement
          F.zeroBias (x F.u) (x F.v)).symm
    · rw [F.zero_fn, hl, hright]
      change evalGate (.xorLike F.zeroBias) (x F.v) (x F.u) =
        evalGate (.xorLike F.zeroBias) (y F.v) (y F.u)
      rw [huFlip, hvFlip]
      exact
        (xorLike_both_operands_complement
          F.zeroBias (x F.v) (x F.u)).symm
  have hiFlip : y F.i = !(x F.i) := by
    rcases F.w_other with ⟨hui, _⟩ | ⟨_, hwi⟩
    · simpa [hui] using huFlip
    · simpa [hwi] using hwFlip
  have hjFlip : y F.j = !(x F.j) := by
    rcases F.w_other with ⟨_, hwj⟩ | ⟨huj, _⟩
    · simpa [hwj] using hwFlip
    · simpa [huj] using huFlip
  have hrootEq :
      gateValue c x F.root = gateValue c y F.root := by
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x hrootLen,
        CircuitTwoBadBridge.gateValue_eval c hwf y hrootLen,
        F.root_fn, F.root_l, F.root_r]
    change evalGate (.xorLike F.rootBias) (x F.i) (x F.j) =
      evalGate (.xorLike F.rootBias) (y F.i) (y F.j)
    rw [hiFlip, hjFlip]
    exact
      (xorLike_both_operands_complement
        F.rootBias (x F.i) (x F.j)).symm
  have hrEq : gateValue c x r = gateValue c y r := by
    rw [CircuitTwoBadBridge.gateValue_eval c hwf x hr,
        CircuitTwoBadBridge.gateValue_eval c hwf y hr]
    rcases hrShape with ⟨hl, hright⟩ | ⟨hl, hright⟩
    · rw [hrFn, hl, hright]
      simp only [R1Star.computedWire_gate, hzeroEq, hrootEq]
    · rw [hrFn, hl, hright]
      simp only [R1Star.computedWire_gate, hzeroEq, hrootEq]
  have hblockY :
      R1Star.computedWire c y B.blocker = B.blockValue := by
    rw [hblocker, R1Star.computedWire_gate, ← hrEq]
    simpa only [hblocker, R1Star.computedWire_gate] using hblockX
  have hnotOne' :
      (if y F.u then (1 : Nat) else 0) +
      (if y F.v then (1 : Nat) else 0) +
      (if y F.w then (1 : Nat) else 0) ≠ 1 := hnotOne
  have hforbidden :=
    zero_companion_bad_blocker_avoids_nonone
      c hcan F B y hkStay (by
        -- The conclusion here uses the imported, private count's
        -- definitional expansion; no inaccessible declaration is named.
        change
          (if y F.u then (1 : Nat) else 0) +
          (if y F.v then (1 : Nat) else 0) +
          (if y F.w then (1 : Nat) else 0) ≠ 1
        exact hnotOne')
  exact hforbidden hblockY

/-- The actual blocker cannot occupy gate two in the q=XOR,
g=root branch.  At position 2 its two distinct gate-valued operands would
necessarily be exactly gate 0 and the retained root (= gate 1), already
excluded by the previous semantic lemma. -/
theorem zero_companion_xor_root_bad_blocker_ne_gate_two
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k)
    {qb : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .xorLike qb)
    (hgroot : F.g = F.root) :
    B.blocker ≠ .gate 2 := by
  obtain ⟨r, a, b, cc, d, e, hblocker, hr, _hrq,
      hrFn, hL, hR⟩ :=
    zero_companion_xor_root_source_bad_path_shape
      c hcan F B hqFn hgroot
  intro hblock2
  have hrTwo : r = 2 := by
    injection (hblocker.symm.trans hblock2) with hidx
  have hrootOne : F.root = 1 :=
    zero_companion_third_xor_forces_root_one c hcan F B hqFn
  have hrC : r < c.length := Nat.lt_trans hr B.first_lt
  have href := WFFrom_getD 0 c hcan.1.1 r hrC
  have hd : d < r := by
    have hs := href.1
    rw [hL] at hs
    simpa [wireRefOk] using hs
  have he : e < r := by
    have hs := href.2
    rw [hR] at hs
    simpa [wireRefOk] using hs
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨_, _, hne⟩ :=
    L4FormulaUnrollBridge.graphReduced4_sources_valid_distinct
      c hcan.1.1 hred hrC
  have hde : d ≠ e := by
    intro heq
    apply hne
    rw [hL, hR, heq]
  have hPair : (d = 0 ∧ e = F.root) ∨
      (d = F.root ∧ e = 0) := by
    omega
  apply zero_companion_bad_blocker_not_pair_xor_AND
    c hcan F B hrC hblocker hrFn
  rcases hPair with ⟨hd0, heRoot⟩ | ⟨hdRoot, he0⟩
  · exact Or.inl ⟨by simpa [hd0] using hL,
      by simpa [heRoot] using hR⟩
  · exact Or.inr ⟨by simpa [hdRoot] using hL,
      by simpa [he0] using hR⟩

end L4R4SecondReaderAND
