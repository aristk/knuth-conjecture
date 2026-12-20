import KnuthConjecture.Small.L4R3CascadeLength

set_option autoImplicit false
namespace L4Parity
open L4Canonical
open L4R3Antichain
open L4R3CascadeLength
open L4R3ReplaceGateAt
open L4GraphReducedMinimal
open L4ActualGraphCounts
open L4SixGateActualSlack
open R1Star

theorem xor_into_and_left
    (x y s a b cc : Bool) :
    evalGate (.andLike a b cc)
        x
        (evalGate (.xorLike s) x y) =
      evalGate
        (.andLike
          a
          (xor (!a) (xor s b))
          cc)
        x y := by
  cases x <;> cases y <;>
    cases s <;> cases a <;> cases b <;>
    rfl

theorem xor_into_and_right
    (x y s a b cc : Bool) :
    evalGate (.andLike a b cc)
        (evalGate (.xorLike s) x y)
        x =
      evalGate
        (.andLike
          b
          (xor (!b) (xor s a))
          cc)
        x y := by
  cases x <;> cases y <;>
    cases s <;> cases a <;> cases b <;>
    rfl

theorem replaceGateAt_getD_self
    (c : Circuit)
    {k : Nat}
    (hk : k < c.length)
    (gd' : GateDef) :
    (replaceGateAt k gd' c).getD
        k GATE_DEFAULT = gd' := by
  induction c generalizing k with
  | nil =>
      simp at hk
  | cons gd rest ih =>
      cases k with
      | zero =>
          rfl
      | succ k =>
          have hk' : k < rest.length :=
            Nat.lt_of_succ_lt_succ hk
          simpa [replaceGateAt] using
            ih (k := k) hk'

theorem replaceGateAt_getD_of_ne
    (c : Circuit)
    {k q : Nat}
    (hk : k < c.length)
    (hq : q < c.length)
    (hne : q ≠ k)
    (gd' : GateDef) :
    (replaceGateAt k gd' c).getD
        q GATE_DEFAULT =
      c.getD q GATE_DEFAULT := by
  induction c generalizing k q with
  | nil =>
      simp at hk
  | cons gd rest ih =>
      cases k with
      | zero =>
          cases q with
          | zero =>
              exact False.elim (hne rfl)
          | succ q =>
              rfl
      | succ k =>
          have hk' : k < rest.length :=
            Nat.lt_of_succ_lt_succ hk
          cases q with
          | zero =>
              rfl
          | succ q =>
              have hq' : q < rest.length :=
                Nat.lt_of_succ_lt_succ hq
              have hne' : q ≠ k := by
                intro h
                apply hne
                exact congrArg Nat.succ h
              simpa [replaceGateAt] using
                ih (k := k) (q := q) hk' hq' hne'

private theorem fixInputWire_eq_gate_iff
    (i : Nat) (b : Bool)
    (w : Wire) (u : Nat) :
    fixInputWire i b w = Wire.gate u ↔
      w = Wire.gate u := by
  cases w with
  | inp j =>
      by_cases hji : j = i <;>
        simp [fixInputWire, hji]
  | gate k =>
      simp [fixInputWire]
  | const z =>
      simp [fixInputWire]

private theorem fixInput_reflects_gate_read
    (c : Circuit)
    (i : Nat) (b : Bool)
    {q u : Nat}
    (hq : q < c.length)
    (hread : ReadsGateAt (fixInput i b c) q u) :
    ReadsGateAt c q u := by
  have hqFixed :
      q < (fixInput i b c).length := by
    simpa [fixInput_length] using hq

  have hget :
      (fixInput i b c).getD q GATE_DEFAULT =
        fixInputGate i b
          (c.getD q GATE_DEFAULT) := by
    rw [
      getD_eq_get_of_lt
        (fixInput i b c) q hqFixed GATE_DEFAULT,
      getD_eq_get_of_lt c q hq GATE_DEFAULT,
      fixInput_get_of_lt c i b hq]

  unfold ReadsGateAt at hread ⊢
  rw [hget] at hread
  rcases hread with hL | hR
  · left
    simp only [fixInputGate] at hL
    exact
      (fixInputWire_eq_gate_iff
        i b (c.getD q GATE_DEFAULT).lhs u).1 hL
  · right
    simp only [fixInputGate] at hR
    exact
      (fixInputWire_eq_gate_iff
        i b (c.getD q GATE_DEFAULT).rhs u).1 hR

theorem unique_source_dead_after_fix_replace
    (c : Circuit)
    (i : Nat) (b : Bool)
    {u m : Nat}
    (hdegU : gateOutDeg c u = 1)
    (hm : m < c.length)
    (hmRead : ReadsGateAt c m u)
    (gd' : GateDef)
    (hnewL : gd'.lhs ≠ Wire.gate u)
    (hnewR : gd'.rhs ≠ Wire.gate u) :
    gateOutDeg
        (replaceGateAt m gd'
          (fixInput i b c))
        u = 0 := by
  let fixed := fixInput i b c
  let d := replaceGateAt m gd' fixed

  have hmFixed : m < fixed.length := by
    dsimp [fixed]
    simpa [fixInput_length] using hm

  have hlenD : d.length = c.length := by
    dsimp [d, fixed]
    rw [replaceGateAt_length]
    exact fixInput_length i b c

  unfold gateOutDeg
  apply filter_length_zero_of_forall_false
  intro q hqRange

  have hqD : q < d.length := by
    simpa using hqRange

  have hqC : q < c.length := by
    rw [hlenD] at hqD
    exact hqD

  by_cases hqm : q = m
  · subst q
    have hself : d.getD m GATE_DEFAULT = gd' := by
      dsimp [d]
      exact replaceGateAt_getD_self fixed hmFixed gd'
    rw [hself]
    simp [refsGateB, hnewL, hnewR]
  · have hsame :
        d.getD q GATE_DEFAULT =
          fixed.getD q GATE_DEFAULT := by
      dsimp [d]
      exact
        replaceGateAt_getD_of_ne
          fixed hmFixed
          (by
            dsimp [fixed]
            simpa [fixInput_length] using hqC)
          hqm gd'

    rw [hsame]
    have hrefFalse :
        refsGateB (fixed.getD q GATE_DEFAULT) u = false := by
      cases h : refsGateB (fixed.getD q GATE_DEFAULT) u with
      | false =>
          rfl
      | true =>
          have hqReadFixed : ReadsGateAt fixed q u := by
            unfold ReadsGateAt
            simpa [refsGateB] using h
          have hqRead : ReadsGateAt c q u :=
            fixInput_reflects_gate_read c i b hqC hqReadFixed
          have hqm' : q = m :=
            R1Star.gate_reader_unique_of_outDeg_one
              c u q m hdegU hqC hm hqRead hmRead
          exact False.elim (hqm hqm')

    exact hrefFalse

private theorem unique_source_dead_after_replace
    (c : Circuit)
    {u m : Nat}
    (hdegU : gateOutDeg c u = 1)
    (hm : m < c.length)
    (hmRead : ReadsGateAt c m u)
    (gd' : GateDef)
    (hnewL : gd'.lhs ≠ Wire.gate u)
    (hnewR : gd'.rhs ≠ Wire.gate u) :
    gateOutDeg
        (replaceGateAt m gd' c) u = 0 := by
  let d := replaceGateAt m gd' c

  have hlen : d.length = c.length := by
    dsimp [d]
    exact replaceGateAt_length c m gd'

  unfold gateOutDeg
  apply filter_length_zero_of_forall_false
  intro q hqRange

  have hqD : q < d.length := by
    simpa using hqRange

  have hqC : q < c.length := by
    rw [hlen] at hqD
    exact hqD

  by_cases hqm : q = m
  · subst q
    have hself : d.getD m GATE_DEFAULT = gd' := by
      dsimp [d]
      exact replaceGateAt_getD_self c hm gd'
    rw [hself]
    simp [refsGateB, hnewL, hnewR]
  · have hsame :
        d.getD q GATE_DEFAULT = c.getD q GATE_DEFAULT := by
      dsimp [d]
      exact replaceGateAt_getD_of_ne c hm hqC hqm gd'

    rw [hsame]
    cases h : refsGateB (c.getD q GATE_DEFAULT) u with
    | false =>
        rfl
    | true =>
        have hqRead : ReadsGateAt c q u := by
          unfold ReadsGateAt
          exact (refsGateB_true_iff_reads
            (c.getD q GATE_DEFAULT) u).1 h
        have heq : q = m :=
          R1Star.gate_reader_unique_of_outDeg_one
            c u q m hdegU hqC hm hqRead hmRead
        exact False.elim (hqm heq)

theorem unique_source_noRef_after_fix_replace
    (c : Circuit)
    (i : Nat) (b : Bool)
    {u m : Nat}
    (hdegU : gateOutDeg c u = 1)
    (hm : m < c.length)
    (hmRead : ReadsGateAt c m u)
    (gd' : GateDef)
    (hnewL : gd'.lhs ≠ Wire.gate u)
    (hnewR : gd'.rhs ≠ Wire.gate u) :
    noRefTo u
      (replaceGateAt m gd'
        (fixInput i b c)) := by
  apply L4GraphReducedMinimal.noRefTo_of_gateOutDeg_zero
  exact
    unique_source_dead_after_fix_replace
      c i b hdegU hm hmRead gd' hnewL hnewR

def syntacticConstGate
    (out : Bool) : GateDef :=
  { fn := GateFn.xorLike out
    lhs := Wire.const false
    rhs := Wire.const false }

/-- Replacing a gate that already evaluates to a constant preserves every
    computed gate value, including values below the output. -/
theorem replace_constant_gate_preserves_run
    (c : Circuit)
    (hwf : WFFrom 0 c)
    {m : Nat}
    (hm : m < c.length)
    {out : Bool}
    (hout :
      ∀ x : Nat → Bool,
        (runCircuitAux x [] c).getD m false = out) :
    ∀ x : Nat → Bool,
      runCircuitAux x []
          (replaceGateAt m (syntacticConstGate out) c) =
        runCircuitAux x [] c := by
  intro x
  apply runCircuitAux_replaceGateAt
  apply replacementCorrectFrom_of_computed x [] c hwf
    m hm (syntacticConstGate out)
    (by trivial) (by trivial)
  have hmEval := computedWireFrom_gate_eval c hwf x hm
  have hgate :
      computedWireFrom x [] c (Wire.gate m) = out := by
    simpa [computedWireFrom, getWire] using hout x
  calc
    evalGate (syntacticConstGate out).fn
        (computedWireFrom x [] c (syntacticConstGate out).lhs)
        (computedWireFrom x [] c (syntacticConstGate out).rhs) = out := by
          simp only [syntacticConstGate, computedWireFrom, getWire]
          cases out <;> rfl
    _ = computedWireFrom x [] c (Wire.gate m) := hgate.symm
    _ = evalGate (c.getD m GATE_DEFAULT).fn
          (computedWireFrom x [] c (c.getD m GATE_DEFAULT).lhs)
          (computedWireFrom x [] c (c.getD m GATE_DEFAULT).rhs) := hmEval

private theorem gate0_dead_after_local_replacement
    (c : Circuit)
    (hcan : Canonical40 c)
    {m : Nat}
    (hm : m < c.length)
    (h0deg : gateOutDeg c 0 = 1)
    (hmRead : ReadsGateAt c m 0)
    (gd' : GateDef)
    (hgdL : wireRefOk m gd'.lhs)
    (hgdR : wireRefOk m gd'.rhs)
    (hlocal :
      ∀ x : Nat → Bool,
        evalGate gd'.fn
            (computedWireFrom x [] c gd'.lhs)
            (computedWireFrom x [] c gd'.rhs) =
          evalGate
            (c.getD m GATE_DEFAULT).fn
            (computedWireFrom x [] c
              (c.getD m GATE_DEFAULT).lhs)
            (computedWireFrom x [] c
              (c.getD m GATE_DEFAULT).rhs))
    (hnewL : gd'.lhs ≠ Wire.gate 0)
    (hnewR : gd'.rhs ≠ Wire.gate 0) :
    False := by
  let d := replaceGateAt m gd' c

  have hwfD : WFFrom 0 d := by
    dsimp [d]
    exact WF_replaceGateAt c hcan.1.1 m gd' hgdL hgdR

  have houtD : ∀ x : Nat → Bool,
      circuitOutput d x = circuitOutput c x := by
    dsimp [d]
    exact circuitOutput_replaceGateAt c hcan.1.1 m hm gd'
      (by trivial) (by trivial) hlocal

  have hlenD : d.length = 6 := by
    rw [show d.length = c.length by
      dsimp [d]
      exact replaceGateAt_length c m gd', hcan.1.2.2]

  have hdead : gateOutDeg d 0 = 0 := by
    dsimp [d]
    exact unique_source_dead_after_replace
      c h0deg hm hmRead gd' hnewL hnewR

  have hsixD : SixGateMOD3_4 0 d := by
    refine ⟨hwfD, ?_, hlenD⟩
    intro x
    rw [houtD x]
    exact hcan.1.2.1 x

  have hminD :=
    lengthMinimalFor_of_sixGateMOD3_4 0 (by omega) d hsixD
  have hlive :=
    gates_live_of_lengthMinimal hminD 0 (by rw [hlenD]; omega)
  omega

/-- The prepared fixed circuit also retains the complete computed-value
    list and the edge from the blocked gate to its later consumer. -/
theorem canonical40_private_other_source_prepared
    (c : Circuit)
    (hcan : Canonical40 c)
    {i u m t : Nat}
    (hdegU : gateOutDeg c u = 1)
    (hmRead : ReadsGateAt c m u)
    (hblock : BlockedDirectAndAt c i m false)
    (ht : t < c.length)
    (hmt : m < t)
    (htRead : ReadsGateAt c t m) :
    ∃ out : Bool, ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        runCircuitAux x [] d =
          runCircuitAux x [] (fixInput i false c)) ∧
      d.length = c.length ∧
      noRefTo u d ∧
      ReadsGateAt d t m ∧
      (∀ x : Nat → Bool,
        (runCircuitAux x [] d).getD m false = out) := by
  have hm : m < c.length := hblock.1
  obtain ⟨out, hout⟩ :=
    blockedDirectAnd_constant_after_fix c hcan.1.1 hblock
  let fixed := fixInput i false c
  let gd' := syntacticConstGate out
  let d := replaceGateAt m gd' fixed
  have hwfFixed : WFFrom 0 fixed := by
    simpa [fixed] using WFFrom_fixInput 0 i false c hcan.1.1
  have hmFixed : m < fixed.length := by
    simpa [fixed, fixInput_length] using hm
  have htFixed : t < fixed.length := by
    simpa [fixed, fixInput_length] using ht
  have hwfD : WFFrom 0 d := by
    dsimp [d, gd']
    exact WF_replaceGateAt fixed hwfFixed m
      (syntacticConstGate out) (by trivial) (by trivial)
  have hrun : ∀ x : Nat → Bool,
      runCircuitAux x [] d = runCircuitAux x [] fixed := by
    dsimp [d, gd']
    exact replace_constant_gate_preserves_run
      fixed hwfFixed hmFixed (by simpa [fixed] using hout)
  have hlen : d.length = c.length := by
    dsimp [d, fixed]
    rw [replaceGateAt_length]
    exact fixInput_length i false c
  have hdead : gateOutDeg d u = 0 := by
    dsimp [d, gd', fixed]
    exact unique_source_dead_after_fix_replace
      c i false hdegU hm hmRead (syntacticConstGate out)
      (by simp [syntacticConstGate])
      (by simp [syntacticConstGate])
  have hnoref : noRefTo u d :=
    L4GraphReducedMinimal.noRefTo_of_gateOutDeg_zero d u hdead
  have hreadFixed : ReadsGateAt fixed t m := by
    simpa [fixed] using fixInput_preserves_gate_read
      c i false ht htRead
  have hreadD : ReadsGateAt d t m := by
    unfold ReadsGateAt at hreadFixed ⊢
    rw [show d.getD t GATE_DEFAULT =
        fixed.getD t GATE_DEFAULT by
      dsimp [d]
      exact replaceGateAt_getD_of_ne fixed hmFixed htFixed
        (by omega) gd']
    exact hreadFixed
  refine ⟨out, d, hwfD, ?_, hlen, hnoref, hreadD, ?_⟩
  · simpa [fixed] using hrun
  · intro x
    rw [hrun x]
    exact hout x

theorem canonical40_gate0_private_collision_impossible
    (c : Circuit)
    (hcan : Canonical40 c)
    {i j m : Nat}
    {s a b cc : Bool}
    (hm : m < c.length)
    (h0deg : gateOutDeg c 0 = 1)
    (h0sem :
      ∀ x : Nat → Bool,
        computedWireFrom x [] c (.gate 0) =
          evalGate (.xorLike s) (x i) (x j))
    (hmFn :
      (c.getD m GATE_DEFAULT).fn =
        GateFn.andLike a b cc)
    (hmShape :
      ((c.getD m GATE_DEFAULT).lhs = .inp i ∧
       (c.getD m GATE_DEFAULT).rhs = .gate 0) ∨
      ((c.getD m GATE_DEFAULT).lhs = .gate 0 ∧
       (c.getD m GATE_DEFAULT).rhs = .inp i)) :
    False := by
  have hmRead : ReadsGateAt c m 0 := by
    unfold ReadsGateAt
    rcases hmShape with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1

  rcases hmShape with hleft | hright
  · let gd' : GateDef :=
      ⟨GateFn.andLike
          a
          (xor (!a) (xor s b))
          cc,
        .inp i, .inp j⟩
    apply gate0_dead_after_local_replacement
      c hcan hm h0deg hmRead gd' (by trivial) (by trivial)
    · intro x
      dsimp [gd']
      rw [hmFn, hleft.1, hleft.2, h0sem x]
      simp only [computedWireFrom, getWire]
      exact (xor_into_and_left (x i) (x j) s a b cc).symm
    · simp [gd']
    · simp [gd']

  · let gd' : GateDef :=
      ⟨GateFn.andLike
          b
          (xor (!b) (xor s a))
          cc,
        .inp i, .inp j⟩
    apply gate0_dead_after_local_replacement
      c hcan hm h0deg hmRead gd' (by trivial) (by trivial)
    · intro x
      dsimp [gd']
      rw [hmFn, hright.1, hright.2, h0sem x]
      simp only [computedWireFrom, getWire]
      exact (xor_into_and_right (x i) (x j) s a b cc).symm
    · simp [gd']
    · simp [gd']

end L4Parity
