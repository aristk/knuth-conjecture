import KnuthConjecture.Small.L4InputANDXorConsumerForcedThird

set_option autoImplicit false
namespace L4InputANDXorConsumerContraction
open L4Canonical
open L4Structural
open L4SixGateActualSlack
open L4GraphReducedMinimal
open L4InputANDXorConsumerProgress2
open L4R3ReplaceGateAt
open L4R3Antichain
open L4FormulaUnrollBridge

/-- `AND(x_i,x_j) XOR x_i` is again one shifted AND, with the OTHER
literal polarity flipped. -/
theorem xor_inputAnd_left_absorb
    (xi xj a b cc aq : Bool) :
    evalGate (.andLike a (!b) (xor (xor cc a) aq)) xi xj =
      evalGate (.xorLike aq)
        (evalGate (.andLike a b cc) xi xj) xi := by
  cases xi <;> cases xj <;> cases a <;> cases b <;>
    cases cc <;> cases aq <;> rfl

/-- Same identity with the XOR operands reversed. -/
theorem xor_inputAnd_left_absorb_rev
    (xi xj a b cc aq : Bool) :
    evalGate (.andLike a (!b) (xor (xor cc a) aq)) xi xj =
      evalGate (.xorLike aq) xi
        (evalGate (.andLike a b cc) xi xj) := by
  cases xi <;> cases xj <;> cases a <;> cases b <;>
    cases cc <;> cases aq <;> rfl

/-- `AND(x_i,x_j) XOR x_j` flips the FIRST literal polarity. -/
theorem xor_inputAnd_right_absorb
    (xi xj a b cc aq : Bool) :
    evalGate (.andLike (!a) b (xor (xor cc b) aq)) xi xj =
      evalGate (.xorLike aq)
        (evalGate (.andLike a b cc) xi xj) xj := by
  cases xi <;> cases xj <;> cases a <;> cases b <;>
    cases cc <;> cases aq <;> rfl

/-- Same identity with the XOR operands reversed. -/
theorem xor_inputAnd_right_absorb_rev
    (xi xj a b cc aq : Bool) :
    evalGate (.andLike (!a) b (xor (xor cc b) aq)) xi xj =
      evalGate (.xorLike aq) xj
        (evalGate (.andLike a b cc) xi xj) := by
  cases xi <;> cases xj <;> cases a <;> cases b <;>
    cases cc <;> cases aq <;> rfl

/-- Outside the replaced position, `replaceGateAt` leaves `getD` unchanged. -/
theorem getD_replaceGateAt_of_ne
    (c : Circuit) (q s : Nat) (gd' : GateDef)
    (hs : s < c.length) (hsq : s ≠ q) :
    (replaceGateAt q gd' c).getD s GATE_DEFAULT =
      c.getD s GATE_DEFAULT := by
  induction c generalizing q s with
  | nil =>
      simp at hs
  | cons gd rest ih =>
      cases q with
      | zero =>
          cases s with
          | zero => exact False.elim (hsq rfl)
          | succ s =>
              simp [replaceGateAt]
      | succ q =>
          cases s with
          | zero => rfl
          | succ s =>
              have hs' : s < rest.length := by simpa using hs
              have hsq' : s ≠ q := by
                intro h
                apply hsq
                omega
              simpa [replaceGateAt] using
                ih (q := q) (s := s) hs' hsq'

/-- At the replaced in-range position, `getD` returns the replacement. -/
theorem getD_replaceGateAt_self
    (c : Circuit) (q : Nat) (gd' : GateDef)
    (hq : q < c.length) :
    (replaceGateAt q gd' c).getD q GATE_DEFAULT = gd' := by
  induction c generalizing q with
  | nil => simp at hq
  | cons gd rest ih =>
      cases q with
      | zero => rfl
      | succ q =>
          have hq' : q < rest.length := by simpa using hq
          simpa [replaceGateAt] using ih (q := q) hq'

/-- Generic dead-gate contradiction after a semantics-preserving replacement
of the unique consumer. -/
theorem canonical40_replace_unique_consumer_without_ref_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {p q : Nat} (gd' : GateDef)
    (hpq : p < q) (hq : q < c.length)
    (hunique : ∀ s : Nat, s < c.length → ReadsGateAt c s p → s = q)
    (hnewNoRead :
      gd'.lhs ≠ .gate p ∧ gd'.rhs ≠ .gate p)
    (hnewL : wireRefOk q gd'.lhs)
    (hnewR : wireRefOk q gd'.rhs)
    (hlocal :
      ∀ x : Nat → Bool,
        evalGate gd'.fn
            (computedWireFrom x [] c gd'.lhs)
            (computedWireFrom x [] c gd'.rhs) =
          evalGate (c.getD q GATE_DEFAULT).fn
            (computedWireFrom x [] c
              (c.getD q GATE_DEFAULT).lhs)
            (computedWireFrom x [] c
              (c.getD q GATE_DEFAULT).rhs)) :
    False := by
  let c' := replaceGateAt q gd' c
  have hwf' : WFFrom 0 c' := by
    exact WF_replaceGateAt c hcan.1.1 q gd' hnewL hnewR
  have hsame : ∀ x : Nat → Bool,
      circuitOutput c' x = circuitOutput c x := by
    exact circuitOutput_replaceGateAt
      c hcan.1.1 q hq gd' hnewL hnewR hlocal
  have hcomp' : ∀ x : Nat → Bool,
      circuitOutput c' x = MOD 3 0 4 x := by
    intro x
    rw [hsame x]
    exact hcan.1.2.1 x
  have hlen' : c'.length = c.length := by
    exact replaceGateAt_length c q gd'
  have hmin : LengthMinimalFor (MOD 3 0 4) c :=
    lengthMinimalFor_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have hmin' : LengthMinimalFor (MOD 3 0 4) c' :=
    lengthMinimalFor_of_same_length hmin hwf' hcomp' hlen'
  have hpInternal' : p + 1 < c'.length := by
    rw [hlen']
    omega
  have hlive : 0 < gateOutDeg c' p :=
    gates_live_of_lengthMinimal hmin' p hpInternal'
  obtain ⟨s, hs', hsread'⟩ :=
    exists_gate_consumer_of_outDeg_pos c' hlive
  by_cases hsq : s = q
  · subst s
    have hget := getD_replaceGateAt_self c q gd' hq
    have hreadNew : gd'.lhs = .gate p ∨ gd'.rhs = .gate p := by
      rw [hget] at hsread'
      exact hsread'
    exact hreadNew.elim
      (fun h => hnewNoRead.1 h)
      (fun h => hnewNoRead.2 h)
  · have hs : s < c.length := by
      rw [hlen'] at hs'
      exact hs'
    have hget := getD_replaceGateAt_of_ne c q s gd' hs hsq
    have hsread : ReadsGateAt c s p := by
      rw [hget] at hsread'
      exact hsread'
    exact hsq (hunique s hs hsread)

/-- If the XOR consumer reads the LEFT raw input `i` as its other source,
the fragment contracts and violates length minimality. -/
theorem canonical40_xor_consumer_cannot_read_left_input
    (c : Circuit) (hcan : Canonical40 c)
    {p q i j : Nat} {a b cc aq : Bool}
    (hpq : p < q) (hq : q < c.length)
    (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hL : (c.getD p GATE_DEFAULT).lhs = .inp i)
    (hR : (c.getD p GATE_DEFAULT).rhs = .inp j)
    (hqfn : (c.getD q GATE_DEFAULT).fn = GateFn.xorLike aq)
    (hshape :
      ((c.getD q GATE_DEFAULT).lhs = .gate p ∧
       (c.getD q GATE_DEFAULT).rhs = .inp i) ∨
      ((c.getD q GATE_DEFAULT).rhs = .gate p ∧
       (c.getD q GATE_DEFAULT).lhs = .inp i))
    (hunique : ∀ s : Nat, s < c.length → ReadsGateAt c s p → s = q) :
    False := by
  let gd' : GateDef :=
    { fn := .andLike a (!b) (xor (xor cc a) aq)
      lhs := .inp i
      rhs := .inp j }
  have hnewNoRead : gd'.lhs ≠ .gate p ∧ gd'.rhs ≠ .gate p := by
    simp [gd']
  have hnewL : wireRefOk q gd'.lhs := by simp [gd', wireRefOk]
  have hnewR : wireRefOk q gd'.rhs := by simp [gd', wireRefOk]
  apply canonical40_replace_unique_consumer_without_ref_impossible
    c hcan gd' hpq hq hunique hnewNoRead hnewL hnewR
  intro x
  have hp : p < c.length := by omega
  have hpval := computedWireFrom_gate_eval c hcan.1.1 x hp
  rw [hfn, hL, hR] at hpval
  rcases hshape with hs | hs
  · rw [hqfn, hs.1, hs.2]
    change
      evalGate (.andLike a (!b) (xor (xor cc a) aq))
          (x i) (x j) =
        evalGate (.xorLike aq)
          (computedWireFrom x [] c (.gate p)) (x i)
    rw [hpval]
    exact xor_inputAnd_left_absorb (x i) (x j) a b cc aq
  · rw [hqfn, hs.1, hs.2]
    change
      evalGate (.andLike a (!b) (xor (xor cc a) aq))
          (x i) (x j) =
        evalGate (.xorLike aq)
          (x i) (computedWireFrom x [] c (.gate p))
    rw [hpval]
    exact xor_inputAnd_left_absorb_rev (x i) (x j) a b cc aq

/-- Symmetric contraction when the XOR consumer reads the RIGHT raw input. -/
theorem canonical40_xor_consumer_cannot_read_right_input
    (c : Circuit) (hcan : Canonical40 c)
    {p q i j : Nat} {a b cc aq : Bool}
    (hpq : p < q) (hq : q < c.length)
    (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hL : (c.getD p GATE_DEFAULT).lhs = .inp i)
    (hR : (c.getD p GATE_DEFAULT).rhs = .inp j)
    (hqfn : (c.getD q GATE_DEFAULT).fn = GateFn.xorLike aq)
    (hshape :
      ((c.getD q GATE_DEFAULT).lhs = .gate p ∧
       (c.getD q GATE_DEFAULT).rhs = .inp j) ∨
      ((c.getD q GATE_DEFAULT).rhs = .gate p ∧
       (c.getD q GATE_DEFAULT).lhs = .inp j))
    (hunique : ∀ s : Nat, s < c.length → ReadsGateAt c s p → s = q) :
    False := by
  let gd' : GateDef :=
    { fn := .andLike (!a) b (xor (xor cc b) aq)
      lhs := .inp i
      rhs := .inp j }
  have hnewNoRead : gd'.lhs ≠ .gate p ∧ gd'.rhs ≠ .gate p := by
    simp [gd']
  have hnewL : wireRefOk q gd'.lhs := by simp [gd', wireRefOk]
  have hnewR : wireRefOk q gd'.rhs := by simp [gd', wireRefOk]
  apply canonical40_replace_unique_consumer_without_ref_impossible
    c hcan gd' hpq hq hunique hnewNoRead hnewL hnewR
  intro x
  have hp : p < c.length := by omega
  have hpval := computedWireFrom_gate_eval c hcan.1.1 x hp
  rw [hfn, hL, hR] at hpval
  rcases hshape with hs | hs
  · rw [hqfn, hs.1, hs.2]
    change
      evalGate (.andLike (!a) b (xor (xor cc b) aq))
          (x i) (x j) =
        evalGate (.xorLike aq)
          (computedWireFrom x [] c (.gate p)) (x j)
    rw [hpval]
    exact xor_inputAnd_right_absorb (x i) (x j) a b cc aq
  · rw [hqfn, hs.1, hs.2]
    change
      evalGate (.andLike (!a) b (xor (xor cc b) aq))
          (x i) (x j) =
        evalGate (.xorLike aq)
          (x j) (computedWireFrom x [] c (.gate p))
    rw [hpval]
    exact xor_inputAnd_right_absorb_rev (x i) (x j) a b cc aq

/-- Clean consequence for the normalized input-AND/XOR-consumer package:
`q` reads neither raw input of the AND. -/
theorem canonical40_xor_consumer_reads_neither_raw_input
    (c : Circuit) (hcan : Canonical40 c)
    (hconsumer : HasInputANDXorConsumer c) :
    ∃ p q i j : Nat, ∃ a b cc aq : Bool, ∃ w : Wire,
      p < q ∧ q < c.length ∧ i < 4 ∧ j < 4 ∧ i ≠ j ∧
      (c.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc ∧
      (c.getD p GATE_DEFAULT).lhs = .inp i ∧
      (c.getD p GATE_DEFAULT).rhs = .inp j ∧
      (c.getD q GATE_DEFAULT).fn = GateFn.xorLike aq ∧
      (((c.getD q GATE_DEFAULT).lhs = .gate p ∧
        (c.getD q GATE_DEFAULT).rhs = w) ∨
       ((c.getD q GATE_DEFAULT).rhs = .gate p ∧
        (c.getD q GATE_DEFAULT).lhs = w)) ∧
      Source4Before q w ∧
      w ≠ .gate p ∧ w ≠ .inp i ∧ w ≠ .inp j ∧
      (∀ s : Nat, s < c.length → ReadsGateAt c s p → s = q) := by
  obtain ⟨p, q, i, j, a, b, cc, aq, w,
    hpq, hq, hi, hj, hij, hfn, hL, hR, hqfn,
    hshape, hwsrc, hwne, _hdeg, hunique⟩ :=
    canonical40_inputAnd_xor_consumer_normal_form c hcan hconsumer
  have hwi : w ≠ .inp i := by
    intro h
    have hbad :
        ((c.getD q GATE_DEFAULT).lhs = .gate p ∧
         (c.getD q GATE_DEFAULT).rhs = .inp i) ∨
        ((c.getD q GATE_DEFAULT).rhs = .gate p ∧
         (c.getD q GATE_DEFAULT).lhs = .inp i) := by
      simpa [h] using hshape
    exact canonical40_xor_consumer_cannot_read_left_input
      c hcan hpq hq hfn hL hR hqfn hbad hunique
  have hwj : w ≠ .inp j := by
    intro h
    have hbad :
        ((c.getD q GATE_DEFAULT).lhs = .gate p ∧
         (c.getD q GATE_DEFAULT).rhs = .inp j) ∨
        ((c.getD q GATE_DEFAULT).rhs = .gate p ∧
         (c.getD q GATE_DEFAULT).lhs = .inp j) := by
      simpa [h] using hshape
    exact canonical40_xor_consumer_cannot_read_right_input
      c hcan hpq hq hfn hL hR hqfn hbad hunique
  exact ⟨p, q, i, j, a, b, cc, aq, w,
    hpq, hq, hi, hj, hij, hfn, hL, hR, hqfn,
    hshape, hwsrc, hwne, hwi, hwj, hunique⟩

end L4InputANDXorConsumerContraction
