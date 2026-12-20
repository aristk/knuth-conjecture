import KnuthConjecture.Small.L4FormulaFanoutOneObstruction
import KnuthConjecture.Small.L4R4PrivateSourceDead

set_option autoImplicit false
namespace L4Parity
open L4Canonical
open L4R3Antichain
open L4R3ReplaceGateAt
open L4GraphReducedMinimal
open L4SixGateActualSlack
open R1Star

private theorem replaceAt_getD_self
    (c : Circuit) {k : Nat} (hk : k < c.length) (gd' : GateDef) :
    (replaceGateAt k gd' c).getD k GATE_DEFAULT = gd' := by
  induction c generalizing k with
  | nil => simp at hk
  | cons gd rest ih =>
      cases k with
      | zero => rfl
      | succ k =>
          have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
          simpa [replaceGateAt] using ih (k := k) hk'

private theorem replaceAt_getD_of_ne
    (c : Circuit) {k q : Nat}
    (hk : k < c.length) (hq : q < c.length) (hne : q ≠ k)
    (gd' : GateDef) :
    (replaceGateAt k gd' c).getD q GATE_DEFAULT = c.getD q GATE_DEFAULT := by
  induction c generalizing k q with
  | nil => simp at hk
  | cons gd rest ih =>
      cases k with
      | zero =>
          cases q with
          | zero => exact False.elim (hne rfl)
          | succ q => rfl
      | succ k =>
          have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
          cases q with
          | zero => rfl
          | succ q =>
              have hq' : q < rest.length := Nat.lt_of_succ_lt_succ hq
              have hne' : q ≠ k := by
                intro h
                exact hne (congrArg Nat.succ h)
              simpa [replaceGateAt] using ih (k := k) (q := q) hk' hq' hne'

private theorem Acount_cons_congr
    (gd : GateDef) {l l' : Circuit} (h : Acount l = Acount l') :
    Acount (gd :: l) = Acount (gd :: l') := by
  cases hgdfn : gd.fn with
  | xorLike t =>
      simp only [Acount, List.filter_cons, hgdfn]
      exact h
  | andLike t1 t2 t3 =>
      simp only [Acount, List.filter_cons, hgdfn]
      exact congrArg (fun n => n + 1) h

private theorem Acount_replaceAt_and_to_and
    (c : Circuit) {k : Nat} (hk : k < c.length) (gd' : GateDef)
    {a b cc a' b' cc' : Bool}
    (hold : (c.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hnew : gd'.fn = GateFn.andLike a' b' cc') :
    Acount (replaceGateAt k gd' c) = Acount c := by
  induction c generalizing k with
  | nil => simp at hk
  | cons gd rest ih =>
      cases k with
      | zero =>
          have hgd : gd.fn = GateFn.andLike a b cc := by simpa using hold
          show Acount (gd' :: rest) = Acount (gd :: rest)
          simp [Acount, hgd, hnew]
      | succ k =>
          have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
          have hold' : (rest.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc := by
            simpa using hold
          have hrec : Acount (replaceGateAt k gd' rest) = Acount rest :=
            ih (k := k) hk' hold'
          show Acount (gd :: replaceGateAt k gd' rest) = Acount (gd :: rest)
          exact Acount_cons_congr gd hrec

private theorem range_filter_length_congr
    (P Q : Nat → Bool) :
    ∀ n : Nat, (∀ q, q < n → P q = Q q) →
      ((List.range n).filter P).length = ((List.range n).filter Q).length := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro hagree
      rw [List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
      have h1 : ((List.range n).filter P).length = ((List.range n).filter Q).length :=
        ih (fun q hq => hagree q (by omega))
      have hPQ : P n = Q n := hagree n (by omega)
      have h2 : (([n]).filter P).length = (([n]).filter Q).length := by
        simp only [List.filter_cons, List.filter_nil, hPQ]
      omega

private theorem range_filter_length_drop_one
    (P Q : Nat → Bool) (m : Nat)
    (hPm : P m = true) (hQm : Q m = false) :
    ∀ n : Nat, m < n → (∀ q, q < n → q ≠ m → P q = Q q) →
      ((List.range n).filter Q).length + 1 =
        ((List.range n).filter P).length := by
  intro n
  induction n with
  | zero => intro hm _; omega
  | succ n ih =>
      intro hm hagree
      rw [List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
      by_cases hmn : m = n
      · subst hmn
        have h1 : ((List.range m).filter P).length =
            ((List.range m).filter Q).length :=
          range_filter_length_congr P Q m
            (fun q hq => hagree q (by omega) (by omega))
        have h2 : (([m]).filter P).length = 1 := by simp [hPm]
        have h3 : (([m]).filter Q).length = 0 := by simp [hQm]
        omega
      · have hm' : m < n := by omega
        have h1 := ih hm' (fun q hq hne => hagree q (by omega) hne)
        have hPQ : P n = Q n := hagree n (by omega) (by omega)
        have h2 : (([n]).filter P).length = (([n]).filter Q).length := by
          simp only [List.filter_cons, List.filter_nil, hPQ]
        omega

private theorem gateOutDeg_replaceAt_congr
    (c : Circuit) {k : Nat} (hk : k < c.length) (gd' : GateDef) (p : Nat)
    (hsame : refsGateB gd' p = refsGateB (c.getD k GATE_DEFAULT) p) :
    gateOutDeg (replaceGateAt k gd' c) p = gateOutDeg c p := by
  unfold gateOutDeg
  rw [replaceGateAt_length]
  refine range_filter_length_congr _ _ c.length ?_
  intro q hq
  by_cases hqk : q = k
  · subst hqk
    rw [replaceAt_getD_self c hk gd']
    exact hsame
  · rw [replaceAt_getD_of_ne c hk hq hqk gd']

private theorem gateOutDeg_replaceAt_drop
    (c : Circuit) {k : Nat} (hk : k < c.length) (gd' : GateDef) (p : Nat)
    (hold : refsGateB (c.getD k GATE_DEFAULT) p = true)
    (hnew : refsGateB gd' p = false) :
    gateOutDeg (replaceGateAt k gd' c) p + 1 = gateOutDeg c p := by
  unfold gateOutDeg
  rw [replaceGateAt_length]
  refine range_filter_length_drop_one _ _ k hold ?_ c.length hk ?_
  · rw [replaceAt_getD_self c hk gd']
    exact hnew
  · intro q hq hqk
    rw [replaceAt_getD_of_ne c hk hq hqk gd']

private theorem refsGateB_false_of_two_inputs
    (gd : GateDef) {i j : Nat}
    (hL : gd.lhs = Wire.inp i) (hR : gd.rhs = Wire.inp j) (p : Nat) :
    refsGateB gd p = false := by
  unfold refsGateB
  rw [hL, hR]
  rfl

private theorem canonical40_branching_source_fusion_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {p m : Nat} {s : Bool}
    (hp : p < c.length) (hm : m < c.length)
    (hBX : BX c = 1)
    (hpFn : (c.getD p GATE_DEFAULT).fn = GateFn.xorLike s)
    (hpDeg : gateOutDeg c p = 2)
    (gd' : GateDef)
    {a b cc a' b' cc' : Bool}
    (hmFn : (c.getD m GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hgdFn : gd'.fn = GateFn.andLike a' b' cc')
    {i' j' : Nat}
    (hgdL : gd'.lhs = Wire.inp i') (hgdR : gd'.rhs = Wire.inp j')
    (hmRefsP : refsGateB (c.getD m GATE_DEFAULT) p = true)
    (hmRefsOnlyP :
      ∀ q : Nat, refsGateB (c.getD m GATE_DEFAULT) q = true → q = p)
    (hlocal :
      ∀ x : Nat → Bool,
        evalGate gd'.fn
            (computedWireFrom x [] c gd'.lhs)
            (computedWireFrom x [] c gd'.rhs) =
          evalGate (c.getD m GATE_DEFAULT).fn
            (computedWireFrom x [] c (c.getD m GATE_DEFAULT).lhs)
            (computedWireFrom x [] c (c.getD m GATE_DEFAULT).rhs)) :
    False := by
  have hwf : WFFrom 0 c := hcan.1.1
  have hlen : c.length = 6 := hcan.1.2.2
  let d := replaceGateAt m gd' c

  have hdWF : WFFrom 0 d :=
    WF_replaceGateAt c hwf m gd'
      (by rw [hgdL]; trivial) (by rw [hgdR]; trivial)
  have hdLen : d.length = 6 := by
    dsimp [d]
    rw [replaceGateAt_length]
    exact hlen
  have hdOut : ∀ x : Nat → Bool, circuitOutput d x = MOD 3 0 4 x := by
    intro x
    dsimp [d]
    rw [circuitOutput_replaceGateAt c hwf m hm gd'
      (by rw [hgdL]; trivial) (by rw [hgdR]; trivial) hlocal x]
    exact hcan.1.2.1 x
  have hdAcount : Acount d = Acount c :=
    Acount_replaceAt_and_to_and c hm gd' hmFn hgdFn
  have hdCan : Canonical40 d := by
    refine ⟨⟨hdWF, hdOut, hdLen⟩, ?_⟩
    intro e he
    rw [hdAcount]
    exact hcan.2 e he

  obtain ⟨k, ak, hkInternal, hkFn, hkDeg⟩ :=
    L4FormulaFanoutOneObstruction.canonical40_has_branching_xor d hdCan
  have hk : k < c.length := by
    rw [hlen]
    rw [hdLen] at hkInternal
    omega
  have hkm : k ≠ m := by
    intro heq
    subst heq
    rw [replaceAt_getD_self c hm gd'] at hkFn
    rw [hgdFn] at hkFn
    cases hkFn
  have hkGate : d.getD k GATE_DEFAULT = c.getD k GATE_DEFAULT :=
    replaceAt_getD_of_ne c hm hk hkm gd'
  have hgdNoGate : ∀ q : Nat, refsGateB gd' q = false :=
    refsGateB_false_of_two_inputs gd' hgdL hgdR

  by_cases hkp : k = p
  · subst k
    have hdrop : gateOutDeg d p + 1 = gateOutDeg c p :=
      gateOutDeg_replaceAt_drop c hm gd' p hmRefsP (hgdNoGate p)
    rw [hpDeg] at hdrop
    omega
  · have hmRefsK : refsGateB (c.getD m GATE_DEFAULT) k = false := by
      cases hkRefs : refsGateB (c.getD m GATE_DEFAULT) k with
      | false => rfl
      | true => exact False.elim (hkp (hmRefsOnlyP k hkRefs))
    have hdegSame : gateOutDeg d k = gateOutDeg c k :=
      gateOutDeg_replaceAt_congr c hm gd' k
        (by rw [hgdNoGate k, hmRefsK])
    have hkDegC : gateOutDeg c k = 2 := by
      rw [← hdegSame]
      exact hkDeg
    have hkFnC : (c.getD k GATE_DEFAULT).fn = GateFn.xorLike ak := by
      rw [← hkGate]
      exact hkFn
    have hkMem : k ∈ L4R1Counting.bxPositions c := by
      unfold L4R1Counting.bxPositions
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr hk, ?_⟩
      have hkFnC' : ((c[k]?).getD GATE_DEFAULT).fn = GateFn.xorLike ak := by
        simpa only [List.getD_eq_getElem?_getD] using hkFnC
      have hxor : isXorGateB ((c[k]?).getD GATE_DEFAULT) = true := by
        simp [isXorGateB, hkFnC']
      have hdeg' : decide (2 ≤ gateOutDeg c k) = true := by simp [hkDegC]
      simp [hxor, hdeg']
    have hpMem : p ∈ L4R1Counting.bxPositions c := by
      unfold L4R1Counting.bxPositions
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr hp, ?_⟩
      have hpFn' : ((c[p]?).getD GATE_DEFAULT).fn = GateFn.xorLike s := by
        simpa only [List.getD_eq_getElem?_getD] using hpFn
      have hxor : isXorGateB ((c[p]?).getD GATE_DEFAULT) = true := by
        simp [isXorGateB, hpFn']
      have hdeg' : decide (2 ≤ gateOutDeg c p) = true := by simp [hpDeg]
      simp [hxor, hdeg']
    have hbxLen : (L4R1Counting.bxPositions c).length = 1 := by
      rw [L4R1Counting.bxPositions_length]
      exact hBX
    have hkp' :=
      R1Star.mem_unique_of_length_one
        (L4R1Counting.bxPositions c) hbxLen hkMem hpMem
    exact hkp hkp'

private theorem xorGate_comm (bias x y : Bool) :
    evalGate (.xorLike bias) x y = evalGate (.xorLike bias) y x := by
  simp [evalGate, Bool.xor_comm]

theorem canonical40_mixed_and_branching_source_collision_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {p i j m u : Nat} {s a b cc : Bool}
    (hp : p + 1 < c.length)
    (hBX : BX c = 1)
    (hpFn : (c.getD p GATE_DEFAULT).fn = GateFn.xorLike s)
    (hpDeg : gateOutDeg c p = 2)
    (hpL : (c.getD p GATE_DEFAULT).lhs = Wire.inp i)
    (hpR : (c.getD p GATE_DEFAULT).rhs = Wire.inp j)
    (hm : m < c.length)
    (hmFn : (c.getD m GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hu : u = i ∨ u = j)
    (hshape :
      ((c.getD m GATE_DEFAULT).lhs = Wire.inp u ∧
       (c.getD m GATE_DEFAULT).rhs = Wire.gate p) ∨
      ((c.getD m GATE_DEFAULT).lhs = Wire.gate p ∧
       (c.getD m GATE_DEFAULT).rhs = Wire.inp u)) :
    False := by
  have hpC : p < c.length := by omega
  have hrootSem : ∀ x : Nat → Bool,
      computedWireFrom x [] c (.gate p) =
        evalGate (.xorLike s) (x i) (x j) := by
    intro x
    have heval := computedWireFrom_gate_eval c hcan.1.1 x hpC
    rw [hpFn, hpL, hpR] at heval
    simpa [computedWireFrom, getWire] using heval
  have hinp : ∀ (x : Nat → Bool) (t : Nat),
      computedWireFrom x [] c (Wire.inp t) = x t := by
    intro x t
    rfl
  have hpRefsAtM : refsGateB (c.getD m GATE_DEFAULT) p = true := by
    rcases hshape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · unfold refsGateB
      rw [hl, hr]
      simp
    · unfold refsGateB
      rw [hl, hr]
      simp
  have hpRefsOnlyAtM :
      ∀ q : Nat, refsGateB (c.getD m GATE_DEFAULT) q = true → q = p := by
    intro q hq
    rcases hshape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · unfold refsGateB at hq
      rw [hl, hr] at hq
      have hq' : (p == q) = true := by simpa using hq
      exact (beq_iff_eq.mp hq').symm
    · unfold refsGateB at hq
      rw [hl, hr] at hq
      have hq' : (p == q) = true := by simpa using hq
      exact (beq_iff_eq.mp hq').symm

  rcases hu with hui | huj
  · subst u
    rcases hshape with ⟨hmL, hmR⟩ | ⟨hmL, hmR⟩
    · let gd' : GateDef :=
        ⟨GateFn.andLike a (xor (!a) (xor s b)) cc,
          Wire.inp i, Wire.inp j⟩
      have hlocal : ∀ x : Nat → Bool,
          evalGate gd'.fn (computedWireFrom x [] c gd'.lhs)
              (computedWireFrom x [] c gd'.rhs) =
            evalGate (c.getD m GATE_DEFAULT).fn
              (computedWireFrom x [] c (c.getD m GATE_DEFAULT).lhs)
              (computedWireFrom x [] c (c.getD m GATE_DEFAULT).rhs) := by
        intro x
        dsimp only [gd']
        rw [hmFn, hmL, hmR, hrootSem x]
        simp only [hinp]
        exact (xor_into_and_left (x i) (x j) s a b cc).symm
      exact canonical40_branching_source_fusion_impossible c hcan hpC hm hBX
        hpFn hpDeg gd' hmFn rfl rfl rfl hpRefsAtM hpRefsOnlyAtM hlocal
    · let gd' : GateDef :=
        ⟨GateFn.andLike b (xor (!b) (xor s a)) cc,
          Wire.inp i, Wire.inp j⟩
      have hlocal : ∀ x : Nat → Bool,
          evalGate gd'.fn (computedWireFrom x [] c gd'.lhs)
              (computedWireFrom x [] c gd'.rhs) =
            evalGate (c.getD m GATE_DEFAULT).fn
              (computedWireFrom x [] c (c.getD m GATE_DEFAULT).lhs)
              (computedWireFrom x [] c (c.getD m GATE_DEFAULT).rhs) := by
        intro x
        dsimp only [gd']
        rw [hmFn, hmL, hmR, hrootSem x]
        simp only [hinp]
        exact (xor_into_and_right (x i) (x j) s a b cc).symm
      exact canonical40_branching_source_fusion_impossible c hcan hpC hm hBX
        hpFn hpDeg gd' hmFn rfl rfl rfl hpRefsAtM hpRefsOnlyAtM hlocal
  · subst u
    rcases hshape with ⟨hmL, hmR⟩ | ⟨hmL, hmR⟩
    · let gd' : GateDef :=
        ⟨GateFn.andLike a (xor (!a) (xor s b)) cc,
          Wire.inp j, Wire.inp i⟩
      have hlocal : ∀ x : Nat → Bool,
          evalGate gd'.fn (computedWireFrom x [] c gd'.lhs)
              (computedWireFrom x [] c gd'.rhs) =
            evalGate (c.getD m GATE_DEFAULT).fn
              (computedWireFrom x [] c (c.getD m GATE_DEFAULT).lhs)
              (computedWireFrom x [] c (c.getD m GATE_DEFAULT).rhs) := by
        intro x
        dsimp only [gd']
        rw [hmFn, hmL, hmR, hrootSem x,
          xorGate_comm s (x i) (x j)]
        simp only [hinp]
        exact (xor_into_and_left (x j) (x i) s a b cc).symm
      exact canonical40_branching_source_fusion_impossible c hcan hpC hm hBX
        hpFn hpDeg gd' hmFn rfl rfl rfl hpRefsAtM hpRefsOnlyAtM hlocal
    · let gd' : GateDef :=
        ⟨GateFn.andLike b (xor (!b) (xor s a)) cc,
          Wire.inp j, Wire.inp i⟩
      have hlocal : ∀ x : Nat → Bool,
          evalGate gd'.fn (computedWireFrom x [] c gd'.lhs)
              (computedWireFrom x [] c gd'.rhs) =
            evalGate (c.getD m GATE_DEFAULT).fn
              (computedWireFrom x [] c (c.getD m GATE_DEFAULT).lhs)
              (computedWireFrom x [] c (c.getD m GATE_DEFAULT).rhs) := by
        intro x
        dsimp only [gd']
        rw [hmFn, hmL, hmR, hrootSem x,
          xorGate_comm s (x i) (x j)]
        simp only [hinp]
        exact (xor_into_and_right (x j) (x i) s a b cc).symm
      exact canonical40_branching_source_fusion_impossible c hcan hpC hm hBX
        hpFn hpDeg gd' hmFn rfl rfl rfl hpRefsAtM hpRefsOnlyAtM hlocal

/-- **The branching source of a mixed direct AND is never gate 0.**

    `canonical40_gate0_private_collision_impossible` covers only a PRIVATE
    gate 0 (`gateOutDeg c 0 = 1`). Here gate 0 branches, and the contradiction
    comes from `canonical40_has_branching_xor` applied to the fused circuit
    instead of from liveness. -/
theorem canonical40_gate0_branching_collision_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {i j m : Nat} {s a b cc : Bool}
    (hm : m < c.length)
    (hBX : BX c = 1)
    (h0fn : (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike s)
    (h0deg : gateOutDeg c 0 = 2)
    (h0sem :
      ∀ x : Nat → Bool,
        computedWireFrom x [] c (.gate 0) =
          evalGate (.xorLike s) (x i) (x j))
    (hmFn : (c.getD m GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hshape :
      ((c.getD m GATE_DEFAULT).lhs = Wire.inp i ∧
        (c.getD m GATE_DEFAULT).rhs = Wire.gate 0) ∨
      ((c.getD m GATE_DEFAULT).lhs = Wire.gate 0 ∧
        (c.getD m GATE_DEFAULT).rhs = Wire.inp i)) :
    False := by
  have hinp : ∀ (x : Nat → Bool) (t : Nat),
      computedWireFrom x [] c (Wire.inp t) = x t := by
    intro x t
    rfl
  rcases hshape with ⟨hmL, hmR⟩ | ⟨hmL, hmR⟩
  · refine canonical40_branching_source_fusion_impossible
      c hcan (by omega) hm hBX h0fn h0deg
      ⟨GateFn.andLike a (xor (!a) (xor s b)) cc, Wire.inp i, Wire.inp j⟩
      hmFn rfl rfl rfl
      (by unfold refsGateB; rw [hmL, hmR]; rfl)
      (fun q hq => ?_) (fun x => ?_)
    · unfold refsGateB at hq
      rw [hmL, hmR] at hq
      have h0q : (0 : Nat) = q := by simpa using hq
      exact h0q.symm
    · dsimp only
      rw [hmFn, hmL, hmR, h0sem x]
      simp only [hinp]
      exact (xor_into_and_left (x i) (x j) s a b cc).symm
  · refine canonical40_branching_source_fusion_impossible
      c hcan (by omega) hm hBX h0fn h0deg
      ⟨GateFn.andLike b (xor (!b) (xor s a)) cc, Wire.inp i, Wire.inp j⟩
      hmFn rfl rfl rfl
      (by unfold refsGateB; rw [hmL, hmR]; rfl)
      (fun q hq => ?_) (fun x => ?_)
    · unfold refsGateB at hq
      rw [hmL, hmR] at hq
      have h0q : (0 : Nat) = q := by simpa using hq
      exact h0q.symm
    · dsimp only
      rw [hmFn, hmL, hmR, h0sem x]
      simp only [hinp]
      exact (xor_into_and_right (x i) (x j) s a b cc).symm

end L4Parity
