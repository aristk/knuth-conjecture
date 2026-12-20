import KnuthConjecture.Small.L4InputANDXorConsumerFalseInternalCounts
import KnuthConjecture.Small.L4OutputBypassLong

set_option autoImplicit false
namespace L4InputANDXorConsumerFalseOutputBoundary
open L4Canonical
open L4Structural
open L4ActualGraphCounts
open L4R3CascadeLength
open L4R3RestrictionBridge
open L4R3RestrictionCounts
open L4R3RestrictionFullCounts
open L4R3OutputBypass
open L4R3ReplaceGateAt
open L4R3Antichain
open L4OutputBypassCounts
open L4OutputBypassLong
open L4R3Eliminate2Counts
open L4InputANDXorConsumerFalseInternalCounts

/-- `dropCircuit4` relabels only primary-input wires and preserves gate
functions at every position. -/
theorem dropCircuit4_gateFn_preserved
    (i : Nat) (c : Circuit)
    {p : Nat} (hp : p < c.length) :
    let hp' : p < (dropCircuit4 i c).length := by
      simpa [dropCircuit4_length] using hp
    ((dropCircuit4 i c).get ⟨p, hp'⟩).fn =
      (c.get ⟨p, hp⟩).fn := by
  simp [dropCircuit4, dropGate4]

/-- Gate weight is preserved at every position strictly below the surviving
gate of `truncBiasGate`. -/
theorem weight_truncBiasGate_of_lt
    (c : Circuit) (k : Nat) (bias : Bool)
    (p : Nat)
    (hp : p < k)
    (hk : k < c.length) :
    let d := truncBiasGate c k bias
    let hpC : p < c.length := by omega
    let hpD : p < d.length := by
      dsimp [d]
      rw [truncBiasGate_length c hk bias]
      omega
    weight (d.get ⟨p, hpD⟩).fn =
      weight (c.get ⟨p, hpC⟩).fn := by
  let d := truncBiasGate c k bias
  have hpC : p < c.length := by omega
  have hpD : p < d.length := by
    dsimp [d]
    rw [truncBiasGate_length c hk bias]
    omega
  have htake :
      d.take (p + 1) =
        c.take (p + 1) := by
    dsimp [d]
    exact
      take_truncBiasGate_of_lt
        c k bias p hp hk
  have hgetD :
      d.getD p GATE_DEFAULT =
        c.getD p GATE_DEFAULT :=
    getD_eq_of_take_succ_eq
      d c GATE_DEFAULT p htake
  rw [
    L4ActualGraphCounts.getD_eq_get_of_lt
      d p hpD GATE_DEFAULT,
    L4ActualGraphCounts.getD_eq_get_of_lt
      c p hpC GATE_DEFAULT]
    at hgetD
  exact congrArg (fun gd => weight gd.fn) hgetD

/-- Flipping the last gate changes only its polarity, hence the weight of
the final gate itself is unchanged. -/
theorem weight_getLastD_flipLastGate
    (c : Circuit) :
    weight ((flipLastGate c).getLastD GATE_DEFAULT).fn =
      weight (c.getLastD GATE_DEFAULT).fn := by
  induction c with
  | nil =>
      rfl
  | cons gd rest ih =>
      cases rest with
      | nil =>
          simp [flipLastGate, flipGateDef, weight_flipGateFn]
      | cons gd2 rest2 =>
          have htail :
              (gd2 :: rest2) ≠ ([] : Circuit) := by simp
          have hflipTail :
              flipLastGate (gd2 :: rest2) ≠ ([] : Circuit) := by
            intro h
            have hlen :=
              flipLastGate_length (gd2 :: rest2)
            rw [h] at hlen
            simp at hlen
          rw [
            show
              flipLastGate (gd :: gd2 :: rest2) =
                gd :: flipLastGate (gd2 :: rest2) by
              rfl]
          rw [
            getLastD_cons_ne_nil
              gd
              (flipLastGate (gd2 :: rest2))
              GATE_DEFAULT hflipTail,
            getLastD_cons_ne_nil
              gd (gd2 :: rest2)
              GATE_DEFAULT htail]
          exact ih

/-- The surviving source gate of `truncBiasGate` keeps its constructor
weight even when its output polarity is flipped. -/
theorem weight_truncBiasGate_at
    (c : Circuit) (k : Nat) (bias : Bool)
    (hk : k < c.length) :
    let d := truncBiasGate c k bias
    let hkD : k < d.length := by
      dsimp [d]
      rw [truncBiasGate_length c hk bias]
      omega
    weight (d.get ⟨k, hkD⟩).fn =
      weight (c.get ⟨k, hk⟩).fn := by
  dsimp
  let pref := prefixThrough c k
  let d := truncBiasGate c k bias
  have hprefLen : pref.length = k + 1 := by
    dsimp [pref]
    exact prefixThrough_length c hk
  have hprefPos : 0 < pref.length := by
    rw [hprefLen]
    omega
  have hdLen : d.length = k + 1 := by
    dsimp [d]
    exact truncBiasGate_length c hk bias
  have hkD : k < d.length := by
    rw [hdLen]
    omega
  have hkPref : k < pref.length := by
    rw [hprefLen]
    omega
  have hkLastD : d.length - 1 = k := by
    rw [hdLen]
    omega
  have hkLastPref : pref.length - 1 = k := by
    rw [hprefLen]
    omega
  have hlastPref :
      pref.getLastD GATE_DEFAULT =
        c.getD k GATE_DEFAULT := by
    dsimp [pref, prefixThrough]
    exact
      getLastD_take_succ_eq_getD
        c GATE_DEFAULT k hk
  cases bias with
  | false =>
      have hdEq : d = pref := by rfl
      change weight (d.get ⟨k, hkD⟩).fn = weight (c.get ⟨k, hk⟩).fn
      have hget :
          d.get ⟨k, hkD⟩ = pref.get ⟨k, hkPref⟩ := by
        rw [
          ← L4ActualGraphCounts.getD_eq_get_of_lt
            d k hkD GATE_DEFAULT,
          hdEq,
          L4ActualGraphCounts.getD_eq_get_of_lt
            pref k hkPref GATE_DEFAULT]
      rw [hget]
      have hlast :
          pref.getLastD GATE_DEFAULT =
            pref.getD k GATE_DEFAULT := by
        have hne : pref ≠ [] := by
          intro h
          rw [h] at hprefPos
          simp at hprefPos
        rw [getLastD_eq_getD_last pref GATE_DEFAULT hne]
        rw [hkLastPref]
      rw [
        ← L4ActualGraphCounts.getD_eq_get_of_lt
          pref k hkPref GATE_DEFAULT,
        ← L4ActualGraphCounts.getD_eq_get_of_lt
          c k hk GATE_DEFAULT,
        ← hlast,
        hlastPref]
  | true =>
      have hdEq : d = flipLastGate pref := by rfl
      change weight (d.get ⟨k, hkD⟩).fn = weight (c.get ⟨k, hk⟩).fn
      have hdPos : 0 < d.length := by
        rw [hdLen]
        omega
      have hdNe : d ≠ [] := by
        intro h
        rw [h] at hdPos
        simp at hdPos
      have hprefNe : pref ≠ [] := by
        intro h
        rw [h] at hprefPos
        simp at hprefPos
      have hlastD :
          d.getLastD GATE_DEFAULT =
            d.getD k GATE_DEFAULT := by
        rw [getLastD_eq_getD_last d GATE_DEFAULT hdNe]
        rw [hkLastD]
      have hlastPrefD :
          pref.getLastD GATE_DEFAULT =
            pref.getD k GATE_DEFAULT := by
        rw [getLastD_eq_getD_last pref GATE_DEFAULT hprefNe]
        rw [hkLastPref]
      rw [
        ← L4ActualGraphCounts.getD_eq_get_of_lt
          d k hkD GATE_DEFAULT,
        ← L4ActualGraphCounts.getD_eq_get_of_lt
          c k hk GATE_DEFAULT,
        ← hlastD]
      calc
        weight (d.getLastD GATE_DEFAULT).fn =
            weight
              ((flipLastGate pref).getLastD
                GATE_DEFAULT).fn := by
          rw [hdEq]
        _ =
            weight
              (pref.getLastD GATE_DEFAULT).fn :=
          weight_getLastD_flipLastGate pref
        _ =
            weight
              (c.getD k GATE_DEFAULT).fn := by
          rw [hlastPref]

/-- Exact weighted effect of an immediate output bypass. -/
theorem mu_truncBiasGate_immediate
    (c : Circuit) (k : Nat) (bias : Bool)
    (_hk : k < c.length)
    (hnext : k + 2 = c.length) :
    mu (truncBiasGate c k bias) +
        weight
          (c.get
            ⟨k + 1, by omega⟩).fn =
      mu c := by
  have hprefix :
      prefixThrough c k =
        removeAt (k + 1) c :=
    prefixThrough_eq_removeAt_next
      c k hnext
  have hmu :=
    mu_removeAt c (k + 1) (by omega)
  rw [mu_truncBiasGate_eq_prefix, hprefix]
  exact hmu

/-- Exact weighted effect when `truncBiasGate` discards the final two gates. -/
theorem mu_truncBiasGate_last_two
    (c : Circuit) (k : Nat) (bias : Bool)
    (_hk : k < c.length)
    (hlen : k + 3 = c.length) :
    mu (truncBiasGate c k bias) +
        weight
          (c.get
            ⟨k + 1, by omega⟩).fn +
        weight
          (c.get
            ⟨k + 2, by omega⟩).fn =
      mu c := by
  let c1 := removeAt (k + 2) c
  have hk2 : k + 2 < c.length := by omega
  have hc1Len :
      c1.length = k + 2 := by
    dsimp [c1]
    rw [removeAt_length (k + 2) c hk2]
    omega
  have hk1c1 : k + 1 < c1.length := by
    rw [hc1Len]
    omega
  have hmu1 :=
    mu_removeAt c (k + 2) hk2
  have hmu2 :=
    mu_removeAt c1 (k + 1) hk1c1
  have hget :
      c1.get ⟨k + 1, hk1c1⟩ =
        c.get ⟨k + 1, by omega⟩ := by
    dsimp [c1]
    exact
      removeAt_get_lt
        c (k + 1) (k + 2)
        (by omega) (by omega) hk1c1
  have hc1Take :
      c1 = c.take (k + 2) := by
    dsimp [c1]
    exact
      removeAt_last_eq_take
        c (k + 2) (by omega)
  have hfinal :
      removeAt (k + 1) c1 =
        prefixThrough c k := by
    have hlast1 :
        removeAt (k + 1) c1 =
          c1.take (k + 1) :=
      removeAt_last_eq_take
        c1 (k + 1) (by
          rw [hc1Len])
    rw [hlast1, hc1Take]
    unfold prefixThrough
    rw [List.take_take]
    have hmin :
        min (k + 1) (k + 2) =
          k + 1 :=
      Nat.min_eq_left (by omega)
    rw [hmin]
  rw [mu_truncBiasGate_eq_prefix, ← hfinal]
  rw [hget] at hmu2
  have hmu1' :
      mu c1 +
          weight (c.get ⟨k + 2, by omega⟩).fn =
        mu c := by
    simpa [c1] using hmu1
  have hmu2' :
      mu (removeAt (k + 1) c1) +
          weight (c.get ⟨k + 1, by omega⟩).fn =
        mu c1 := by
    simpa using hmu2
  omega

/-- Exact weighted effect when `truncBiasGate` discards the final three gates. -/
theorem mu_truncBiasGate_last_three
    (c : Circuit) (k : Nat) (bias : Bool)
    (_hk : k < c.length)
    (hlen : k + 4 = c.length) :
    mu (truncBiasGate c k bias) +
        weight
          (c.get
            ⟨k + 1, by omega⟩).fn +
        weight
          (c.get
            ⟨k + 2, by omega⟩).fn +
        weight
          (c.get
            ⟨k + 3, by omega⟩).fn =
      mu c := by
  let c1 := removeAt (k + 3) c
  have hk3 : k + 3 < c.length := by omega
  have hc1Len :
      c1.length = k + 3 := by
    dsimp [c1]
    rw [removeAt_length (k + 3) c hk3]
    omega
  have hk2c1 : k + 2 < c1.length := by
    rw [hc1Len]
    omega
  have hmuTop :=
    mu_removeAt c (k + 3) hk3
  have htwo :=
    mu_truncBiasGate_last_two
      c1 k bias
      (by rw [hc1Len]; omega)
      (by rw [hc1Len])
  have hget1 :
      c1.get ⟨k + 1, by omega⟩ =
        c.get ⟨k + 1, by omega⟩ := by
    dsimp [c1]
    exact
      removeAt_get_lt
        c (k + 1) (k + 3)
        (by omega) (by omega) (by
          rw [hc1Len]
          omega)
  have hget2 :
      c1.get ⟨k + 2, hk2c1⟩ =
        c.get ⟨k + 2, by omega⟩ := by
    dsimp [c1]
    exact
      removeAt_get_lt
        c (k + 2) (k + 3)
        (by omega) (by omega) hk2c1
  have hc1Take :
      c1 = c.take (k + 3) := by
    dsimp [c1]
    exact
      removeAt_last_eq_take
        c (k + 3) (by omega)
  have htrunc :
      truncBiasGate c1 k bias =
        truncBiasGate c k bias := by
    unfold truncBiasGate prefixThrough
    rw [hc1Take]
    rw [List.take_take]
    have hmin :
        min (k + 1) (k + 3) =
          k + 1 :=
      Nat.min_eq_left (by omega)
    rw [hmin]
  rw [htrunc, hget1, hget2] at htwo
  have hmuTop' :
      mu c1 +
          weight (c.get ⟨k + 3, by omega⟩).fn =
        mu c := by
    simpa [c1] using hmuTop
  omega

/-- A degenerate output of a circuit computing `MOD(3,0,3)` cannot be
constant or a primary-input projection.  Its surviving source is therefore
a strictly earlier gate. -/
theorem output_degen_r0_has_gate_source
    (c : Circuit)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x = MOD 3 0 3 x)
    {q : Nat}
    (_hq : q < c.length)
    (hqOut : q + 1 = c.length)
    (hdeg : DegenAllX c q) :
    ∃ k : Nat, ∃ bias : Bool,
      k < q ∧
      ∀ x : Nat → Bool,
        circuitOutput c x =
          xor
            (computedWireFrom x [] c
              (.gate k)) bias := by
  have hcpos : 0 < c.length := by omega
  have hqLast :
      c.length - 1 = q := by omega
  have houtQ :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          (runCircuitAux x [] c).getD q false := by
    intro x
    have h :=
      L4GraphReducedMinimal.output_eq_getD_last
        c x hcpos
    rw [hqLast] at h
    exact h

  rcases hdeg with hconst | haff
  · rcases hconst with ⟨b, hb⟩
    obtain ⟨x, hx⟩ :=
      (mod3_3_not_const_nor_proj
        0 (by omega)).1 b
    apply False.elim
    apply hx
    calc
      MOD 3 0 3 x =
          circuitOutput c x :=
        (hcomp x).symm
      _ =
          (runCircuitAux x [] c).getD q false :=
        houtQ x
      _ = b :=
        hb x

  · rcases haff with
      ⟨z, s, hz, hzne, hval⟩
    cases hzw : z with
    | const b =>
        obtain ⟨x, hx⟩ :=
          (mod3_3_not_const_nor_proj
            0 (by omega)).1 (xor b s)
        apply False.elim
        apply hx
        calc
          MOD 3 0 3 x =
              circuitOutput c x :=
            (hcomp x).symm
          _ =
              (runCircuitAux x [] c).getD q false :=
            houtQ x
          _ =
              xor
                (getWire x
                  (runCircuitAux x [] c) z) s :=
            hval x
          _ = xor b s := by
            simp [hzw, getWire]

    | inp j =>
        obtain ⟨x, hx⟩ :=
          mod3_3_not_proj_any
            0 (by omega) j s
        apply False.elim
        apply hx
        calc
          MOD 3 0 3 x =
              circuitOutput c x :=
            (hcomp x).symm
          _ =
              (runCircuitAux x [] c).getD q false :=
            houtQ x
          _ =
              xor
                (getWire x
                  (runCircuitAux x [] c) z) s :=
            hval x
          _ =
              xor (x j) s := by
            simp [hzw, getWire]

    | gate k =>
        have hkLe : k ≤ q :=
          hz k hzw
        have hkNe : k ≠ q := by
          intro hkq
          apply hzne
          rw [hzw, hkq]
        have hkq : k < q := by omega
        refine ⟨k, s, hkq, ?_⟩
        intro x
        calc
          circuitOutput c x =
              (runCircuitAux x [] c).getD q false :=
            houtQ x
          _ =
              xor
                (getWire x
                  (runCircuitAux x [] c) z) s :=
            hval x
          _ =
              xor
                (computedWireFrom x [] c
                  (.gate k)) s := by
            simp [computedWireFrom, hzw]

/-- No gate of a length-three circuit computing `MOD(3,0,3)` can be
`DegenAllX`.  An internal one can be deleted, while a degenerate output can
be bypassed; either operation would produce a circuit of length at most two,
contradicting `L(3,0) ≥ 3`. -/
theorem length3_r0_no_degen
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x = MOD 3 0 3 x)
    (hlen : c.length = 3)
    {p : Nat}
    (hp : p < c.length)
    (hdeg : DegenAllX c p) :
    False := by
  by_cases hpInternal :
      p + 1 < c.length
  · obtain
      ⟨d, hdWF, _hdMu, hrun, hdLen, _⟩ :=
      eliminate_step_allX
        c hwf p hp hdeg
    have hdOut :
        ∀ x : Nat → Bool,
          circuitOutput d x =
            circuitOutput c x := by
      intro x
      unfold circuitOutput
      rw [hrun x]
      exact
        removeAt_getLastD_eq_of_ne_last
          (runCircuitAux x [] c)
          false p
          (by
            rw [runCircuitAux_length]
            exact hpInternal)
    have hdComp :
        ∀ x : Nat → Bool,
          circuitOutput d x =
            MOD 3 0 3 x := by
      intro x
      rw [hdOut x]
      exact hcomp x
    have hlow :=
      L3StructuralLower.lower_r0_wf hdWF hdComp
    rw [hlen] at hdLen
    omega

  · have hpOut :
        p + 1 = c.length := by omega
    obtain ⟨k, bias, hkp, hout⟩ :=
      output_degen_r0_has_gate_source
        c hcomp hp hpOut hdeg
    have hk : k < c.length := by omega
    let d := truncBiasGate c k bias
    have hdWF :
        WFFrom 0 d :=
      WFFrom_truncBiasGate c hwf k bias
    have hdOut :
        ∀ x : Nat → Bool,
          circuitOutput d x =
            circuitOutput c x := by
      intro x
      dsimp [d]
      rw [
        circuitOutput_truncBiasGate
          c x hk bias]
      exact (hout x).symm
    have hdComp :
        ∀ x : Nat → Bool,
          circuitOutput d x =
            MOD 3 0 3 x := by
      intro x
      rw [hdOut x]
      exact hcomp x
    have hdLen :
        d.length = k + 1 := by
      dsimp [d]
      exact
        truncBiasGate_length
          c hk bias
    have hlow :=
      L3StructuralLower.lower_r0_wf hdWF hdComp
    rw [hlen] at hpOut
    omega

/-- In a four-gate `MOD(3,0,3)` circuit, a degenerate output and a distinct
internal degenerate gate cannot coexist. -/
theorem length4_r0_output_with_internal_impossible
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x = MOD 3 0 3 x)
    (hlen : c.length = 4)
    {q s : Nat}
    (hq : q < c.length)
    (hqOut : q + 1 = c.length)
    (hsInternal : s + 1 < c.length)
    (hsq : s ≠ q)
    (hdegQ : DegenAllX c q)
    (hdegS : DegenAllX c s) :
    False := by
  obtain ⟨k, bias, hkq, hout⟩ :=
    output_degen_r0_has_gate_source
      c hcomp hq hqOut hdegQ
  have hk : k < c.length := by omega
  let d := truncBiasGate c k bias
  have hdWF :
      WFFrom 0 d :=
    WFFrom_truncBiasGate c hwf k bias
  have hdOut :
      ∀ x : Nat → Bool,
        circuitOutput d x =
          circuitOutput c x := by
    intro x
    dsimp [d]
    rw [
      circuitOutput_truncBiasGate
        c x hk bias]
    exact (hout x).symm
  have hdComp :
      ∀ x : Nat → Bool,
        circuitOutput d x =
          MOD 3 0 3 x := by
    intro x
    rw [hdOut x]
    exact hcomp x
  have hdLen :
      d.length = k + 1 := by
    dsimp [d]
    exact
      truncBiasGate_length
        c hk bias
  have hlow :=
    L3StructuralLower.lower_r0_wf hdWF hdComp
  have hk2 : k = 2 := by
    rw [hlen] at hqOut
    omega
  have hdLen3 : d.length = 3 := by
    rw [hdLen, hk2]
  have hsLe : s ≤ k := by
    rw [hlen] at hsInternal
    rw [hk2]
    omega
  have hdegD :
      DegenAllX d s := by
    by_cases hsk : s = k
    · subst s
      dsimp [d]
      exact
        DegenAllX_truncBiasGate_at
          c k bias hk hdegS
    · have hsklt : s < k := by omega
      dsimp [d]
      exact
        DegenAllX_truncBiasGate_of_lt
          c k bias s hsklt hk hdegS
  have hsD : s < d.length := by
    rw [hdLen3]
    omega
  exact
    length3_r0_no_degen
      d hdWF hdComp hdLen3
      hsD hdegD

/-- A degenerate output of a four-gate `MOD(3,0,3)` circuit can be bypassed
to a three-gate circuit, and the weighted drop is exactly the weight of that
output gate. -/
theorem length4_r0_output_reduce_mu
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x = MOD 3 0 3 x)
    (hlen : c.length = 4)
    {q : Nat}
    (hq : q < c.length)
    (hqOut : q + 1 = c.length)
    (hdegQ : DegenAllX c q) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x =
          circuitOutput c x) ∧
      d.length = 3 ∧
      mu d +
          weight (c.get ⟨q, hq⟩).fn =
        mu c := by
  obtain ⟨k, bias, hkq, hout⟩ :=
    output_degen_r0_has_gate_source
      c hcomp hq hqOut hdegQ
  have hk : k < c.length := by omega
  let d := truncBiasGate c k bias
  have hdWF :
      WFFrom 0 d :=
    WFFrom_truncBiasGate c hwf k bias
  have hdOut :
      ∀ x : Nat → Bool,
        circuitOutput d x =
          circuitOutput c x := by
    intro x
    dsimp [d]
    rw [
      circuitOutput_truncBiasGate
        c x hk bias]
    exact (hout x).symm
  have hdComp :
      ∀ x : Nat → Bool,
        circuitOutput d x =
          MOD 3 0 3 x := by
    intro x
    rw [hdOut x]
    exact hcomp x
  have hdLenK :
      d.length = k + 1 := by
    dsimp [d]
    exact
      truncBiasGate_length
        c hk bias
  have hlow :=
    L3StructuralLower.lower_r0_wf hdWF hdComp
  have hk2 : k = 2 := by
    rw [hlen] at hqOut
    omega
  have hq3 : q = 3 := by
    rw [hlen] at hqOut
    omega
  have hdLen : d.length = 3 := by
    rw [hdLenK, hk2]
  have hmu :
      mu d +
          weight
            (c.get
              ⟨k + 1, by omega⟩).fn =
        mu c := by
    dsimp [d]
    exact
      mu_truncBiasGate_immediate
        c k bias hk (by
          rw [hlen, hk2])
  subst q
  have hmu' :
      mu d + weight (c.get ⟨3, by omega⟩).fn = mu c := by
    simpa [hk2] using hmu
  exact
    ⟨d, hdWF, hdOut, hdLen, hmu'⟩

/-- Five-gate closure: a degenerate output plus one distinct internal
degenerate gate can be reduced to three gates, with weighted drop exactly
the sum of the two removed gate weights. -/
theorem length5_r0_output_internal_reduce_mu
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x = MOD 3 0 3 x)
    (hlen : c.length = 5)
    {q s : Nat}
    (hq : q < c.length)
    (hqOut : q + 1 = c.length)
    (hsInternal : s + 1 < c.length)
    (hsq : s ≠ q)
    (hdegQ : DegenAllX c q)
    (hdegS : DegenAllX c s) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x =
          circuitOutput c x) ∧
      d.length = 3 ∧
      mu d +
          weight (c.get ⟨q, hq⟩).fn +
          weight (c.get ⟨s, by omega⟩).fn =
        mu c := by
  obtain ⟨k, bias, hkq, hout⟩ :=
    output_degen_r0_has_gate_source
      c hcomp hq hqOut hdegQ
  have hk : k < c.length := by omega
  let e := truncBiasGate c k bias
  have heWF :
      WFFrom 0 e :=
    WFFrom_truncBiasGate c hwf k bias
  have heOut :
      ∀ x : Nat → Bool,
        circuitOutput e x =
          circuitOutput c x := by
    intro x
    dsimp [e]
    rw [
      circuitOutput_truncBiasGate
        c x hk bias]
    exact (hout x).symm
  have heComp :
      ∀ x : Nat → Bool,
        circuitOutput e x =
          MOD 3 0 3 x := by
    intro x
    rw [heOut x]
    exact hcomp x
  have heLenK :
      e.length = k + 1 := by
    dsimp [e]
    exact
      truncBiasGate_length
        c hk bias
  have hlow :=
    L3StructuralLower.lower_r0_wf heWF heComp
  have hkCases :
      k = 2 ∨ k = 3 := by
    rw [hlen] at hqOut
    omega
  rcases hkCases with hk2 | hk3

  · have heLen3 : e.length = 3 := by
      rw [heLenK, hk2]
    have hsLe : s ≤ 3 := by
      rw [hlen] at hsInternal
      omega
    have hs3 : s = 3 := by
      apply Classical.byContradiction
      intro hne
      have hsLe2 : s ≤ 2 := by omega
      have hdegE :
          DegenAllX e s := by
        have hsk : s ≤ k := by
          rw [hk2]
          exact hsLe2
        by_cases hEq : s = k
        · subst s
          dsimp [e]
          exact
            DegenAllX_truncBiasGate_at
              c k bias hk hdegS
        · have hlt : s < k := by omega
          dsimp [e]
          exact
            DegenAllX_truncBiasGate_of_lt
              c k bias s hlt hk hdegS
      have hsE : s < e.length := by
        rw [heLen3]
        omega
      exact
        length3_r0_no_degen
          e heWF heComp heLen3
          hsE hdegE
    have hq4 : q = 4 := by
      rw [hlen] at hqOut
      omega
    have hmu :
        mu e +
            weight
              (c.get
                ⟨3, by omega⟩).fn +
            weight
              (c.get
                ⟨4, by omega⟩).fn =
          mu c := by
      dsimp [e]
      have hmu0 :=
        mu_truncBiasGate_last_two
          c 2 bias
          (by omega)
          (by rw [hlen])
      have heq : truncBiasGate c k bias = truncBiasGate c 2 bias := by
        simp [hk2]
      rw [heq]
      omega
    subst s
    subst q
    exact
      ⟨e, heWF, heOut, heLen3,
        by omega⟩

  · have heLen4 : e.length = 4 := by
      rw [heLenK, hk3]
    have hq4 : q = 4 := by
      rw [hlen] at hqOut
      omega
    have hsLe3 : s ≤ 3 := by
      rw [hlen] at hsInternal
      omega

    by_cases hs3 : s = 3
    · subst s
      have hdegE :
          DegenAllX e 3 := by
        have h :=
          DegenAllX_truncBiasGate_at
            c 3 bias (by omega) hdegS
        simpa [e, hk3] using h
      have hsE : 3 < e.length := by
        rw [heLen4]
        omega
      have hweightE :
          weight
              (e.get ⟨3, hsE⟩).fn =
            weight
              (c.get ⟨3, by omega⟩).fn := by
        have h := weight_truncBiasGate_at c 3 bias (by omega)
        simpa [e, hk3] using h
      obtain
        ⟨d, hdWF, hdOutE, hdLen, hdMuE⟩ :=
        length4_r0_output_reduce_mu
          e heWF heComp heLen4
          hsE (by rw [heLen4])
          hdegE
      have hmuTop :
          mu e +
              weight
                (c.get
                  ⟨4, by omega⟩).fn =
            mu c := by
        have h :=
          mu_truncBiasGate_immediate
            c 3 bias
            (by omega)
            (by rw [hlen])
        simpa [e, hk3] using h
      rw [hweightE] at hdMuE
      refine
        ⟨d, hdWF, ?_, hdLen, ?_⟩
      · intro x
        rw [hdOutE x, heOut x]
      · subst q
        omega

    · have hsLt3 : s < 3 := by omega
      have hdegE :
          DegenAllX e s := by
        have h :=
          DegenAllX_truncBiasGate_of_lt
            c 3 bias s hsLt3
            (by omega) hdegS
        simpa [e, hk3] using h
      have hsE : s < e.length := by
        rw [heLen4]
        omega
      have hsEInternal :
          s + 1 < e.length := by
        rw [heLen4]
        omega
      have hweightE :
          weight
              (e.get ⟨s, hsE⟩).fn =
            weight
                (c.get ⟨s, by omega⟩).fn := by
        have h :=
          weight_truncBiasGate_of_lt
            c 3 bias s hsLt3
            (by omega)
        simpa [e, hk3] using h
      obtain
        ⟨d, hdWF, hdMuStep, hrun,
          hdLenStep, _⟩ :=
        eliminate_step_allX
          e heWF s hsE hdegE
      have hdOutE :
          ∀ x : Nat → Bool,
            circuitOutput d x =
              circuitOutput e x := by
        intro x
        unfold circuitOutput
        rw [hrun x]
        exact
          removeAt_getLastD_eq_of_ne_last
            (runCircuitAux x [] e)
            false s
            (by
              rw [runCircuitAux_length]
              exact hsEInternal)
      have hdLen : d.length = 3 := by
        rw [heLen4] at hdLenStep
        omega
      have hmuTop :
          mu e +
              weight
                (c.get
                  ⟨4, by omega⟩).fn =
            mu c := by
        have h :=
          mu_truncBiasGate_immediate
            c 3 bias
            (by omega)
            (by rw [hlen])
        simpa [e, hk3] using h
      rw [hweightE] at hdMuStep
      refine
        ⟨d, hdWF, ?_, hdLen, ?_⟩
      · intro x
        rw [hdOutE x, heOut x]
      · subst q
        omega

/-- Six-gate generic output closure.

A six-gate circuit computing `MOD(3,0,3)` has three pairwise-distinct
degenerate gates.  One is the output, the other two are internal.  If the
output gate has weight 3 and the two internal gate weights sum to 5, then
exactly total weight 8 can be removed while preserving semantics, yielding
a three-gate circuit.

This is the abstract form needed by the false-polarity input-AND branch:
the three weights are exactly `XOR + AND + XOR = 3 + 2 + 3`.
-/
theorem length6_r0_output_two_internal_reduce_mu
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x = MOD 3 0 3 x)
    (hlen : c.length = 6)
    {q u v : Nat}
    (hq : q < c.length)
    (hqOut : q + 1 = c.length)
    (huInternal : u + 1 < c.length)
    (hvInternal : v + 1 < c.length)
    (huv : u ≠ v)
    (huq : u ≠ q)
    (hvq : v ≠ q)
    (hdegQ : DegenAllX c q)
    (hdegU : DegenAllX c u)
    (hdegV : DegenAllX c v)
    (hweightQ :
      weight (c.get ⟨q, hq⟩).fn = 3)
    (hweightUV :
      weight (c.get ⟨u, by omega⟩).fn +
        weight (c.get ⟨v, by omega⟩).fn = 5) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x =
          circuitOutput c x) ∧
      d.length = 3 ∧
      mu d + 8 = mu c := by
  obtain ⟨k, bias, hkq, hout⟩ :=
    output_degen_r0_has_gate_source
      c hcomp hq hqOut hdegQ
  have hk : k < c.length := by omega
  let e := truncBiasGate c k bias
  have heWF :
      WFFrom 0 e :=
    WFFrom_truncBiasGate c hwf k bias
  have heOut :
      ∀ x : Nat → Bool,
        circuitOutput e x =
          circuitOutput c x := by
    intro x
    dsimp [e]
    rw [
      circuitOutput_truncBiasGate
        c x hk bias]
    exact (hout x).symm
  have heComp :
      ∀ x : Nat → Bool,
        circuitOutput e x =
          MOD 3 0 3 x := by
    intro x
    rw [heOut x]
    exact hcomp x
  have heLenK :
      e.length = k + 1 := by
    dsimp [e]
    exact
      truncBiasGate_length
        c hk bias
  have hlow :=
    L3StructuralLower.lower_r0_wf heWF heComp
  have hkCases :
      k = 2 ∨ k = 3 ∨ k = 4 := by
    rw [hlen] at hqOut
    omega
  rcases hkCases with hk2 | hk3 | hk4

  · have heLen3 : e.length = 3 := by
      rw [heLenK, hk2]
    have huGt2 : 2 < u := by
      apply Classical.byContradiction
      intro hnot
      have huLe : u ≤ 2 := by omega
      have hdegE :
          DegenAllX e u := by
        by_cases huk : u = k
        · subst u
          dsimp [e]
          exact
            DegenAllX_truncBiasGate_at
              c k bias hk hdegU
        · have hult : u < k := by
            rw [hk2]
            omega
          dsimp [e]
          exact
            DegenAllX_truncBiasGate_of_lt
              c k bias u hult hk hdegU
      have huE : u < e.length := by
        rw [heLen3]
        omega
      exact
        length3_r0_no_degen
          e heWF heComp heLen3
          huE hdegE
    have hvGt2 : 2 < v := by
      apply Classical.byContradiction
      intro hnot
      have hvLe : v ≤ 2 := by omega
      have hdegE :
          DegenAllX e v := by
        by_cases hvk : v = k
        · subst v
          dsimp [e]
          exact
            DegenAllX_truncBiasGate_at
              c k bias hk hdegV
        · have hvlt : v < k := by
            rw [hk2]
            omega
          dsimp [e]
          exact
            DegenAllX_truncBiasGate_of_lt
              c k bias v hvlt hk hdegV
      have hvE : v < e.length := by
        rw [heLen3]
        omega
      exact
        length3_r0_no_degen
          e heWF heComp heLen3
          hvE hdegE
    have huv34 :
        (u = 3 ∧ v = 4) ∨
        (u = 4 ∧ v = 3) := by
      rw [hlen] at huInternal hvInternal
      omega
    have hmu :
        mu e +
            weight
              (c.get
                ⟨3, by omega⟩).fn +
            weight
              (c.get
                ⟨4, by omega⟩).fn +
            weight
              (c.get
                ⟨5, by omega⟩).fn =
          mu c := by
      dsimp [e]
      have hmu0 :=
        mu_truncBiasGate_last_three
          c 2 bias
          (by omega)
          (by rw [hlen])
      have heq : truncBiasGate c k bias = truncBiasGate c 2 bias := by
        simp [hk2]
      rw [heq]
      omega
    have hq5 : q = 5 := by
      rw [hlen] at hqOut
      omega
    have hweightQ5 :
        weight (c.get ⟨5, by omega⟩).fn = 3 := by
      simpa [hq5] using hweightQ
    rcases huv34 with huv34 | huv43
    · rcases huv34 with ⟨rfl, rfl⟩
      have hweights :
          weight (c.get ⟨3, by omega⟩).fn +
              weight (c.get ⟨4, by omega⟩).fn +
              weight (c.get ⟨5, by omega⟩).fn = 8 := by omega
      exact
        ⟨e, heWF, heOut, heLen3, by
          calc
            mu e + 8 =
                mu e +
                    weight (c.get ⟨3, by omega⟩).fn +
                    weight (c.get ⟨4, by omega⟩).fn +
                    weight (c.get ⟨5, by omega⟩).fn := by omega
            _ = mu c := hmu⟩
    · rcases huv43 with ⟨rfl, rfl⟩
      have hweights :
          weight (c.get ⟨3, by omega⟩).fn +
              weight (c.get ⟨4, by omega⟩).fn +
              weight (c.get ⟨5, by omega⟩).fn = 8 := by omega
      exact
        ⟨e, heWF, heOut, heLen3, by
          calc
            mu e + 8 =
                mu e +
                    weight (c.get ⟨3, by omega⟩).fn +
                    weight (c.get ⟨4, by omega⟩).fn +
                    weight (c.get ⟨5, by omega⟩).fn := by omega
            _ = mu c := hmu⟩

  · have heLen4 : e.length = 4 := by
      rw [heLenK, hk3]
    have hq5 : q = 5 := by
      rw [hlen] at hqOut
      omega
    have hweightQ5 :
        weight (c.get ⟨5, by omega⟩).fn = 3 := by
      simpa [hq5] using hweightQ
    have huLe4 : u ≤ 4 := by
      rw [hlen] at huInternal
      omega
    have hvLe4 : v ≤ 4 := by
      rw [hlen] at hvInternal
      omega
    have hsome4 : u = 4 ∨ v = 4 := by
      apply Classical.byContradiction
      intro hnone
      have huLe3 : u ≤ 3 := by omega
      have hvLe3 : v ≤ 3 := by omega
      by_cases hu3 : u = 3
      · have hvLt3 : v < 3 := by omega
        have hdegEU :
            DegenAllX e 3 := by
          subst u
          have h :=
            DegenAllX_truncBiasGate_at
              c 3 bias (by omega) hdegU
          simpa [e, hk3] using h
        have hdegEV :
            DegenAllX e v := by
          have h :=
            DegenAllX_truncBiasGate_of_lt
              c 3 bias v hvLt3
              (by omega) hdegV
          simpa [e, hk3] using h
        exact
          length4_r0_output_with_internal_impossible
            e heWF heComp heLen4
            (by omega)
            (by omega)
            (by rw [heLen4]; omega)
            (by omega)
            hdegEU hdegEV
      · by_cases hv3 : v = 3
        · have huLt3 : u < 3 := by omega
          have hdegEV :
              DegenAllX e 3 := by
            subst v
            have h :=
              DegenAllX_truncBiasGate_at
                c 3 bias (by omega) hdegV
            simpa [e, hk3] using h
          have hdegEU :
              DegenAllX e u := by
            have h :=
              DegenAllX_truncBiasGate_of_lt
                c 3 bias u huLt3
                (by omega) hdegU
            simpa [e, hk3] using h
          exact
            length4_r0_output_with_internal_impossible
              e heWF heComp heLen4
              (by omega)
              (by omega)
              (by rw [heLen4]; omega)
              (by omega)
              hdegEV hdegEU
        · have huLt3 : u < 3 := by omega
          have hvLt3 : v < 3 := by omega
          have hdegEU :
              DegenAllX e u := by
            have h :=
              DegenAllX_truncBiasGate_of_lt
                c 3 bias u huLt3
                (by omega) hdegU
            simpa [e, hk3] using h
          have hdegEV :
              DegenAllX e v := by
            have h :=
              DegenAllX_truncBiasGate_of_lt
                c 3 bias v hvLt3
                (by omega) hdegV
            simpa [e, hk3] using h
          have huE : u < e.length := by
            rw [heLen4]
            omega
          have hvE : v < e.length := by
            rw [heLen4]
            omega
          obtain
            ⟨z, hzWF, hzOut, hzLen, _hzMu⟩ :=
            eliminate2_allX_mu_length
              e heWF u v
              huE hvE huv
              (by rw [heLen4]; omega)
              (by rw [heLen4]; omega)
              hdegEU hdegEV
          have hzComp :
              ∀ x : Nat → Bool,
                circuitOutput z x =
                  MOD 3 0 3 x := by
            intro x
            rw [hzOut x]
            exact heComp x
          have hzLen2 : z.length = 2 := by
            rw [heLen4] at hzLen
            omega
          have hlowZ :=
            L3StructuralLower.lower_r0_wf hzWF hzComp
          rw [hzLen2] at hlowZ
          omega

    rcases hsome4 with hu4 | hv4

    · subst u
      have hvLe3 : v ≤ 3 := by omega
      have hweight4 :
          weight
              (c.get
                ⟨4, by omega⟩).fn +
            weight
              (c.get
                ⟨v, by omega⟩).fn =
          5 := by
        simpa [Nat.add_comm] using hweightUV
      have hmuTop :
          mu e +
              weight
                (c.get
                  ⟨4, by omega⟩).fn +
              weight
                (c.get
                  ⟨5, by omega⟩).fn =
            mu c := by
        dsimp [e]
        have hmu0 :=
          mu_truncBiasGate_last_two
            c 3 bias
            (by omega)
            (by rw [hlen])
        simpa [e, hk3] using hmu0
      by_cases hv3 : v = 3
      · subst v
        have hdegEV :
            DegenAllX e 3 := by
          have h :=
            DegenAllX_truncBiasGate_at
              c 3 bias (by omega) hdegV
          simpa [e, hk3] using h
        have hvE : 3 < e.length := by
          rw [heLen4]
          omega
        have hweightEV :
            weight
                (e.get ⟨3, hvE⟩).fn =
              weight
                (c.get
                  ⟨3, by omega⟩).fn := by
          have h := weight_truncBiasGate_at c 3 bias (by omega)
          simpa [e, hk3] using h
        obtain
          ⟨d, hdWF, hdOutE, hdLen, hdMuE⟩ :=
          length4_r0_output_reduce_mu
            e heWF heComp heLen4
            hvE (by rw [heLen4])
            hdegEV
        rw [hweightEV] at hdMuE
        refine
          ⟨d, hdWF, ?_, hdLen, ?_⟩
        · intro x
          rw [hdOutE x, heOut x]
        · omega
      · have hvLt3 : v < 3 := by omega
        have hdegEV :
            DegenAllX e v := by
          have h :=
            DegenAllX_truncBiasGate_of_lt
              c 3 bias v hvLt3
              (by omega) hdegV
          simpa [e, hk3] using h
        have hvE : v < e.length := by
          rw [heLen4]
          omega
        have hvEInternal :
            v + 1 < e.length := by
          rw [heLen4]
          omega
        have hweightEV :
            weight
                (e.get ⟨v, hvE⟩).fn =
              weight
              (c.get
                  ⟨v, by omega⟩).fn := by
          have h :=
            weight_truncBiasGate_of_lt
              c 3 bias v hvLt3
              (by omega)
          simpa [e, hk3] using h
        obtain
          ⟨d, hdWF, hdMuStep, hrun,
            hdLenStep, _⟩ :=
          eliminate_step_allX
            e heWF v hvE hdegEV
        have hdOutE :
            ∀ x : Nat → Bool,
              circuitOutput d x =
                circuitOutput e x := by
          intro x
          unfold circuitOutput
          rw [hrun x]
          exact
            removeAt_getLastD_eq_of_ne_last
              (runCircuitAux x [] e)
              false v
              (by
                rw [runCircuitAux_length]
                exact hvEInternal)
        have hdLen : d.length = 3 := by
          rw [heLen4] at hdLenStep
          omega
        rw [hweightEV] at hdMuStep
        refine
          ⟨d, hdWF, ?_, hdLen, ?_⟩
        · intro x
          rw [hdOutE x, heOut x]
        · omega

    · subst v
      have huLe3 : u ≤ 3 := by omega
      have hweight4 :
          weight
              (c.get
                ⟨u, by omega⟩).fn +
          weight
              (c.get
                ⟨4, by omega⟩).fn =
          5 := by
        exact hweightUV
      have hmuTop :
          mu e +
              weight
                (c.get
                  ⟨4, by omega⟩).fn +
              weight
                (c.get
                  ⟨5, by omega⟩).fn =
            mu c := by
        dsimp [e]
        have hmu0 :=
          mu_truncBiasGate_last_two
            c 3 bias
            (by omega)
            (by rw [hlen])
        simpa [e, hk3] using hmu0
      by_cases hu3 : u = 3
      · subst u
        have hdegEU :
            DegenAllX e 3 := by
          have h :=
            DegenAllX_truncBiasGate_at
              c 3 bias (by omega) hdegU
          simpa [e, hk3] using h
        have huE : 3 < e.length := by
          rw [heLen4]
          omega
        have hweightEU :
            weight
                (e.get ⟨3, huE⟩).fn =
              weight
                (c.get
                  ⟨3, by omega⟩).fn := by
          have h := weight_truncBiasGate_at c 3 bias (by omega)
          simpa [e, hk3] using h
        obtain
          ⟨d, hdWF, hdOutE, hdLen, hdMuE⟩ :=
          length4_r0_output_reduce_mu
            e heWF heComp heLen4
            huE (by rw [heLen4])
            hdegEU
        rw [hweightEU] at hdMuE
        refine
          ⟨d, hdWF, ?_, hdLen, ?_⟩
        · intro x
          rw [hdOutE x, heOut x]
        · omega
      · have huLt3 : u < 3 := by omega
        have hdegEU :
            DegenAllX e u := by
          have h :=
            DegenAllX_truncBiasGate_of_lt
              c 3 bias u huLt3
              (by omega) hdegU
          simpa [e, hk3] using h
        have huE : u < e.length := by
          rw [heLen4]
          omega
        have huEInternal :
            u + 1 < e.length := by
          rw [heLen4]
          omega
        have hweightEU :
            weight
                (e.get ⟨u, huE⟩).fn =
              weight
                (c.get
                  ⟨u, by omega⟩).fn := by
          have h :=
            weight_truncBiasGate_of_lt
              c 3 bias u huLt3
              (by omega)
          simpa [e, hk3] using h
        obtain
          ⟨d, hdWF, hdMuStep, hrun,
            hdLenStep, _⟩ :=
          eliminate_step_allX
            e heWF u huE hdegEU
        have hdOutE :
            ∀ x : Nat → Bool,
              circuitOutput d x =
                circuitOutput e x := by
          intro x
          unfold circuitOutput
          rw [hrun x]
          exact
            removeAt_getLastD_eq_of_ne_last
              (runCircuitAux x [] e)
              false u
              (by
                rw [runCircuitAux_length]
                exact huEInternal)
        have hdLen : d.length = 3 := by
          rw [heLen4] at hdLenStep
          omega
        rw [hweightEU] at hdMuStep
        refine
          ⟨d, hdWF, ?_, hdLen, ?_⟩
        · intro x
          rw [hdOutE x, heOut x]
        · omega

  · have heLen5 : e.length = 5 := by
      rw [heLenK, hk4]
    have hq5 : q = 5 := by
      rw [hlen] at hqOut
      omega
    have hweightQ5 :
        weight (c.get ⟨5, by omega⟩).fn = 3 := by
      simpa [hq5] using hweightQ
    have huLe4 : u ≤ 4 := by
      rw [hlen] at huInternal
      omega
    have hvLe4 : v ≤ 4 := by
      rw [hlen] at hvInternal
      omega
    have hmuTop :
        mu e +
            weight
              (c.get
                ⟨5, by omega⟩).fn =
          mu c := by
      dsimp [e]
      have hmu0 :=
        mu_truncBiasGate_immediate
          c 4 bias
          (by omega)
          (by rw [hlen])
      simpa [e, hk4] using hmu0

    by_cases hu4 : u = 4
    · subst u
      have hvLt4 : v < 4 := by omega
      have hdegEU :
          DegenAllX e 4 := by
        have h :=
          DegenAllX_truncBiasGate_at
            c 4 bias (by omega) hdegU
        simpa [e, hk4] using h
      have hdegEV :
          DegenAllX e v := by
        have h :=
          DegenAllX_truncBiasGate_of_lt
            c 4 bias v hvLt4
            (by omega) hdegV
        simpa [e, hk4] using h
      have huE : 4 < e.length := by
        rw [heLen5]
        omega
      have hvEInternal :
          v + 1 < e.length := by
        rw [heLen5]
        omega
      have hweightEU :
          weight
              (e.get ⟨4, huE⟩).fn =
            weight
                (c.get
                  ⟨4, by omega⟩).fn := by
        have h := weight_truncBiasGate_at c 4 bias (by omega)
        simpa [e, hk4] using h
      have hvE : v < e.length := by
        rw [heLen5]
        omega
      have hweightEV :
          weight
              (e.get ⟨v, hvE⟩).fn =
            weight
                (c.get
                  ⟨v, by omega⟩).fn := by
        have h :=
          weight_truncBiasGate_of_lt
            c 4 bias v hvLt4
            (by omega)
        simpa [e, hk4] using h
      obtain
        ⟨d, hdWF, hdOutE, hdLen, hdMuE⟩ :=
        length5_r0_output_internal_reduce_mu
          e heWF heComp heLen5
          huE (by omega)
          hvEInternal (by omega)
          hdegEU hdegEV
      rw [hweightEU, hweightEV] at hdMuE
      refine
        ⟨d, hdWF, ?_, hdLen, ?_⟩
      · intro x
        rw [hdOutE x, heOut x]
      · omega

    · by_cases hv4 : v = 4
      · subst v
        have huLt4 : u < 4 := by omega
        have hdegEV :
            DegenAllX e 4 := by
          have h :=
            DegenAllX_truncBiasGate_at
              c 4 bias (by omega) hdegV
          simpa [e, hk4] using h
        have hdegEU :
            DegenAllX e u := by
          have h :=
            DegenAllX_truncBiasGate_of_lt
              c 4 bias u huLt4
              (by omega) hdegU
          simpa [e, hk4] using h
        have hvE : 4 < e.length := by
          rw [heLen5]
          omega
        have huEInternal :
            u + 1 < e.length := by
          rw [heLen5]
          omega
        have hweightEV :
            weight
                (e.get ⟨4, hvE⟩).fn =
              weight
                (c.get
                  ⟨4, by omega⟩).fn := by
          have h := weight_truncBiasGate_at c 4 bias (by omega)
          simpa [e, hk4] using h
        have huE : u < e.length := by
          rw [heLen5]
          omega
        have hweightEU :
            weight
                (e.get ⟨u, huE⟩).fn =
              weight
                (c.get
                  ⟨u, by omega⟩).fn := by
          have h :=
            weight_truncBiasGate_of_lt
              c 4 bias u huLt4
              (by omega)
          simpa [e, hk4] using h
        obtain
          ⟨d, hdWF, hdOutE, hdLen, hdMuE⟩ :=
          length5_r0_output_internal_reduce_mu
            e heWF heComp heLen5
            hvE (by omega)
            huEInternal (by omega)
            hdegEV hdegEU
        rw [hweightEV, hweightEU] at hdMuE
        refine
          ⟨d, hdWF, ?_, hdLen, ?_⟩
        · intro x
          rw [hdOutE x, heOut x]
        · omega

      · have huLt4 : u < 4 := by omega
        have hvLt4 : v < 4 := by omega
        have hdegEU :
            DegenAllX e u := by
          have h :=
            DegenAllX_truncBiasGate_of_lt
              c 4 bias u huLt4
              (by omega) hdegU
          simpa [e, hk4] using h
        have hdegEV :
            DegenAllX e v := by
          have h :=
            DegenAllX_truncBiasGate_of_lt
              c 4 bias v hvLt4
              (by omega) hdegV
          simpa [e, hk4] using h
        have huE : u < e.length := by
          rw [heLen5]
          omega
        have hvE : v < e.length := by
          rw [heLen5]
          omega
        have hweightEU :
            weight
                (e.get ⟨u, huE⟩).fn =
              weight
                (c.get
                  ⟨u, by omega⟩).fn := by
          have h :=
            weight_truncBiasGate_of_lt
              c 4 bias u huLt4
              (by omega)
          simpa [e, hk4] using h
        have hweightEV :
            weight
                (e.get ⟨v, hvE⟩).fn =
              weight
                (c.get
                  ⟨v, by omega⟩).fn := by
          have h :=
            weight_truncBiasGate_of_lt
              c 4 bias v hvLt4
              (by omega)
          simpa [e, hk4] using h
        obtain
          ⟨d, hdWF, hdOutE, hdLen2, hdMu2⟩ :=
          eliminate2_allX_mu_length
            e heWF u v
            huE hvE huv
            (by rw [heLen5]; omega)
            (by rw [heLen5]; omega)
            hdegEU hdegEV
        have hdLen : d.length = 3 := by
          rw [heLen5] at hdLen2
          omega
        rw [hweightEU, hweightEV] at hdMu2
        refine
          ⟨d, hdWF, ?_, hdLen, ?_⟩
        · intro x
          rw [hdOutE x, heOut x]
        · omega

/-- Complete false-polarity output-boundary branch.

After fixing the blocking raw input to `false` and dropping it, the resulting
six-gate circuit computes `MOD(3,0,3)`.  The blocked input-AND, its XOR
consumer, and the distinct raw-input XOR reader are three pairwise-distinct
degenerate gates of weights `2,3,3`.  If either XOR reader is the original
output, the generic six-gate closure above removes exactly total weight 8 and
three gates, which is equivalent to the exact profile

`ΔA = 1`, `ΔX = 2`.
-/
theorem false_blocked_output_boundary_gives_r0_counts
    (c : Circuit)
    (hcan : Canonical40 c)
    {t p q r : Nat}
    {aq ar : Bool}
    (ht : t < 4)
    (hblock : BlockedDirectAndAt c t p false)
    (hpq : p < q)
    (hq : q < c.length)
    (hqfn :
      (c.getD q GATE_DEFAULT).fn =
        GateFn.xorLike aq)
    (hreadQ : ReadsGateAt c q p)
    (hr : r < c.length)
    (hrp : r ≠ p)
    (hrq : r ≠ q)
    (hrfn :
      (c.getD r GATE_DEFAULT).fn =
        GateFn.xorLike ar)
    (hdegRFixed :
      DegenAllX (fixInput t false c) r)
    (hboundary :
      q + 1 = c.length ∨
      r + 1 = c.length) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x =
          MOD 3 0 3 x) ∧
      d.length = 3 ∧
      Acount c = Acount d + 1 ∧
      Xcount c = Xcount d + 2 := by
  have hblock0 := hblock
  rcases hblock with
    ⟨hp, a, b, cc, hpfnD, _hside⟩

  let fixed := fixInput t false c
  let base := dropCircuit4 t fixed

  have hwfFixed :
      WFFrom 0 fixed :=
    WFFrom_fixInput
      0 t false c hcan.1.1

  have hlenFixed :
      fixed.length = c.length := by
    dsimp [fixed]
    exact fixInput_length t false c

  have hbaseWF :
      WFFrom 0 base := by
    dsimp [base]
    exact
      WFFrom_dropCircuit4
        0 t fixed hwfFixed

  have hbaseLen :
      base.length = 6 := by
    dsimp [base]
    rw [dropCircuit4_length, hlenFixed]
    exact hcan.1.2.2

  have hbaseComp :
      ∀ x : Nat → Bool,
        circuitOutput base x =
          MOD 3 0 3 x := by
    intro x
    dsimp [base, fixed]
    simpa [restrictCircuit4] using
      restrictCircuit4_false_computes_r0
        c hcan.1.2.1 ht x

  have hpFixed : p < fixed.length := by
    rw [hlenFixed]
    exact hp
  have hqFixed : q < fixed.length := by
    rw [hlenFixed]
    exact hq
  have hrFixed : r < fixed.length := by
    rw [hlenFixed]
    exact hr

  obtain ⟨out, hout⟩ :=
    blockedDirectAnd_constant_after_fix
      c hcan.1.1 hblock0

  have hdegPFixed :
      DegenAllX fixed p :=
    Or.inl ⟨out, hout⟩

  have hreadQFixed :
      ReadsGateAt fixed q p := by
    dsimp [fixed]
    exact
      fixInput_preserves_gate_read
        c t false hq hreadQ

  have hreadQGet :
      (fixed.get ⟨q, hqFixed⟩).lhs =
          .gate p ∨
      (fixed.get ⟨q, hqFixed⟩).rhs =
          .gate p := by
    unfold ReadsGateAt at hreadQFixed
    rw [
      L4ActualGraphCounts.getD_eq_get_of_lt
        fixed q hqFixed GATE_DEFAULT]
      at hreadQFixed
    exact hreadQFixed

  have hdegQFixed :
      DegenAllX fixed q :=
    cascade_degenAllX
      fixed hwfFixed p out hout
      q hqFixed hreadQGet

  have hdegP :
      DegenAllX base p := by
    dsimp [base]
    exact
      DegenAllX_dropCircuit4
        t fixed p hdegPFixed

  have hdegQ :
      DegenAllX base q := by
    dsimp [base]
    exact
      DegenAllX_dropCircuit4
        t fixed q hdegQFixed

  have hdegR :
      DegenAllX base r := by
    dsimp [base]
    exact
      DegenAllX_dropCircuit4
        t fixed r hdegRFixed

  have hpBase : p < base.length := by
    rw [hbaseLen]
    rw [hcan.1.2.2] at hp
    exact hp
  have hqBase : q < base.length := by
    rw [hbaseLen]
    rw [hcan.1.2.2] at hq
    exact hq
  have hrBase : r < base.length := by
    rw [hbaseLen]
    rw [hcan.1.2.2] at hr
    exact hr

  have hpInternalBase :
      p + 1 < base.length := by
    rw [hbaseLen]
    have hq6 := hq
    rw [hcan.1.2.2] at hq6
    omega

  have hpfn :
      (c.get ⟨p, hp⟩).fn =
        GateFn.andLike a b cc := by
    rw [
      ← L4ActualGraphCounts.getD_eq_get_of_lt
        c p hp GATE_DEFAULT]
    exact hpfnD

  have hqfnGet :
      (c.get ⟨q, hq⟩).fn =
        GateFn.xorLike aq := by
    rw [
      ← L4ActualGraphCounts.getD_eq_get_of_lt
        c q hq GATE_DEFAULT]
    exact hqfn

  have hrfnGet :
      (c.get ⟨r, hr⟩).fn =
        GateFn.xorLike ar := by
    rw [
      ← L4ActualGraphCounts.getD_eq_get_of_lt
        c r hr GATE_DEFAULT]
    exact hrfn

  have hpfnFixed :
      (fixed.get ⟨p, hpFixed⟩).fn =
        GateFn.andLike a b cc := by
    have hpres :
        (fixed.get ⟨p, hpFixed⟩).fn =
          (c.get ⟨p, hp⟩).fn := by
      dsimp [fixed]
      exact
        fixInput_gateFn_preserved
          c t false hp
    rw [hpres]
    exact hpfn

  have hqfnFixed :
      (fixed.get ⟨q, hqFixed⟩).fn =
        GateFn.xorLike aq := by
    have hpres :
        (fixed.get ⟨q, hqFixed⟩).fn =
          (c.get ⟨q, hq⟩).fn := by
      dsimp [fixed]
      exact
        fixInput_gateFn_preserved
          c t false hq
    rw [hpres]
    exact hqfnGet

  have hrfnFixed :
      (fixed.get ⟨r, hrFixed⟩).fn =
        GateFn.xorLike ar := by
    have hpres :
        (fixed.get ⟨r, hrFixed⟩).fn =
          (c.get ⟨r, hr⟩).fn := by
      dsimp [fixed]
      exact
        fixInput_gateFn_preserved
          c t false hr
    rw [hpres]
    exact hrfnGet

  have hpfnBase :
      (base.get ⟨p, hpBase⟩).fn =
        GateFn.andLike a b cc := by
    dsimp [base]
    have hpres :=
      dropCircuit4_gateFn_preserved
        t fixed hpFixed
    exact hpres.trans hpfnFixed

  have hqfnBase :
      (base.get ⟨q, hqBase⟩).fn =
        GateFn.xorLike aq := by
    dsimp [base]
    have hpres :=
      dropCircuit4_gateFn_preserved
        t fixed hqFixed
    exact hpres.trans hqfnFixed

  have hrfnBase :
      (base.get ⟨r, hrBase⟩).fn =
        GateFn.xorLike ar := by
    dsimp [base]
    have hpres :=
      dropCircuit4_gateFn_preserved
        t fixed hrFixed
    exact hpres.trans hrfnFixed

  have hweightP :
      weight
          (base.get ⟨p, hpBase⟩).fn =
        2 := by
    rw [hpfnBase]
    rfl
  have hweightQ :
      weight
          (base.get ⟨q, hqBase⟩).fn =
        3 := by
    rw [hqfnBase]
    rfl
  have hweightR :
      weight
          (base.get ⟨r, hrBase⟩).fn =
        3 := by
    rw [hrfnBase]
    rfl

  have hcase :
      ∃ d : Circuit,
        WFFrom 0 d ∧
        (∀ x : Nat → Bool,
          circuitOutput d x =
            circuitOutput base x) ∧
        d.length = 3 ∧
        mu d + 8 = mu base := by
    rcases hboundary with hqOut | hrOut
    · have hqOutBase :
          q + 1 = base.length := by
        rw [hbaseLen]
        rw [hcan.1.2.2] at hqOut
        exact hqOut
      have hrInternalBase :
          r + 1 < base.length := by
        have hrNotOut :
            r + 1 ≠ base.length := by
          intro h
          have : r = q := by omega
          exact hrq this
        omega
      exact
        length6_r0_output_two_internal_reduce_mu
          base hbaseWF hbaseComp hbaseLen
          hqBase hqOutBase
          hpInternalBase hrInternalBase
          (by exact hrp.symm)
          (by exact Nat.ne_of_lt hpq)
          hrq
          hdegQ hdegP hdegR
          hweightQ
          (by omega)

    · have hrOutBase :
          r + 1 = base.length := by
        rw [hbaseLen]
        rw [hcan.1.2.2] at hrOut
        exact hrOut
      have hqInternalBase :
          q + 1 < base.length := by
        have hqNotOut :
            q + 1 ≠ base.length := by
          intro h
          have : q = r := by omega
          exact hrq this.symm
        omega
      exact
        length6_r0_output_two_internal_reduce_mu
          base hbaseWF hbaseComp hbaseLen
          hrBase hrOutBase
          hpInternalBase hqInternalBase
          (by exact Nat.ne_of_lt hpq)
          (by exact hrp.symm)
          (by exact hrq.symm)
          hdegR hdegP hdegQ
          hweightR
          (by omega)

  obtain
    ⟨d, hdWF, hdOut, hdLen, hdMu⟩ := hcase

  have hdComp :
      ∀ x : Nat → Bool,
        circuitOutput d x =
          MOD 3 0 3 x := by
    intro x
    rw [hdOut x]
    exact hbaseComp x

  have hpartsBase :
      Xcount base + Acount base =
        base.length :=
    Xcount_Acount_length base
  have hpartsD :
      Xcount d + Acount d =
        d.length :=
    Xcount_Acount_length d
  have hweightedBase :
      mu base =
        3 * Xcount base +
          2 * Acount base :=
    mu_eq_weighted base
  have hweightedD :
      mu d =
        3 * Xcount d +
          2 * Acount d :=
    mu_eq_weighted d

  have hABase :
      Acount base = Acount c := by
    dsimp [base, fixed]
    simpa [restrictCircuit4] using
      Acount_restrictCircuit4
        t false c
  have hXBase :
      Xcount base = Xcount c := by
    dsimp [base, fixed]
    simpa [restrictCircuit4] using
      Xcount_restrictCircuit4
        t false c

  refine
    ⟨d, hdWF, hdComp, hdLen, ?_, ?_⟩
  · omega
  · omega

end L4InputANDXorConsumerFalseOutputBoundary
