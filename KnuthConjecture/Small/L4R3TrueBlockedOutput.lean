import KnuthConjecture.Small.L4R3RestrictionBridge

set_option autoImplicit false
namespace L4R3TrueBlockedOutput
open L4Canonical
open L4R3Antichain
open L4R3CascadeLength
open L4R3RestrictionBridge
open L4R3OutputBypass
open L4R3ReplaceGateAt
open L4SixGateActualSlack

theorem xor_assoc_bool
    (a b c : Bool) :
    xor (xor a b) c =
      xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem getD_take_of_lt
    {α : Type}
    (xs : List α) (n p : Nat) (d : α)
    (hp : p < n)
    (hpx : p < xs.length) :
    (xs.take n).getD p d =
      xs.getD p d := by
  induction xs generalizing n p with
  | nil =>
      simp at hpx
  | cons a rest ih =>
      cases n with
      | zero =>
          omega
      | succ n =>
          cases p with
          | zero =>
              rfl
          | succ p =>
              simp only [List.take_succ_cons,
                List.getD_cons_succ]
              exact
                ih n p
                  (by omega)
                  (by simp only [List.length_cons] at hpx; omega)

theorem runCircuitAux_flipLastGate_getD_lt
    (x : Nat → Bool)
    (prior : List Bool)
    (c : Circuit)
    {p : Nat}
    (hp : p + 1 < c.length) :
    (runCircuitAux x prior
        (flipLastGate c)).getD p false =
      (runCircuitAux x prior c).getD p false := by
  induction c generalizing prior p with
  | nil =>
      simp at hp
  | cons gd rest ih =>
      cases rest with
      | nil =>
          simp at hp
      | cons gd2 rest2 =>
          let v :=
            evalGate gd.fn
              (getWire x prior gd.lhs)
              (getWire x prior gd.rhs)
          cases p with
          | zero =>
              rfl
          | succ p =>
              have hp' :
                  p + 1 <
                    (gd2 :: rest2).length := by
                simpa using hp
              have hih :=
                ih
                  (prior := prior ++ [v])
                  (p := p) hp'
              simpa [flipLastGate,
                runCircuitAux, v] using hih

theorem runCircuitAux_truncBiasGate_getD_lt
    (c : Circuit)
    (x : Nat → Bool)
    {p k : Nat}
    (hpk : p < k)
    (hk : k < c.length)
    (bias : Bool) :
    (runCircuitAux x []
        (truncBiasGate c k bias)).getD p false =
      (runCircuitAux x [] c).getD p false := by
  cases bias with
  | false =>
      show (runCircuitAux x [] (List.take (k + 1) c)).getD p false =
        (runCircuitAux x [] c).getD p false
      rw [L4R3OutputBypass.runCircuitAux_take]
      exact
        getD_take_of_lt
          (runCircuitAux x [] c)
          (k + 1) p false
          (by omega)
          (by
            rw [runCircuitAux_length]
            omega)
  | true =>
      have hlen :
          (prefixThrough c k).length =
            k + 1 :=
        prefixThrough_length c hk
      have hflip :=
        runCircuitAux_flipLastGate_getD_lt
          x []
          (prefixThrough c k)
          (p := p)
          (by
            rw [hlen]
            omega)
      rw [show truncBiasGate c k true =
        flipLastGate
          (prefixThrough c k) by rfl]
      rw [hflip]
      unfold prefixThrough
      rw [L4R3OutputBypass.runCircuitAux_take]
      exact
        getD_take_of_lt
          (runCircuitAux x [] c)
          (k + 1) p false
          (by omega)
          (by
            rw [runCircuitAux_length]
            omega)

theorem getWire_truncBiasGate_eq_of_before
    (c : Circuit)
    (x : Nat → Bool)
    {p k : Nat}
    (hpk : p < k)
    (hk : k < c.length)
    (bias : Bool)
    (z : Wire)
    (hz :
      ∀ j, z = Wire.gate j → j ≤ p) :
    getWire x
        (runCircuitAux x []
          (truncBiasGate c k bias)) z =
      getWire x
        (runCircuitAux x [] c) z := by
  cases z with
  | inp i =>
      rfl
  | const b =>
      rfl
  | gate j =>
      have hjp : j ≤ p :=
        hz j rfl
      exact
        runCircuitAux_truncBiasGate_getD_lt
          c x
          (p := j) (k := k)
          (by omega) hk bias

theorem DegenAllX_truncBiasGate_lt
    (c : Circuit)
    {p k : Nat}
    (hpk : p < k)
    (hk : k < c.length)
    (bias : Bool)
    (hdeg : DegenAllX c p) :
    DegenAllX
      (truncBiasGate c k bias) p := by
  rcases hdeg with
    ⟨b, hb⟩ | ⟨z, s, hz, hzne, hval⟩
  · left
    refine ⟨b, ?_⟩
    intro x
    rw [runCircuitAux_truncBiasGate_getD_lt
          c x hpk hk bias]
    exact hb x
  · right
    refine
      ⟨z, s, hz, hzne, ?_⟩
    intro x
    rw [runCircuitAux_truncBiasGate_getD_lt
          c x hpk hk bias]
    rw [hval x]
    rw [getWire_truncBiasGate_eq_of_before
          c x hpk hk bias z hz]

theorem eliminate1_allX_length
    (c : Circuit)
    (hwf : WFFrom 0 c)
    {p : Nat}
    (hp : p < c.length)
    (hinternal : p + 1 < c.length)
    (hdeg : DegenAllX c p) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x =
          circuitOutput c x) ∧
      d.length + 1 = c.length := by
  obtain
    ⟨d, hwfD, _hmu, hrun, hlen,
      _hcontent⟩ :=
    eliminate_step_allX
      c hwf p hp hdeg
  refine ⟨d, hwfD, ?_, by omega⟩
  intro x
  unfold circuitOutput
  rw [hrun x]
  exact
    removeAt_getLastD_eq_of_ne_last
      (runCircuitAux x [] c)
      false p
      (by
        rw [runCircuitAux_length]
        exact hinternal)

private theorem eliminate2_allX_length_of_lt
    (c : Circuit)
    (hwf : WFFrom 0 c)
    {p q : Nat}
    (_hp : p < c.length)
    (hq : q < c.length)
    (hpq : p < q)
    (hpInternal : p + 1 < c.length)
    (hqInternal : q + 1 < c.length)
    (hdegP : DegenAllX c p)
    (hdegQ : DegenAllX c q) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x =
          circuitOutput c x) ∧
      d.length + 2 = c.length := by
  obtain
    ⟨c1, hwf1, _hmu1, hrun1,
      hlen1, _hc1⟩ :=
    eliminate_step_allX
      c hwf q hq hdegQ
  have hp1 : p < c1.length := by omega
  have hpInt1 :
      p + 1 < c1.length := by omega
  have hdegP1 :
      DegenAllX c1 p :=
    DegenAllX_transport
      c c1 q p hpq hrun1 hdegP
  obtain
    ⟨c2, hwf2, _hmu2, hrun2,
      hlen2, _hc2⟩ :=
    eliminate_step_allX
      c1 hwf1 p hp1 hdegP1
  refine ⟨c2, hwf2, ?_, by omega⟩
  intro x
  have hrem1 :
      (removeAt q
        (runCircuitAux x [] c)).length =
        c.length - 1 := by
    rw [removeAt_length q _
      (by
        rw [runCircuitAux_length]
        exact hq)]
    rw [runCircuitAux_length]
  unfold circuitOutput
  rw [hrun2 x, hrun1 x]
  rw [removeAt_getLastD_eq_of_ne_last
        (removeAt q
          (runCircuitAux x [] c))
        false p]
  · exact
      removeAt_getLastD_eq_of_ne_last
        (runCircuitAux x [] c)
        false q
        (by
          rw [runCircuitAux_length]
          exact hqInternal)
  · rw [hrem1]
    omega

theorem eliminate2_allX_length
    (c : Circuit)
    (hwf : WFFrom 0 c)
    {p q : Nat}
    (hp : p < c.length)
    (hq : q < c.length)
    (hne : p ≠ q)
    (hpInternal : p + 1 < c.length)
    (hqInternal : q + 1 < c.length)
    (hdegP : DegenAllX c p)
    (hdegQ : DegenAllX c q) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x =
          circuitOutput c x) ∧
      d.length + 2 = c.length := by
  rcases Nat.lt_or_gt_of_ne hne with hpq | hqp
  · exact
      eliminate2_allX_length_of_lt
        c hwf hp hq hpq hpInternal hqInternal hdegP hdegQ
  · exact
      eliminate2_allX_length_of_lt
        c hwf hq hp hqp hqInternal hpInternal hdegQ hdegP

theorem dropCircuit4_preserves_gate_read
    (i : Nat)
    {c : Circuit}
    {q p : Nat}
    (hq : q < c.length)
    (hread : ReadsGateAt c q p) :
    ReadsGateAt
      (dropCircuit4 i c) q p := by
  have hq' :
      q < (dropCircuit4 i c).length := by
    simpa [dropCircuit4_length] using hq
  have hget :
      (dropCircuit4 i c).getD q
          GATE_DEFAULT =
        dropGate4 i
          (c.getD q GATE_DEFAULT) := by
    rw [L4R3EliminationAdapter.getD_eq_get_of_lt
          (dropCircuit4 i c) q hq'
          GATE_DEFAULT]
    rw [L4R3EliminationAdapter.getD_eq_get_of_lt
          c q hq GATE_DEFAULT]
    simp [dropCircuit4, dropGate4,
      List.getElem_map]
  unfold ReadsGateAt at hread ⊢
  rw [hget]
  rcases hread with h | h
  · left
    show dropWire4 i (List.getD c q GATE_DEFAULT).lhs = Wire.gate p
    rw [h]; rfl
  · right
    show dropWire4 i (List.getD c q GATE_DEFAULT).rhs = Wire.gate p
    rw [h]; rfl

theorem DegenAllX_dropCircuit4
    (i : Nat)
    {c : Circuit}
    {p : Nat}
    (hdeg : DegenAllX c p) :
    DegenAllX (dropCircuit4 i c) p := by
  rcases hdeg with
    ⟨b, hb⟩ | ⟨z, s, hz, hzne, hval⟩
  · left
    refine ⟨b, ?_⟩
    intro x
    rw [runCircuitAux_dropCircuit4]
    exact hb _
  · right
    refine
      ⟨dropWire4 i z, s, ?_, ?_, ?_⟩
    · intro k hk
      cases z with
      | inp j =>
          cases hk
      | const b =>
          cases hk
      | gate j =>
          injection hk with hj
          subst k
          exact hz j rfl
    · intro hk
      cases z with
      | inp j =>
          cases hk
      | const b =>
          cases hk
      | gate j =>
          apply hzne
          injection hk with hj
          subst j
          rfl
    · intro x
      rw [runCircuitAux_dropCircuit4]
      rw [hval]
      rw [getWire_dropWire4]

theorem constantGate_dropCircuit4
    (i : Nat)
    {c : Circuit}
    {p : Nat} {b : Bool}
    (hb :
      ∀ x : Nat → Bool,
        (runCircuitAux x [] c).getD p false =
          b) :
    ∀ x : Nat → Bool,
      (runCircuitAux x []
        (dropCircuit4 i c)).getD p false =
          b := by
  intro x
  rw [runCircuitAux_dropCircuit4]
  exact hb _

theorem circuitOutput_eq_getD_of_last
    (c : Circuit)
    (x : Nat → Bool)
    {p : Nat}
    (hpos : 0 < c.length)
    (hlast : p + 1 = c.length) :
    circuitOutput c x =
      (runCircuitAux x [] c).getD p false := by
  have h :=
    L4GraphReducedMinimal.output_eq_getD_last
      c x hpos
  have hp :
      p = c.length - 1 := by omega
  simpa [hp] using h

theorem mod3_r2_const_false
    (b : Bool)
    (h :
      ∀ x : Nat → Bool,
        MOD 3 2 3 x = b) :
    False := by
  obtain ⟨x, hx⟩ :=
    (mod3_3_not_const_nor_proj
      2 (by omega)).1 b
  exact hx (h x)

theorem mod3_r2_proj_false
    (i : Nat) (s : Bool)
    (h :
      ∀ x : Nat → Bool,
        MOD 3 2 3 x = xor (x i) s) :
    False := by
  obtain ⟨x, hx⟩ :=
    mod3_3_not_proj_any
      2 (by omega) i s
  exact hx (h x)

theorem lower_r2_contra_of_len_le_three
    {c : Circuit}
    (hwf : WFFrom 0 c)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          MOD 3 2 3 x)
    (hlen : c.length ≤ 3) :
    False := by
  have h4 := L3StructuralLower.lower_r2_wf hwf hcomp
  omega

theorem true_blocked_output_consumer_impossible
    (c : Circuit)
    (hcan : Canonical40 c)
    {i posQ posP posR : Nat}
    (hi : i < 4)
    (hQ :
      BlockedDirectAndAt c i posQ true)
    (hP :
      IsDirectAndConsumerAt c i posP)
    (hneQP : posQ ≠ posP)
    (hRout : posR + 1 = c.length)
    (hRread : ReadsGateAt c posR posQ) :
    False := by
  have hQdirect :=
    BlockedDirectAndAt.isDirect hQ
  have hQinternal :=
    canonical40_direct_and_not_output
      c hcan hi hQdirect
  have hPinternal :=
    canonical40_direct_and_not_output
      c hcan hi hP
  let fixed := fixInput i true c
  let s := restrictCircuit4 i true c
  have hwfFixed :
      WFFrom 0 fixed :=
    WFFrom_fixInput 0 i true c hcan.1.1
  have hwfS :
      WFFrom 0 s :=
    WFFrom_restrictCircuit4
      0 i true c hcan.1.1
  have hlenS :
      s.length = 6 := by
    rw [restrictCircuit4_length,
        hcan.1.2.2]
  have hcompS :
      ∀ x : Nat → Bool,
        circuitOutput s x =
          MOD 3 2 3 x :=
    restrictCircuit4_true_computes_r2
      c hcan.1.2.1 hi
  obtain ⟨outQ, houtQFixed⟩ :=
    blockedDirectAnd_constant_after_fix
      c hcan.1.1 hQ
  have houtQ :
      ∀ x : Nat → Bool,
        (runCircuitAux x [] s).getD
            posQ false = outQ := by
    unfold s restrictCircuit4
    exact
      constantGate_dropCircuit4
        i houtQFixed
  have hdegPFixed :
      DegenAllX fixed posP :=
    directAnd_degen_after_fix
      c hcan.1.1 hP
  have hdegP :
      DegenAllX s posP := by
    unfold s restrictCircuit4
    exact
      DegenAllX_dropCircuit4
        i hdegPFixed
  have hRlt :
      posR < c.length := by omega
  have hRreadFixed :
      ReadsGateAt fixed posR posQ :=
    fixInput_preserves_gate_read
      c i true hRlt hRread
  have hRreadS :
      ReadsGateAt s posR posQ := by
    unfold s restrictCircuit4
    exact
      dropCircuit4_preserves_gate_read
        i
        (by
          simpa [fixInput_length] using hRlt)
        hRreadFixed
  have hRltS :
      posR < s.length := by
    rw [hlenS]
    rw [hcan.1.2.2] at hRout
    omega
  have hRoutS :
      posR + 1 = s.length := by
    rw [hlenS]
    rw [hcan.1.2.2] at hRout
    exact hRout
  have hgetR :
      s.getD posR GATE_DEFAULT =
        s.get ⟨posR, hRltS⟩ :=
    L4R3EliminationAdapter.getD_eq_get_of_lt
      s posR hRltS GATE_DEFAULT
  have hRreadGet :
      (s.get ⟨posR, hRltS⟩).lhs =
          Wire.gate posQ ∨
      (s.get ⟨posR, hRltS⟩).rhs =
          Wire.gate posQ := by
    unfold ReadsGateAt at hRreadS
    rwa [← hgetR]
  have hdegR :
      DegenAllX s posR :=
    cascade_degenAllX
      s hwfS
      posQ outQ houtQ
      posR hRltS hRreadGet
  have hposS : 0 < s.length := by
    rw [hlenS]
    omega
  rcases hdegR with
    ⟨bR, hbR⟩ |
      ⟨zR, sR, hzR, hzneR, hvalR⟩
  · apply mod3_r2_const_false bR
    intro x
    calc
      MOD 3 2 3 x =
          circuitOutput s x :=
        (hcompS x).symm
      _ =
          (runCircuitAux x [] s).getD
            posR false :=
        circuitOutput_eq_getD_of_last
          s x hposS hRoutS
      _ = bR := hbR x
  · cases hzRw : zR with
    | const b =>
        apply
          mod3_r2_const_false
            (xor b sR)
        intro x
        calc
          MOD 3 2 3 x =
              circuitOutput s x :=
            (hcompS x).symm
          _ =
              (runCircuitAux x [] s).getD
                posR false :=
            circuitOutput_eq_getD_of_last
              s x hposS hRoutS
          _ =
              xor
                (getWire x
                  (runCircuitAux x [] s)
                  zR) sR :=
            hvalR x
          _ = xor b sR := by
            simp [hzRw, getWire]
    | inp j =>
        apply mod3_r2_proj_false j sR
        intro x
        calc
          MOD 3 2 3 x =
              circuitOutput s x :=
            (hcompS x).symm
          _ =
              (runCircuitAux x [] s).getD
                posR false :=
            circuitOutput_eq_getD_of_last
              s x hposS hRoutS
          _ =
              xor
                (getWire x
                  (runCircuitAux x [] s)
                  zR) sR :=
            hvalR x
          _ = xor (x j) sR := by
            simp [hzRw, getWire]
    | gate k =>
        have hkLe : k ≤ posR :=
          hzR k hzRw
        have hkNe : k ≠ posR := by
          intro hk
          apply hzneR
          simp [hzRw, hk]
        have hkR : k < posR := by omega
        have hkS : k < s.length := by omega
        have houtK :
            ∀ x : Nat → Bool,
              circuitOutput s x =
                xor
                  (computedWireFrom
                    x [] s (.gate k)) sR := by
          intro x
          calc
            circuitOutput s x =
                (runCircuitAux x [] s).getD
                  posR false :=
              circuitOutput_eq_getD_of_last
                s x hposS hRoutS
            _ =
                xor
                  (getWire x
                    (runCircuitAux x [] s)
                    zR) sR :=
              hvalR x
            _ =
                xor
                  (computedWireFrom
                    x [] s (.gate k)) sR := by
              simp [hzRw, computedWireFrom,
                getWire]
        let d0 :=
          truncBiasGate s k sR
        have hwf0 :
            WFFrom 0 d0 :=
          WFFrom_truncBiasGate
            s hwfS k sR
        have hcomp0 :
            ∀ x : Nat → Bool,
              circuitOutput d0 x =
                MOD 3 2 3 x := by
          intro x
          unfold d0
          rw [circuitOutput_truncBiasGate
                s x hkS sR]
          rw [← houtK x]
          exact hcompS x
        have hlen0 :
            d0.length = k + 1 := by
          unfold d0
          exact
            truncBiasGate_length
              s hkS sR
        by_cases hqk : posQ = k
        · apply
            mod3_r2_const_false
              (xor outQ sR)
          intro x
          calc
            MOD 3 2 3 x =
                circuitOutput s x :=
              (hcompS x).symm
            _ =
                xor
                  (computedWireFrom
                    x [] s (.gate k)) sR :=
              houtK x
            _ = xor outQ sR := by
              simp only [computedWireFrom,
                getWire, List.nil_append]
              rw [← hqk]
              exact congrArg
                (fun t => xor t sR)
                (houtQ x)
        · by_cases hk2 : k ≤ 2
          · exact
              lower_r2_contra_of_len_le_three
                hwf0 hcomp0
                (by
                  rw [hlen0]
                  omega)
          · have hkCases :
                k = 3 ∨ k = 4 := by
              rw [hlenS] at hkS
              omega
            rcases hkCases with rfl | rfl
            · have hqCases :
                  posQ < 3 ∨ posQ = 4 := by
                have hqLt :
                    posQ < 6 := by
                  rw [← hlenS]
                  unfold s restrictCircuit4
                  simp [dropCircuit4_length,
                    fixInput_length]
                  exact hQ.1
                omega
              rcases hqCases with hq3 | hq4
              · have hdegQ0 :
                    DegenAllX d0 posQ := by
                  unfold d0
                  exact
                    DegenAllX_truncBiasGate_lt
                      s hq3
                      (by
                        rw [hlenS]
                        omega)
                      sR
                      (Or.inl ⟨outQ, houtQ⟩)
                obtain
                  ⟨d1, hwf1, hout1,
                    hlen1⟩ :=
                  eliminate1_allX_length
                    d0 hwf0
                    (p := posQ)
                    (by
                      rw [hlen0]
                      omega)
                    (by
                      rw [hlen0]
                      omega)
                    hdegQ0
                have hcomp1 :
                    ∀ x,
                      circuitOutput d1 x =
                        MOD 3 2 3 x := by
                  intro x
                  rw [hout1 x]
                  exact hcomp0 x
                exact
                  lower_r2_contra_of_len_le_three
                    hwf1 hcomp1
                    (by omega)
              · have hpLe :
                    posP ≤ 3 := by
                  have hpLt :
                      posP < 6 := by
                    rw [← hlenS]
                    unfold s restrictCircuit4
                    simp [dropCircuit4_length,
                      fixInput_length]
                    exact hP.1
                  omega
                by_cases hp3 : posP < 3
                · have hdegP0 :
                      DegenAllX d0 posP := by
                    unfold d0
                    exact
                      DegenAllX_truncBiasGate_lt
                        s hp3
                        (by
                          rw [hlenS]
                          omega)
                        sR hdegP
                  obtain
                    ⟨d1, hwf1, hout1,
                      hlen1⟩ :=
                    eliminate1_allX_length
                      d0 hwf0
                      (p := posP)
                      (by
                        rw [hlen0]
                        omega)
                      (by
                        rw [hlen0]
                        omega)
                      hdegP0
                  have hcomp1 :
                      ∀ x,
                        circuitOutput d1 x =
                          MOD 3 2 3 x := by
                    intro x
                    rw [hout1 x]
                    exact hcomp0 x
                  exact
                    lower_r2_contra_of_len_le_three
                      hwf1 hcomp1
                      (by omega)
                · have hpEq : posP = 3 := by omega
                  subst posP
                  rcases hdegP with
                    ⟨bP, hbP⟩ |
                      ⟨zP, sP, hzP, hzneP,
                        hvalP⟩
                  · apply
                      mod3_r2_const_false
                        (xor bP sR)
                    intro x
                    calc
                      MOD 3 2 3 x =
                          circuitOutput s x :=
                        (hcompS x).symm
                      _ =
                          xor
                            (computedWireFrom
                              x [] s
                              (.gate 3)) sR :=
                        houtK x
                      _ = xor bP sR := by
                        simp only [computedWireFrom,
                getWire, List.nil_append]
                        rw [hbP x]
                  · cases hzPw : zP with
                    | const b =>
                        apply
                          mod3_r2_const_false
                            (xor
                              (xor b sP) sR)
                        intro x
                        calc
                          MOD 3 2 3 x =
                              circuitOutput s x :=
                            (hcompS x).symm
                          _ =
                              xor
                                (computedWireFrom
                                  x [] s
                                  (.gate 3)) sR :=
                            houtK x
                          _ =
                              xor
                                (xor b sP) sR := by
                            simp only [computedWireFrom,
                getWire, List.nil_append]
                            rw [hvalP x]
                            simp [hzPw, getWire]
                    | inp j =>
                        apply
                          mod3_r2_proj_false
                            j (xor sP sR)
                        intro x
                        calc
                          MOD 3 2 3 x =
                              circuitOutput s x :=
                            (hcompS x).symm
                          _ =
                              xor
                                (computedWireFrom
                                  x [] s
                                  (.gate 3)) sR :=
                            houtK x
                          _ =
                              xor
                                (xor (x j) sP) sR := by
                            simp only [computedWireFrom,
                getWire, List.nil_append]
                            rw [hvalP x]
                            simp [hzPw, getWire]
                          _ =
                              xor (x j)
                                (xor sP sR) := by
                            exact xor_assoc_bool
                              (x j) sP sR
                    | gate j =>
                        have hjLe :
                            j ≤ 3 :=
                          hzP j hzPw
                        have hjNe : j ≠ 3 := by
                          intro hj
                          apply hzneP
                          simp [hzPw, hj]
                        have hj : j < 3 := by omega
                        let d1 :=
                          truncBiasGate
                            s j (xor sP sR)
                        have hwf1 :=
                          WFFrom_truncBiasGate
                            s hwfS j
                            (xor sP sR)
                        have hcomp1 :
                            ∀ x,
                              circuitOutput d1 x =
                                MOD 3 2 3 x := by
                          intro x
                          unfold d1
                          rw [circuitOutput_truncBiasGate
                                s x
                                (by
                                  rw [hlenS]
                                  omega)
                                (xor sP sR)]
                          calc
                            xor
                                (computedWireFrom
                                  x [] s
                                  (.gate j))
                                (xor sP sR) =
                              xor
                                (xor
                                  (computedWireFrom
                                    x [] s
                                    (.gate j)) sP)
                                sR := by
                              symm
                              exact xor_assoc_bool
                                (computedWireFrom
                                  x [] s
                                  (.gate j))
                                sP sR
                            _ =
                              xor
                                (computedWireFrom
                                  x [] s
                                  (.gate 3)) sR := by
                              simp only [computedWireFrom,
                getWire, List.nil_append]
                              rw [hvalP x]
                              simp [hzPw, getWire]
                            _ =
                              circuitOutput s x :=
                              (houtK x).symm
                            _ = MOD 3 2 3 x :=
                              hcompS x
                        have hlen1 :
                            d1.length = j + 1 := by
                          unfold d1
                          exact
                            truncBiasGate_length
                              s
                              (by
                                rw [hlenS]
                                omega)
                              (xor sP sR)
                        exact
                          lower_r2_contra_of_len_le_three
                            hwf1 hcomp1
                            (by
                              rw [hlen1]
                              omega)
            · have hq4 :
                  posQ < 4 := by
                have hqLt :
                    posQ < 6 := by
                  rw [← hlenS]
                  unfold s restrictCircuit4
                  simp [dropCircuit4_length,
                    fixInput_length]
                  exact hQ.1
                omega
              by_cases hp4 : posP < 4
              · have hdegQ0 :
                    DegenAllX d0 posQ := by
                  unfold d0
                  exact
                    DegenAllX_truncBiasGate_lt
                      s hq4
                      (by
                        rw [hlenS]
                        omega)
                      sR
                      (Or.inl ⟨outQ, houtQ⟩)
                have hdegP0 :
                    DegenAllX d0 posP := by
                  unfold d0
                  exact
                    DegenAllX_truncBiasGate_lt
                      s hp4
                      (by
                        rw [hlenS]
                        omega)
                      sR hdegP
                obtain
                  ⟨d1, hwf1, hout1,
                    hlen1⟩ :=
                  eliminate2_allX_length
                    d0 hwf0
                    (p := posQ)
                    (q := posP)
                    (by
                      rw [hlen0]
                      omega)
                    (by
                      rw [hlen0]
                      omega)
                    hneQP
                    (by
                      rw [hlen0]
                      omega)
                    (by
                      rw [hlen0]
                      omega)
                    hdegQ0 hdegP0
                have hcomp1 :
                    ∀ x,
                      circuitOutput d1 x =
                        MOD 3 2 3 x := by
                  intro x
                  rw [hout1 x]
                  exact hcomp0 x
                exact
                  lower_r2_contra_of_len_le_three
                    hwf1 hcomp1
                    (by omega)
              · have hpEq : posP = 4 := by
                  have hpLt :
                      posP < 6 := by
                    rw [← hlenS]
                    unfold s restrictCircuit4
                    simp [dropCircuit4_length,
                      fixInput_length]
                    exact hP.1
                  omega
                subst posP
                rcases hdegP with
                  ⟨bP, hbP⟩ |
                    ⟨zP, sP, hzP, hzneP,
                      hvalP⟩
                · apply
                    mod3_r2_const_false
                      (xor bP sR)
                  intro x
                  calc
                    MOD 3 2 3 x =
                        circuitOutput s x :=
                      (hcompS x).symm
                    _ =
                        xor
                          (computedWireFrom
                            x [] s
                            (.gate 4)) sR :=
                      houtK x
                    _ = xor bP sR := by
                      simp only [computedWireFrom,
                        getWire, List.nil_append]
                      rw [hbP x]
                · cases hzPw : zP with
                  | const b =>
                      apply
                        mod3_r2_const_false
                          (xor
                            (xor b sP) sR)
                      intro x
                      calc
                        MOD 3 2 3 x =
                            circuitOutput s x :=
                          (hcompS x).symm
                        _ =
                            xor
                              (computedWireFrom
                                x [] s
                                (.gate 4)) sR :=
                          houtK x
                        _ =
                            xor
                              (xor b sP) sR := by
                          simp only [computedWireFrom,
                            getWire, List.nil_append]
                          rw [hvalP x]
                          simp [hzPw, getWire]
                  | inp j =>
                      apply
                        mod3_r2_proj_false
                          j (xor sP sR)
                      intro x
                      calc
                        MOD 3 2 3 x =
                            circuitOutput s x :=
                          (hcompS x).symm
                        _ =
                            xor
                              (computedWireFrom
                                x [] s
                                (.gate 4)) sR :=
                          houtK x
                        _ =
                            xor
                              (xor (x j) sP) sR := by
                          simp only [computedWireFrom,
                            getWire, List.nil_append]
                          rw [hvalP x]
                          simp [hzPw, getWire]
                        _ =
                            xor (x j)
                              (xor sP sR) := by
                          exact xor_assoc_bool
                            (x j) sP sR
                  | gate j =>
                      have hjLe :
                          j ≤ 4 :=
                        hzP j hzPw
                      have hjNe : j ≠ 4 := by
                        intro hj
                        apply hzneP
                        simp [hzPw, hj]
                      have hj : j < 4 := by omega
                      let d1 :=
                        truncBiasGate
                          s j (xor sP sR)
                      have hwf1 :=
                        WFFrom_truncBiasGate
                          s hwfS j
                          (xor sP sR)
                      have hcomp1 :
                          ∀ x,
                            circuitOutput d1 x =
                              MOD 3 2 3 x := by
                        intro x
                        unfold d1
                        rw [circuitOutput_truncBiasGate
                              s x
                              (by
                                rw [hlenS]
                                omega)
                              (xor sP sR)]
                        calc
                          xor
                              (computedWireFrom
                                x [] s
                                (.gate j))
                              (xor sP sR) =
                            xor
                              (xor
                                (computedWireFrom
                                  x [] s
                                  (.gate j)) sP)
                              sR := by
                            symm
                            exact xor_assoc_bool
                              (computedWireFrom
                                x [] s
                                (.gate j))
                              sP sR
                          _ =
                            xor
                              (computedWireFrom
                                x [] s
                                (.gate 4)) sR := by
                            simp only [computedWireFrom,
                getWire, List.nil_append]
                            rw [hvalP x]
                            simp [hzPw, getWire]
                          _ =
                            circuitOutput s x :=
                            (houtK x).symm
                          _ = MOD 3 2 3 x :=
                            hcompS x
                      have hlen1 :
                          d1.length = j + 1 := by
                        unfold d1
                        exact
                          truncBiasGate_length
                            s
                            (by
                              rw [hlenS]
                              omega)
                            (xor sP sR)
                      by_cases hj2 : j ≤ 2
                      · exact
                          lower_r2_contra_of_len_le_three
                            hwf1 hcomp1
                            (by
                              rw [hlen1]
                              omega)
                      · have hjEq : j = 3 := by omega
                        subst j
                        by_cases hq3 :
                            posQ = 3
                        · apply
                            mod3_r2_const_false
                              (xor
                                (xor outQ sP)
                                sR)
                          intro x
                          calc
                            MOD 3 2 3 x =
                                circuitOutput s x :=
                              (hcompS x).symm
                            _ =
                                xor
                                  (computedWireFrom
                                    x [] s
                                    (.gate 4)) sR :=
                              houtK x
                            _ =
                                xor
                                  (xor
                                    (computedWireFrom
                                      x [] s
                                      (.gate 3)) sP)
                                  sR := by
                              simp only [computedWireFrom,
                getWire, List.nil_append]
                              rw [hvalP x]
                              simp [hzPw, getWire]
                            _ =
                                xor
                                  (xor outQ sP)
                                  sR := by
                              simp only [computedWireFrom,
                getWire, List.nil_append]
                              rw [← hq3]
                              rw [houtQ x]
                        · have hq3lt :
                              posQ < 3 := by omega
                          have hdegQ1 :
                              DegenAllX d1 posQ := by
                            unfold d1
                            exact
                              DegenAllX_truncBiasGate_lt
                                s hq3lt
                                (by
                                  rw [hlenS]
                                  omega)
                                (xor sP sR)
                                (Or.inl
                                  ⟨outQ, houtQ⟩)
                          obtain
                            ⟨d2, hwf2, hout2,
                              hlen2⟩ :=
                            eliminate1_allX_length
                              d1 hwf1
                              (p := posQ)
                              (by
                                rw [hlen1]
                                omega)
                              (by
                                rw [hlen1]
                                omega)
                              hdegQ1
                          have hcomp2 :
                              ∀ x,
                                circuitOutput d2 x =
                                  MOD 3 2 3 x := by
                            intro x
                            rw [hout2 x]
                            exact hcomp1 x
                          exact
                            lower_r2_contra_of_len_le_three
                              hwf2 hcomp2
                              (by omega)

theorem canonical40_no_true_blocked_pair
    (c : Circuit)
    (hcan : Canonical40 c)
    {i posQ posP : Nat}
    (hi : i < 4)
    (hQ :
      BlockedDirectAndAt c i posQ true)
    (hP :
      IsDirectAndConsumerAt c i posP)
    (hneQP : posQ ≠ posP)
    {a b cc : Bool}
    (hQfn :
      (c.getD posQ GATE_DEFAULT).fn =
        GateFn.andLike a b cc) :
    False := by
  obtain ⟨posR, hRout, hRread⟩ :=
    canonical40_true_blocked_consumer_is_output
      c hcan hi hQ hP hneQP hQfn
  exact
    true_blocked_output_consumer_impossible
      c hcan hi hQ hP hneQP
      hRout hRread

end L4R3TrueBlockedOutput
