import KnuthConjecture.Small.L4InputANDXorConsumerProgress2
import KnuthConjecture.Small.L4R3Complete

set_option autoImplicit false
namespace L4InputANDXorConsumerForcedThird
open L4Canonical
open L4Structural
open L4SixGateActualSlack
open L4R3CascadeLength
open L4R3RestrictionBridge
open L4ActualGraphCounts
open L4R3Antichain
open L4InputANDXorConsumerProgress2
open L4GraphReducedMinimal
open R1Star

private theorem getD_read_to_get
    (c : Circuit) {q : Nat} (hq : q < c.length) {w : Wire}
    (hread :
      (c.getD q GATE_DEFAULT).lhs = w ∨
      (c.getD q GATE_DEFAULT).rhs = w) :
    (c.get ⟨q, hq⟩).lhs = w ∨
    (c.get ⟨q, hq⟩).rhs = w := by
  rw [L4ActualGraphCounts.getD_eq_get_of_lt c q hq GATE_DEFAULT] at hread
  exact hread

def probe4 (j : Nat) (bj t : Bool) : Nat → Bool :=
  fun k => if k = j then bj else t

theorem MOD40_probe_flip
    (j : Nat) (hj : j < 4) (t : Bool) :
    MOD 3 0 4 (probe4 j false t) ≠
      MOD 3 0 4 (probe4 j true t) := by
  cases j with
  | zero =>
      cases t <;>
        simp [probe4, MOD, popcountBelow, List.range_succ,
          List.countP_nil]
  | succ j =>
      cases j with
      | zero =>
          cases t <;>
            simp [probe4, MOD, popcountBelow, List.range_succ,
              List.countP_nil]
      | succ j =>
          cases j with
          | zero =>
              cases t <;>
                simp [probe4, MOD, popcountBelow, List.range_succ,
                  List.countP_nil]
          | succ j =>
              have hj0 : j = 0 := by omega
              subst j
              cases t <;>
                simp [probe4, MOD, popcountBelow, List.range_succ,
                  List.countP_nil]

theorem runCircuitAux_eq_of_only_reader_blocked_and
    (i j : Nat) (a b cc : Bool)
    (x y : Nat → Bool)
    (hagree : ∀ k, k ≠ j → x k = y k)
    (hxi : x i = a) (hyi : y i = a) :
    ∀ (c : Circuit) (prior : List Bool) (p : Nat),
      p < c.length →
      (c.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc →
      (c.getD p GATE_DEFAULT).lhs = .inp i →
      (c.getD p GATE_DEFAULT).rhs = .inp j →
      (∀ q, q < c.length → q ≠ p →
        refsInpB (c.getD q GATE_DEFAULT) j = false) →
      runCircuitAux x prior c = runCircuitAux y prior c := by
  intro c
  induction c with
  | nil =>
      intro prior p hp
      simp at hp
  | cons gd rest ih =>
      intro prior p hp hfn hL hR honly
      cases p with
      | zero =>
          have hfn0 : gd.fn = GateFn.andLike a b cc := by
            simpa using hfn
          have hL0 : gd.lhs = .inp i := by
            simpa using hL
          have hR0 : gd.rhs = .inp j := by
            simpa using hR
          have hv :
              evalGate gd.fn
                  (getWire x prior gd.lhs)
                  (getWire x prior gd.rhs) =
                evalGate gd.fn
                  (getWire y prior gd.lhs)
                  (getWire y prior gd.rhs) := by
            rw [hfn0, hL0, hR0]
            simp only [getWire]
            rw [hxi, hyi]
            cases a <;> cases b <;> cases cc <;>
              cases x j <;> cases y j <;> rfl
          have htail :
              ∀ q, q < rest.length →
                refsInpB (rest.getD q GATE_DEFAULT) j = false := by
            intro q hq
            have h := honly (q + 1) (by simp; omega) (by omega)
            simpa using h
          have hrunTail :=
            runCircuitAux_eq_of_no_input_refs
              j x y hagree rest
              (prior ++
                [evalGate gd.fn
                  (getWire x prior gd.lhs)
                  (getWire x prior gd.rhs)]) htail
          simp only [runCircuitAux]
          rw [hv]
          simpa [hv] using hrunTail
      | succ p =>
          have hhead : refsInpB gd j = false := by
            have h := honly 0 (by simp) (by omega)
            simpa using h
          have hl :
              getWire x prior gd.lhs = getWire y prior gd.lhs :=
            getWire_eq_of_agree_except j x y hagree prior gd.lhs
              (wire_ne_input_of_refsInpB_false_left gd j hhead)
          have hr :
              getWire x prior gd.rhs = getWire y prior gd.rhs :=
            getWire_eq_of_agree_except j x y hagree prior gd.rhs
              (wire_ne_input_of_refsInpB_false_right gd j hhead)
          let v :=
            evalGate gd.fn
              (getWire x prior gd.lhs)
              (getWire x prior gd.rhs)
          have hv :
              evalGate gd.fn
                  (getWire y prior gd.lhs)
                  (getWire y prior gd.rhs) = v := by
            simp [v, ← hl, ← hr]
          have hp' : p < rest.length := by
            simpa using hp
          have hfn' :
              (rest.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc := by
            simpa using hfn
          have hL' : (rest.getD p GATE_DEFAULT).lhs = .inp i := by
            simpa using hL
          have hR' : (rest.getD p GATE_DEFAULT).rhs = .inp j := by
            simpa using hR
          have honly' :
              ∀ q, q < rest.length → q ≠ p →
                refsInpB (rest.getD q GATE_DEFAULT) j = false := by
            intro q hq hqp
            have h := honly (q + 1) (by simp; omega) (by omega)
            simpa using h
          have htail :=
            ih (prior := prior ++ [v]) (p := p)
              hp' hfn' hL' hR' honly'
          simp [runCircuitAux, v, hv, htail]

private theorem only_reader_of_outDeg_one
    (c : Circuit) {j p : Nat}
    (hdeg : inpOutDeg c j = 1)
    (hp : p < c.length)
    (hpread :
      (c.getD p GATE_DEFAULT).lhs = .inp j ∨
      (c.getD p GATE_DEFAULT).rhs = .inp j) :
    ∀ q, q < c.length → q ≠ p →
      refsInpB (c.getD q GATE_DEFAULT) j = false := by
  intro q hq hqp
  cases h : refsInpB (c.getD q GATE_DEFAULT) j with
  | false => rfl
  | true =>
      have hqread :
          (c.getD q GATE_DEFAULT).lhs = .inp j ∨
          (c.getD q GATE_DEFAULT).rhs = .inp j := by
        simpa [refsInpB] using h
      have hEq :=
        inp_reader_unique_of_outDeg_one
          c j q p hdeg hq hp hqread hpread
      exact False.elim (hqp hEq)

/-- The RIGHT raw input of a direct two-input AND in a canonical MOD40
circuit cannot have out-degree one.  Fixing the left input to its AND
polarity would make the whole circuit independent of the right input,
contradicting `MOD40_probe_flip`. -/
theorem canonical40_direct_and_right_degree_two
    (c : Circuit) (hcan : Canonical40 c)
    {p i j : Nat} {a b cc : Bool}
    (hp : p < c.length)
    (_hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hL : (c.getD p GATE_DEFAULT).lhs = .inp i)
    (hR : (c.getD p GATE_DEFAULT).rhs = .inp j) :
    inpOutDeg c j = 2 := by
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have hpos : 0 < inpOutDeg c j := hred.inputs_live j hj
  have hle : inpOutDeg c j ≤ 2 :=
    canonical40_inputOutDeg_le_two c hcan hj
  by_cases htwo : inpOutDeg c j = 2
  · exact htwo
  · have hone : inpOutDeg c j = 1 := by omega
    have hno :=
      only_reader_of_outDeg_one c hone hp (Or.inr hR)
    let x := probe4 j false a
    let y := probe4 j true a
    have hagree : ∀ k, k ≠ j → x k = y k := by
      intro k hkj
      simp [x, y, probe4, hkj]
    have hxi : x i = a := by
      simp [x, probe4, hij]
    have hyi : y i = a := by
      simp [y, probe4, hij]
    have hrun :=
      runCircuitAux_eq_of_only_reader_blocked_and
        i j a b cc x y hagree hxi hyi
        c [] p hp hfn hL hR hno
    have hout : circuitOutput c x = circuitOutput c y := by
      unfold circuitOutput
      rw [hrun]
    have hneq := MOD40_probe_flip j hj a
    apply False.elim
    apply hneq
    calc
      MOD 3 0 4 x = circuitOutput c x := (hcan.1.2.1 x).symm
      _ = circuitOutput c y := hout
      _ = MOD 3 0 4 y := hcan.1.2.1 y

/-- Symmetric evaluator lemma: now the LEFT raw input is the varying
coordinate and the RIGHT raw input is fixed to its blocking polarity. -/
theorem runCircuitAux_eq_of_only_reader_blocked_and_left
    (i j : Nat) (a b cc : Bool)
    (x y : Nat → Bool)
    (hagree : ∀ k, k ≠ i → x k = y k)
    (hxj : x j = b) (hyj : y j = b) :
    ∀ (c : Circuit) (prior : List Bool) (p : Nat),
      p < c.length →
      (c.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc →
      (c.getD p GATE_DEFAULT).lhs = .inp i →
      (c.getD p GATE_DEFAULT).rhs = .inp j →
      (∀ q, q < c.length → q ≠ p →
        refsInpB (c.getD q GATE_DEFAULT) i = false) →
      runCircuitAux x prior c = runCircuitAux y prior c := by
  intro c
  induction c with
  | nil =>
      intro prior p hp
      simp at hp
  | cons gd rest ih =>
      intro prior p hp hfn hL hR honly
      cases p with
      | zero =>
          have hfn0 : gd.fn = GateFn.andLike a b cc := by
            simpa using hfn
          have hL0 : gd.lhs = .inp i := by
            simpa using hL
          have hR0 : gd.rhs = .inp j := by
            simpa using hR
          have hv :
              evalGate gd.fn
                  (getWire x prior gd.lhs)
                  (getWire x prior gd.rhs) =
                evalGate gd.fn
                  (getWire y prior gd.lhs)
                  (getWire y prior gd.rhs) := by
            rw [hfn0, hL0, hR0]
            simp only [getWire]
            rw [hxj, hyj]
            cases a <;> cases b <;> cases cc <;>
              cases x i <;> cases y i <;> rfl
          have htail :
              ∀ q, q < rest.length →
                refsInpB (rest.getD q GATE_DEFAULT) i = false := by
            intro q hq
            have h := honly (q + 1) (by simp; omega) (by omega)
            simpa using h
          have hrunTail :=
            runCircuitAux_eq_of_no_input_refs
              i x y hagree rest
              (prior ++
                [evalGate gd.fn
                  (getWire x prior gd.lhs)
                  (getWire x prior gd.rhs)]) htail
          simp only [runCircuitAux]
          rw [hv]
          simpa [hv] using hrunTail
      | succ p =>
          have hhead : refsInpB gd i = false := by
            have h := honly 0 (by simp) (by omega)
            simpa using h
          have hl :
              getWire x prior gd.lhs = getWire y prior gd.lhs :=
            getWire_eq_of_agree_except i x y hagree prior gd.lhs
              (wire_ne_input_of_refsInpB_false_left gd i hhead)
          have hr :
              getWire x prior gd.rhs = getWire y prior gd.rhs :=
            getWire_eq_of_agree_except i x y hagree prior gd.rhs
              (wire_ne_input_of_refsInpB_false_right gd i hhead)
          let v :=
            evalGate gd.fn
              (getWire x prior gd.lhs)
              (getWire x prior gd.rhs)
          have hv :
              evalGate gd.fn
                  (getWire y prior gd.lhs)
                  (getWire y prior gd.rhs) = v := by
            simp [v, ← hl, ← hr]
          have hp' : p < rest.length := by
            simpa using hp
          have hfn' :
              (rest.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc := by
            simpa using hfn
          have hL' : (rest.getD p GATE_DEFAULT).lhs = .inp i := by
            simpa using hL
          have hR' : (rest.getD p GATE_DEFAULT).rhs = .inp j := by
            simpa using hR
          have honly' :
              ∀ q, q < rest.length → q ≠ p →
                refsInpB (rest.getD q GATE_DEFAULT) i = false := by
            intro q hq hqp
            have h := honly (q + 1) (by simp; omega) (by omega)
            simpa using h
          have htail :=
            ih (prior := prior ++ [v]) (p := p)
              hp' hfn' hL' hR' honly'
          simp [runCircuitAux, v, hv, htail]

/-- Symmetric left-input version. -/
theorem canonical40_direct_and_left_degree_two
    (c : Circuit) (hcan : Canonical40 c)
    {p i j : Nat} {a b cc : Bool}
    (hp : p < c.length)
    (hi : i < 4) (_hj : j < 4) (hij : i ≠ j)
    (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hL : (c.getD p GATE_DEFAULT).lhs = .inp i)
    (hR : (c.getD p GATE_DEFAULT).rhs = .inp j) :
    inpOutDeg c i = 2 := by
  have hred : L4ActualGraphCounts.GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have hpos : 0 < inpOutDeg c i := hred.inputs_live i hi
  have hle : inpOutDeg c i ≤ 2 :=
    canonical40_inputOutDeg_le_two c hcan hi
  by_cases htwo : inpOutDeg c i = 2
  · exact htwo
  · have hone : inpOutDeg c i = 1 := by omega
    have hno :=
      only_reader_of_outDeg_one c hone hp (Or.inl hL)
    let x := probe4 i false b
    let y := probe4 i true b
    have hagree : ∀ k, k ≠ i → x k = y k := by
      intro k hki
      simp [x, y, probe4, hki]
    have hji : j ≠ i := by
      intro h
      exact hij h.symm
    have hxj : x j = b := by
      simp [x, probe4, hji]
    have hyj : y j = b := by
      simp [y, probe4, hji]
    have hrun :=
      runCircuitAux_eq_of_only_reader_blocked_and_left
        i j a b cc x y hagree hxj hyj
        c [] p hp hfn hL hR hno
    have hout : circuitOutput c x = circuitOutput c y := by
      unfold circuitOutput
      rw [hrun]
    have hneq := MOD40_probe_flip i hi b
    apply False.elim
    apply hneq
    calc
      MOD 3 0 4 x = circuitOutput c x := (hcan.1.2.1 x).symm
      _ = circuitOutput c y := hout
      _ = MOD 3 0 4 y := hcan.1.2.1 y

private theorem input_reader_mem
    (c : Circuit) {q i : Nat}
    (hq : q < c.length)
    (hread :
      (c.getD q GATE_DEFAULT).lhs = .inp i ∨
      (c.getD q GATE_DEFAULT).rhs = .inp i) :
    q ∈ L4FormulaUnrollBridge.readersOfWire c (.inp i) := by
  unfold L4FormulaUnrollBridge.readersOfWire
  apply List.mem_filter.2
  constructor
  · exact List.mem_range.2 hq
  · rcases hread with hL | hR
    · unfold L4ActualGraphCounts.refsWireB
      rw [hL]
      simp
    · unfold L4ActualGraphCounts.refsWireB
      rw [hR]
      simp

private theorem readers_nodup
    (c : Circuit) (w : Wire) :
    (L4FormulaUnrollBridge.readersOfWire c w).Nodup := by
  unfold L4FormulaUnrollBridge.readersOfWire
  exact (List.nodup_range).filter _

private theorem exists_other_of_nodup_length_two
    {α : Type} {xs : List α} {a : α}
    (hnd : xs.Nodup)
    (hlen : xs.length = 2)
    (ha : a ∈ xs) :
    ∃ b : α, b ∈ xs ∧ b ≠ a := by
  cases xs with
  | nil => simp at hlen
  | cons u us =>
      cases us with
      | nil => simp at hlen
      | cons v vs =>
          cases vs with
          | nil =>
              have huv : u ≠ v := by
                simpa using hnd
              have ha' : a = u ∨ a = v := by
                simpa using ha
              rcases ha' with hau | hav
              · refine ⟨v, by simp, ?_⟩
                intro hva
                exact huv (hau.symm.trans hva.symm)
              · refine ⟨u, by simp, ?_⟩
                intro hua
                exact huv (hua.trans hav)
          | cons z zs => simp at hlen

/-- An input of degree two with a named reader has a second, distinct
reader. -/
theorem second_input_reader_of_degree_two
    (c : Circuit) {i p : Nat}
    (hdeg : inpOutDeg c i = 2)
    (hp : p < c.length)
    (hpread :
      (c.getD p GATE_DEFAULT).lhs = .inp i ∨
      (c.getD p GATE_DEFAULT).rhs = .inp i) :
    ∃ r : Nat,
      r < c.length ∧ r ≠ p ∧
      ((c.getD r GATE_DEFAULT).lhs = .inp i ∨
       (c.getD r GATE_DEFAULT).rhs = .inp i) := by
  let rs := L4FormulaUnrollBridge.readersOfWire c (.inp i)
  have hlen : rs.length = 2 := by
    dsimp [rs]
    rw [L4FormulaUnrollBridge.readers_input_length_eq_outDeg, hdeg]
  have hpMem : p ∈ rs := by
    dsimp [rs]
    exact input_reader_mem c hp hpread
  have hnd : rs.Nodup := by
    dsimp [rs]
    exact readers_nodup c (.inp i)
  obtain ⟨r, hrMem, hrp⟩ :=
    exists_other_of_nodup_length_two hnd hlen hpMem
  have hrData :
      r < c.length ∧
        refsWireB (c.getD r GATE_DEFAULT) (.inp i) = true := by
    simpa [rs, L4FormulaUnrollBridge.readersOfWire] using hrMem
  have hrRead :
      (c.getD r GATE_DEFAULT).lhs = .inp i ∨
      (c.getD r GATE_DEFAULT).rhs = .inp i := by
    simpa [refsWireB] using hrData.2
  exact ⟨r, hrData.1, hrp, hrRead⟩

private theorem direct_and_position_mem
    (c : Circuit) {i p : Nat}
    (hp : p < c.length)
    {a b cc : Bool}
    (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hread :
      (c.getD p GATE_DEFAULT).lhs = .inp i ∨
      (c.getD p GATE_DEFAULT).rhs = .inp i) :
    p ∈ (List.range c.length).filter
      (fun k =>
        L4Parity.isAndGateB (c.getD k GATE_DEFAULT) &&
          L4Parity.gateReadsInputB (c.getD k GATE_DEFAULT) i) := by
  apply List.mem_filter.2
  constructor
  · exact List.mem_range.2 hp
  · rw [Bool.and_eq_true]
    constructor
    · unfold L4Parity.isAndGateB
      rw [hfn]
    · rw [L4SixGateActualSlack.gateReadsInputB_eq_refsInpB]
      exact R1Star.refsInpB_true_of_reads _ _ hread

/-- Since the canonical R3 theorem permits at most one direct AND consumer
per primary input, every second reader of an input already read by the
input-AND is necessarily xorLike. -/
theorem second_reader_is_xor
    (c : Circuit) (hcan : Canonical40 c)
    {i p r : Nat}
    (hi : i < 4)
    (hp : p < c.length) (hr : r < c.length)
    (hrp : r ≠ p)
    {a b cc : Bool}
    (hpfn : (c.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hpread :
      (c.getD p GATE_DEFAULT).lhs = .inp i ∨
      (c.getD p GATE_DEFAULT).rhs = .inp i)
    (hrread :
      (c.getD r GATE_DEFAULT).lhs = .inp i ∨
      (c.getD r GATE_DEFAULT).rhs = .inp i) :
    ∃ bias : Bool,
      (c.getD r GATE_DEFAULT).fn = GateFn.xorLike bias := by
  cases hrf : (c.getD r GATE_DEFAULT).fn with
  | xorLike bias =>
      exact ⟨bias, rfl⟩
  | andLike ar br cr =>
      have hpMem :=
        direct_and_position_mem c hp hpfn hpread
      have hrMem :=
        direct_and_position_mem c hr hrf hrread
      have htwo : 2 ≤ L4Parity.directAndConsumerCount c i := by
        unfold L4Parity.directAndConsumerCount
        exact L4R1Counting.list_length_ge_two_of_mem_ne
          hpMem hrMem (by exact fun h => hrp h.symm)
      exact False.elim
        ((L4R3Complete.no_two_direct_and_consumers_Canonical40
          c hcan hi) htwo)

/-- Shared core for both blocking phases: once the third distinct direct
reader is internal, fixing `t` to `blk` and eliminating the resulting
three degenerate gates (`p`, `r`, `q`) always produces a well-formed
three-gate circuit agreeing with the `blk`-restriction of `c`.  The two
phases only disagree on what that restriction computes. -/
private theorem forced_third_internal_gives_d
    (c : Circuit) (hcan : Canonical40 c)
    {t p q r : Nat} (blk : Bool)
    (hblock : BlockedDirectAndAt c t p blk)
    (hpq : p < q)
    (hq : q < c.length)
    (hreadQ : ReadsGateAt c q p)
    (hr : r < c.length)
    (hrp : r ≠ p) (hrq : r ≠ q)
    (hpInternal : p + 1 < c.length)
    (hqInternal : q + 1 < c.length)
    (hrInternal : r + 1 < c.length)
    (hreadR :
      (c.getD r GATE_DEFAULT).lhs = .inp t ∨
      (c.getD r GATE_DEFAULT).rhs = .inp t) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x = circuitOutput (restrictCircuit4 t blk c) x) ∧
      d.length = 3 := by
  let fixed := fixInput t blk c
  have hwfFixed : WFFrom 0 fixed :=
    WFFrom_fixInput 0 t blk c hcan.1.1
  have hlenFixed : fixed.length = c.length :=
    fixInput_length t blk c
  obtain ⟨out, hout⟩ :=
    blockedDirectAnd_constant_after_fix c hcan.1.1 hblock
  have hdegP : DegenAllX fixed p := Or.inl ⟨out, hout⟩
  have hqFixed : q < fixed.length := by
    simpa [hlenFixed] using hq
  have hreadQFixed : ReadsGateAt fixed q p :=
    fixInput_preserves_gate_read c t blk hq hreadQ
  have hdegQ : DegenAllX fixed q :=
    cascade_degenAllX fixed hwfFixed p out hout
      q hqFixed (by
        unfold ReadsGateAt at hreadQFixed
        exact getD_read_to_get fixed hqFixed hreadQFixed)
  have hrFixed : r < fixed.length := by
    simpa [hlenFixed] using hr
  have hreadRGet :
      (c.get ⟨r, hr⟩).lhs = .inp t ∨
      (c.get ⟨r, hr⟩).rhs = .inp t :=
    getD_read_to_get c hr hreadR
  have hdegR : DegenAllX fixed r :=
    fixInput_degenAllX t blk c hcan.1.1 r hr hreadRGet
  have hpFixed : p < fixed.length := by
    rw [hlenFixed]
    omega
  obtain ⟨e, heWF, heOut, heLen⟩ :=
    eliminate3_allX_length
      fixed hwfFixed p r q hpq
      hpFixed hrFixed hqFixed
      (by exact fun h => hrp h.symm) hrq
      (by simpa [hlenFixed] using hpInternal)
      (by simpa [hlenFixed] using hrInternal)
      (by simpa [hlenFixed] using hqInternal)
      hdegP hdegR hdegQ
  let d := dropCircuit4 t e
  have hdWF : WFFrom 0 d :=
    WFFrom_dropCircuit4 0 t e heWF
  have heLen3 : e.length = 3 := by
    rw [hlenFixed, hcan.1.2.2] at heLen
    omega
  have hdLen : d.length = 3 := by
    simpa [d, dropCircuit4_length] using heLen3
  refine ⟨d, hdWF, ?_, hdLen⟩
  intro x
  calc
    circuitOutput d x =
        circuitOutput e (fun k => x (dropMap4 t k)) :=
      circuitOutput_dropCircuit4 t e x
    _ = circuitOutput fixed (fun k => x (dropMap4 t k)) :=
      heOut _
    _ = circuitOutput (restrictCircuit4 t blk c) x := by
      exact (circuitOutput_dropCircuit4 t (fixInput t blk c) x).symm

/-- The same structural triple at the TRUE blocking phase is impossible:
it would give a three-gate circuit for `MOD 3 2 3`, whose certified lower
bound is four.  Again `r` may lie on either side of `q`. -/
theorem true_blocked_three_distinct_internal_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {t p q r : Nat}
    (ht : t < 4)
    (hblock : BlockedDirectAndAt c t p true)
    (hpq : p < q)
    (hq : q < c.length)
    (hreadQ : ReadsGateAt c q p)
    (hr : r < c.length)
    (hrp : r ≠ p) (hrq : r ≠ q)
    (hpInternal : p + 1 < c.length)
    (hqInternal : q + 1 < c.length)
    (hrInternal : r + 1 < c.length)
    (hreadR :
      (c.getD r GATE_DEFAULT).lhs = .inp t ∨
      (c.getD r GATE_DEFAULT).rhs = .inp t) :
    False := by
  obtain ⟨d, hdWF, hdEq, hdLen⟩ :=
    forced_third_internal_gives_d c hcan true hblock hpq hq hreadQ
      hr hrp hrq hpInternal hqInternal hrInternal hreadR
  have hdComp : ∀ x : Nat → Bool, circuitOutput d x = MOD 3 2 3 x := by
    intro x
    rw [hdEq]
    exact restrictCircuit4_true_computes_r2 c hcan.1.2.1 ht x
  have hfour : 4 ≤ d.length := L3StructuralLower.lower_r2_wf hdWF hdComp
  omega

end L4InputANDXorConsumerForcedThird
