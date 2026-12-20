import KnuthConjecture.Small.L4R4OtherOperandEnabling
import KnuthConjecture.Small.L4R4SecondReaderXorFrontier

set_option autoImplicit false
namespace L4R4SecondReaderAND
open L4Canonical
open L4Parity
open L4R3Antichain
open L4R3ReplaceGateAt
open L4FormulaUnrollBridge
open L4ActualGraphCounts
open L4R4TwoLeafFirstRootEscape

private theorem xorRootCancel (rootBias readerBias x w : Bool) :
    evalGate (.xorLike readerBias) x
      (evalGate (.xorLike rootBias) x w) =
    evalGate (.xorLike readerBias) w rootBias := by
  simp [evalGate, Bool.xor_comm, Bool.xor_left_comm]

private theorem xorGateSymm (bias x y : Bool) :
    evalGate (.xorLike bias) x y =
    evalGate (.xorLike bias) y x := by
  simp [evalGate, Bool.xor_comm]

private theorem Acount_replaceGateAt_same_fn
    (c : Circuit) {k : Nat} (hk : k < c.length)
    (gd' : GateDef)
    (hfn : gd'.fn = (c.getD k GATE_DEFAULT).fn) :
    Acount (L4R3ReplaceGateAt.replaceGateAt k gd' c) = Acount c := by
  induction c generalizing k with
  | nil => simp at hk
  | cons gd rest ih =>
      cases k with
      | zero =>
          have hfn0 : gd'.fn = gd.fn := by simpa using hfn
          cases hgd : gd.fn with
          | xorLike b =>
              simp [L4R3ReplaceGateAt.replaceGateAt, Acount, hfn0, hgd]
          | andLike a b cc =>
              simp [L4R3ReplaceGateAt.replaceGateAt, Acount, hfn0, hgd]
      | succ k =>
          have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
          have hfn' : gd'.fn = (rest.getD k GATE_DEFAULT).fn := by
            simpa using hfn
          have hrec :
              Acount (L4R3ReplaceGateAt.replaceGateAt k gd' rest) =
                Acount rest := ih hk' hfn'
          cases hgd : gd.fn with
          | xorLike b =>
              simpa [L4R3ReplaceGateAt.replaceGateAt, Acount,
                List.filter_cons, hgd] using hrec
          | andLike a b cc =>
              simpa [L4R3ReplaceGateAt.replaceGateAt, Acount,
                List.filter_cons, hgd] using congrArg Nat.succ hrec

private theorem xor_replaceAt_getD_self
    (c : Circuit) {k : Nat} (hk : k < c.length)
    (gd' : GateDef) :
    (L4R3ReplaceGateAt.replaceGateAt k gd' c).getD k GATE_DEFAULT = gd' := by
  induction c generalizing k with
  | nil => simp at hk
  | cons gd rest ih =>
      cases k with
      | zero => rfl
      | succ k =>
          have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
          simpa [L4R3ReplaceGateAt.replaceGateAt] using ih hk'

private theorem canonical40_no_unary_primary_xor_gate
    (c : Circuit) (hcan : Canonical40 c)
    {s w : Nat} {readerBias rootBias : Bool}
    (hs : s < c.length)
    (hsFn : (c.getD s GATE_DEFAULT).fn = .xorLike readerBias)
    (hsUnary : ∀ x : Nat → Bool,
      evalGate (c.getD s GATE_DEFAULT).fn
        (computedWireFrom x [] c (c.getD s GATE_DEFAULT).lhs)
        (computedWireFrom x [] c (c.getD s GATE_DEFAULT).rhs) =
      evalGate (.xorLike readerBias) (x w) rootBias) : False := by
  let gd' : GateDef := ⟨.xorLike readerBias, .inp w, .const rootBias⟩
  let d : Circuit := L4R3ReplaceGateAt.replaceGateAt s gd' c
  have hnewL : wireRefOk s gd'.lhs := by simp [gd', wireRefOk]
  have hnewR : wireRefOk s gd'.rhs := by simp [gd', wireRefOk]
  have hlocal : ∀ x : Nat → Bool,
      evalGate gd'.fn
        (computedWireFrom x [] c gd'.lhs)
        (computedWireFrom x [] c gd'.rhs) =
      evalGate (c.getD s GATE_DEFAULT).fn
        (computedWireFrom x [] c (c.getD s GATE_DEFAULT).lhs)
        (computedWireFrom x [] c (c.getD s GATE_DEFAULT).rhs) := by
    intro x
    simpa [gd', computedWireFrom, getWire] using (hsUnary x).symm
  have hdWF : WFFrom 0 d :=
    L4R3ReplaceGateAt.WF_replaceGateAt c hcan.1.1 s gd' hnewL hnewR
  have hdLen : d.length = 6 := by
    dsimp [d]
    rw [L4R3ReplaceGateAt.replaceGateAt_length]
    exact hcan.1.2.2
  have hdOut : ∀ x : Nat → Bool,
      circuitOutput d x = MOD 3 0 4 x := by
    intro x
    calc
      circuitOutput d x = circuitOutput c x :=
        L4R3ReplaceGateAt.circuitOutput_replaceGateAt
          c hcan.1.1 s hs gd' hnewL hnewR hlocal x
      _ = MOD 3 0 4 x := hcan.1.2.1 x
  have hdA : Acount d = Acount c :=
    Acount_replaceGateAt_same_fn c hs gd' (by simpa [gd'] using hsFn.symm)
  have hdCan : Canonical40 d := by
    refine ⟨⟨hdWF, hdOut, hdLen⟩, ?_⟩
    intro e he
    rw [hdA]
    exact hcan.2 e he
  have hdRed : L4ActualGraphCounts.GraphReduced 4 d :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) d hdCan.1
  have hsD : s < d.length := by
    dsimp [d]
    rw [L4R3ReplaceGateAt.replaceGateAt_length]
    exact hs
  have hsrcR : L4FormulaUnrollBridge.Source4Before s
      (d.getD s GATE_DEFAULT).rhs :=
    (L4FormulaUnrollBridge.graphReduced4_sources_valid_distinct
      d hdWF hdRed hsD).2.1
  have hnewGet : d.getD s GATE_DEFAULT = gd' := by
    dsimp [d]
    exact xor_replaceAt_getD_self c hs gd'
  rw [hnewGet] at hsrcR
  change L4FormulaUnrollBridge.Source4Before s (.const rootBias) at hsrcR
  cases hsrcR

/-- Actual second-reader cancellation.  Replacing this XOR by a unary XOR
with a constant preserves the circuit function and AND count, but violates
the source restrictions of a canonical graph-reduced MOD circuit. -/
theorem positive_root_xor_second_reader_root_source_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {root i j u s : Nat} {rootBias readerBias : Bool}
    (hroot : root + 1 < c.length)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike rootBias)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = .inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = .inp j)
    (huLeaf : u = i ∨ u = j)
    (hs : s < c.length)
    (hsFn : (c.getD s GATE_DEFAULT).fn = .xorLike readerBias)
    (hsShape :
      ((c.getD s GATE_DEFAULT).lhs = .inp u ∧
       (c.getD s GATE_DEFAULT).rhs = .gate root) ∨
      ((c.getD s GATE_DEFAULT).rhs = .inp u ∧
       (c.getD s GATE_DEFAULT).lhs = .gate root)) : False := by
  rcases huLeaf with hui | huj
  · have hrootSem : ∀ x : Nat → Bool,
        computedWireFrom x [] c (.gate root) =
          evalGate (.xorLike rootBias) (x u) (x j) := by
      intro x
      have heval := computedWireFrom_gate_eval c hcan.1.1 x
        (p := root) (by omega)
      rw [hrootFn, hrootL, hrootR] at heval
      simpa [computedWireFrom, getWire, hui] using heval
    have hsem : ∀ x : Nat → Bool,
        evalGate (c.getD s GATE_DEFAULT).fn
          (computedWireFrom x [] c (c.getD s GATE_DEFAULT).lhs)
          (computedWireFrom x [] c (c.getD s GATE_DEFAULT).rhs) =
        evalGate (.xorLike readerBias) (x j) rootBias := by
      intro x
      rcases hsShape with ⟨hl, hr⟩ | ⟨hr, hl⟩
      · rw [hsFn, hl, hr, hrootSem x]
        simpa [computedWireFrom, getWire] using
          xorRootCancel rootBias readerBias (x u) (x j)
      · rw [hsFn, hl, hr, hrootSem x]
        simpa [computedWireFrom, getWire] using
          (xorGateSymm readerBias
             (evalGate (.xorLike rootBias) (x u) (x j)) (x u)).trans
            (xorRootCancel rootBias readerBias (x u) (x j))
    exact canonical40_no_unary_primary_xor_gate c hcan hs hsFn hsem
  · have hrootSem : ∀ x : Nat → Bool,
        computedWireFrom x [] c (.gate root) =
          evalGate (.xorLike rootBias) (x u) (x i) := by
      intro x
      have heval := computedWireFrom_gate_eval c hcan.1.1 x
        (p := root) (by omega)
      rw [hrootFn, hrootL, hrootR] at heval
      calc
        computedWireFrom x [] c (.gate root) =
            evalGate (.xorLike rootBias) (x i) (x j) := by
              simpa [computedWireFrom, getWire] using heval
        _ = evalGate (.xorLike rootBias) (x u) (x i) := by
              simpa [huj] using xorGateSymm rootBias (x i) (x j)
    have hsem : ∀ x : Nat → Bool,
        evalGate (c.getD s GATE_DEFAULT).fn
          (computedWireFrom x [] c (c.getD s GATE_DEFAULT).lhs)
          (computedWireFrom x [] c (c.getD s GATE_DEFAULT).rhs) =
        evalGate (.xorLike readerBias) (x i) rootBias := by
      intro x
      rcases hsShape with ⟨hl, hr⟩ | ⟨hr, hl⟩
      · rw [hsFn, hl, hr, hrootSem x]
        simpa [computedWireFrom, getWire] using
          xorRootCancel rootBias readerBias (x u) (x i)
      · rw [hsFn, hl, hr, hrootSem x]
        simpa [computedWireFrom, getWire] using
          (xorGateSymm readerBias
             (evalGate (.xorLike rootBias) (x u) (x i)) (x u)).trans
            (xorRootCancel rootBias readerBias (x u) (x i))
    exact canonical40_no_unary_primary_xor_gate c hcan hs hsFn hsem

private theorem raw_gate_zero_is_xor
    (c : Circuit) (hnoAnd : NoInputAND c)
    {k v : Nat}
    (hzero : 0 < c.length)
    (hshape :
      ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp k ∧
       (c.getD 0 GATE_DEFAULT).rhs = Wire.inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = Wire.inp k)) :
    ∃ b0 : Bool,
      (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike b0 := by
  have hno0 := L4R4ConeANDSemanticEscape.no_input_and_at c hnoAnd 0 hzero
  cases hfn0 : (c.getD 0 GATE_DEFAULT).fn with
  | xorLike b0 => exact ⟨b0, rfl⟩
  | andLike a b cc =>
      have hbad : isInputANDGateB (c.getD 0 GATE_DEFAULT) = true := by
        unfold isInputANDGateB
        rw [hfn0]
        rcases hshape with h | h
        · rw [h.1, h.2]
        · rw [h.1, h.2]
      rw [hbad] at hno0
      cases hno0

/-- Four pairwise distinct named XOR positions exceed the canonical six-gate
XOR budget. The argument counts positions in the existing `xorPositions`
list and makes no assumption about their order. -/
theorem canonical40_no_four_distinct_named_XORs
    (c : Circuit) (hcan : Canonical40 c)
    {a b d e : Nat} {ba bb bd be : Bool}
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (ha : a < c.length) (hb : b < c.length)
    (hd : d < c.length) (he : e < c.length)
    (hfa : (c.getD a GATE_DEFAULT).fn = GateFn.xorLike ba)
    (hfb : (c.getD b GATE_DEFAULT).fn = GateFn.xorLike bb)
    (hfd : (c.getD d GATE_DEFAULT).fn = GateFn.xorLike bd)
    (hfe : (c.getD e GATE_DEFAULT).fn = GateFn.xorLike be) : False := by
  have haMem := L4R9ListCore.mem_xorPositions c ha hfa
  have hbMem := L4R9ListCore.mem_xorPositions c hb hfb
  have hdMem := L4R9ListCore.mem_xorPositions c hd hfd
  have heMem := L4R9ListCore.mem_xorPositions c he hfe
  have hdistinct : ([a, b, d, e] : List Nat).Nodup := by
    simp [List.nodup_cons, hab, had, hae, hbd, hbe, hde]
  have hsubset : ∀ p, p ∈ ([a, b, d, e] : List Nat) →
      p ∈ L4R9ListCore.xorPositions c := by
    intro p hp
    have hp' : p = a ∨ p = b ∨ p = d ∨ p = e := by
      simpa using hp
    rcases hp' with h | h | h | h
    · subst p
      exact haMem
    · subst p
      exact hbMem
    · subst p
      exact hdMem
    · subst p
      exact heMem
  have hfour : 4 ≤ (L4R9ListCore.xorPositions c).length :=
    L4R9ListCore.nodup_subset_length_le
      ([a, b, d, e] : List Nat)
      (L4R9ListCore.xorPositions c) hdistinct hsubset
  have hcount : 4 ≤ Xcount c := by
    simpa only [L4R9ListCore.xorPositions_length] using hfour
  have hbound : Xcount c ≤ 3 :=
    L4Canonical.sixGate_Xcount_le_three hcan.1
  omega

/-- In the nonzero-reader `BX=1` branch, its actual earlier gate source
is either gate zero or an AND gate. The retained branching root is excluded
by cancellation; the three named XORs saturate the canonical XOR budget. -/
theorem positive_root_xor_second_reader_nonzero_source_zero_or_and
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c)
    {root i j u s : Nat} {bias sBias : Bool}
    (hroot : root + 1 < c.length) (hrootPos : 0 < root)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hfirst : ∀ k : Nat, ∀ a : Bool, k < root →
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
      gateOutDeg c k = 1)
    (hij : i ≠ j) (hi : i < 4) (hj : j < 4)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = Wire.inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = Wire.inp j)
    (hu : u < 4) (huLeaf : u = i ∨ u = j)
    (huDeg : inpOutDeg c u = 2)
    (hs : s < c.length) (hsNeRoot : s ≠ root) (hsNeZero : s ≠ 0)
    (hsReadsU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u)
    (hsFn : (c.getD s GATE_DEFAULT).fn = GateFn.xorLike sBias) :
    ∃ g : Nat, g < s ∧
      (((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∧
        (c.getD s GATE_DEFAULT).rhs = Wire.gate g) ∨
       ((c.getD s GATE_DEFAULT).rhs = Wire.inp u ∧
        (c.getD s GATE_DEFAULT).lhs = Wire.gate g)) ∧
      (g = 0 ∨
       ∃ a b cc : Bool,
        (c.getD g GATE_DEFAULT).fn = GateFn.andLike a b cc) := by
  obtain ⟨g, hgs, hsource⟩ :=
    positive_root_xor_second_reader_nonzero_has_gate_source
      c hcan hnoAnd hroot hrootPos hrootFn hrootDeg hfirst
      hij hi hj hrootL hrootR hu huLeaf huDeg
      hs hsNeRoot hsNeZero hsReadsU hsFn
  have hsplit :=
    positive_root_xor_second_reader_BX_one_gate0_bad_input_dichotomy
      c hcan hroot hrootPos hrootFn hrootDeg hfirst hij hi hj
      hrootL hrootR hu huLeaf huDeg hs hsNeRoot hsReadsU hsFn
  have hzeroShape :
      ∃ k v : Nat,
        ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp k ∧
         (c.getD 0 GATE_DEFAULT).rhs = Wire.inp v) ∨
        ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp v ∧
         (c.getD 0 GATE_DEFAULT).rhs = Wire.inp k) := by
    rcases hsplit with hzero | hexternal
    · exact False.elim (hsNeZero hzero.1)
    · rcases hexternal with ⟨k, v, _, _, _, _, _, _, _, _, _, _, _, hshape⟩
      exact ⟨k, v, hshape⟩
  obtain ⟨k, v, hzeroShape⟩ := hzeroShape
  obtain ⟨zeroBias, hzeroFn⟩ :=
    raw_gate_zero_is_xor c hnoAnd (by omega) hzeroShape
  by_cases hg0 : g = 0
  · exact ⟨g, hgs, hsource, Or.inl hg0⟩
  by_cases hgr : g = root
  · rcases hsource with h | h
    · exact False.elim
        (positive_root_xor_second_reader_root_source_impossible
          c hcan hroot hrootFn hrootL hrootR huLeaf hs hsFn
          (Or.inl ⟨h.1, h.2.trans (congrArg Wire.gate hgr)⟩))
    · exact False.elim
        (positive_root_xor_second_reader_root_source_impossible
          c hcan hroot hrootFn hrootL hrootR huLeaf hs hsFn
          (Or.inr ⟨h.1, h.2.trans (congrArg Wire.gate hgr)⟩))
  cases hgf : (c.getD g GATE_DEFAULT).fn with
  | andLike a b cc => exact ⟨g, hgs, hsource, Or.inr ⟨a, b, cc, hgf⟩⟩
  | xorLike b =>
      have h0root : (0 : Nat) ≠ root := by omega
      have h0s : (0 : Nat) ≠ s := hsNeZero.symm
      have h0g : (0 : Nat) ≠ g := by omega
      have hrootS : root ≠ s := by omega
      have hrootG : root ≠ g := by
        intro h
        exact hgr h.symm
      have hsG : s ≠ g := by omega
      exact False.elim
        (canonical40_no_four_distinct_named_XORs c hcan
          h0root h0s h0g hrootS hrootG hsG
          (by omega) (by omega) hs (by omega)
          hzeroFn hrootFn hsFn hgf)

private theorem getLastD_cons_first_irrel
    (a b : Bool) (tail : List Bool) (hne : tail ≠ []) :
    (a :: tail).getLastD false = (b :: tail).getLastD false := by
  cases tail with
  | nil => exact False.elim (hne rfl)
  | cons v rest => rfl

private def headGapFlip (x : Nat → Bool) (u w k : Nat) : Nat → Bool :=
  fun q => if q = u ∨ q = w ∨ q = k then !x q else x q

private theorem headGapFlip_at
    (x : Nat → Bool) (u w k q : Nat)
    (hq : q = u ∨ q = w ∨ q = k) :
    headGapFlip x u w k q = !x q := by
  simp [headGapFlip, hq]

private theorem headGapFlip_off
    (x : Nat → Bool) (u w k q : Nat)
    (hu : q ≠ u) (hw : q ≠ w) (hk : q ≠ k) :
    headGapFlip x u w k q = x q := by
  simp [headGapFlip, hu, hw, hk]

private theorem xorLike_single_operand_complement
    (bias x y : Bool) :
    evalGate (.xorLike bias) (!x) y =
      !(evalGate (.xorLike bias) x y) := by
  cases bias <;> cases x <;> cases y <;> rfl

private theorem xorLike_two_named_flips
    (bias : Bool) (x y : Nat → Bool) (u w : Nat)
    (hu : y u = !x u) (hw : y w = !x w) :
    evalGate (.xorLike bias) (x u) (x w) =
      evalGate (.xorLike bias) (y u) (y w) := by
  rw [hu, hw]
  exact (L4R4SecondReaderAND.xorLike_both_operands_complement
    bias (x u) (x w)).symm

private theorem xor_head_flip_left (bias a b : Bool) :
    evalGate (.xorLike bias) (!a) b =
      !(evalGate (.xorLike bias) a b) :=
  xorLike_single_operand_complement bias a b

private theorem xor_head_flip_right (bias a b : Bool) :
    evalGate (.xorLike bias) a (!b) =
      !(evalGate (.xorLike bias) a b) := by
  cases bias <;> cases a <;> cases b <;> rfl

/-- Indexed suffix induction. Gate positions, rather than gate values, are
    tracked so equal GateDef records at different positions stay distinct. -/
private theorem runCircuitAux_eq_of_indexed_head_gap
    (rest : Circuit) (x y : Nat → Bool) (firstX firstY : Bool)
    (hlocal : ∀ q : Nat, q < rest.length → ∀ tail : List Bool,
      let gd := rest.getD q GATE_DEFAULT
      evalGate gd.fn (getWire x (firstX :: tail) gd.lhs)
          (getWire x (firstX :: tail) gd.rhs) =
      evalGate gd.fn (getWire y (firstY :: tail) gd.lhs)
          (getWire y (firstY :: tail) gd.rhs)) :
    ∀ tail : List Bool,
      runCircuitAux x (firstX :: tail) rest =
      runCircuitAux y (firstY :: tail) rest := by
  induction rest with
  | nil =>
      intro tail
      rfl
  | cons gd rest ih =>
      intro tail
      have hstep :
          evalGate gd.fn (getWire x (firstX :: tail) gd.lhs)
              (getWire x (firstX :: tail) gd.rhs) =
          evalGate gd.fn (getWire y (firstY :: tail) gd.lhs)
              (getWire y (firstY :: tail) gd.rhs) := by
        simpa using hlocal 0 (by simp) tail
      have hrest : ∀ q : Nat, q < rest.length → ∀ later : List Bool,
          let gd' := rest.getD q GATE_DEFAULT
          evalGate gd'.fn (getWire x (firstX :: later) gd'.lhs)
              (getWire x (firstX :: later) gd'.rhs) =
          evalGate gd'.fn (getWire y (firstY :: later) gd'.lhs)
              (getWire y (firstY :: later) gd'.rhs) := by
        intro q hq later
        have h := hlocal (q + 1) (by simp; omega) later
        have hlookup : (gd :: rest).getD (q + 1) GATE_DEFAULT =
            rest.getD q GATE_DEFAULT := by
          rw [getD_eq_get (gd :: rest) (q + 1) (by simp; omega)]
          rw [getD_eq_get rest q hq]
          simp
        simpa only [hlookup] using h
      let valY := evalGate gd.fn
        (getWire y (firstY :: tail) gd.lhs)
        (getWire y (firstY :: tail) gd.rhs)
      have hrec := ih hrest (tail ++ [valY])
      change
          (evalGate gd.fn (getWire x (firstX :: tail) gd.lhs)
              (getWire x (firstX :: tail) gd.rhs)) ::
            runCircuitAux x
              ((firstX :: tail) ++
                [evalGate gd.fn (getWire x (firstX :: tail) gd.lhs)
                  (getWire x (firstX :: tail) gd.rhs)]) rest =
          valY :: runCircuitAux y ((firstY :: tail) ++ [valY]) rest
      rw [hstep]
      simpa only [List.cons_append] using congrArg (List.cons valY) hrec

private theorem circuitOutput_eq_of_indexed_head_gap
    (first : GateDef) (rest : Circuit) (x y : Nat → Bool)
    (hne : rest ≠ [])
    (hlocal :
      let firstX := evalGate first.fn (getWire x [] first.lhs)
        (getWire x [] first.rhs)
      let firstY := evalGate first.fn (getWire y [] first.lhs)
        (getWire y [] first.rhs)
      ∀ q : Nat, q < rest.length → ∀ tail : List Bool,
        let gd := rest.getD q GATE_DEFAULT
        evalGate gd.fn (getWire x (firstX :: tail) gd.lhs)
            (getWire x (firstX :: tail) gd.rhs) =
        evalGate gd.fn (getWire y (firstY :: tail) gd.lhs)
            (getWire y (firstY :: tail) gd.rhs)) :
    circuitOutput (first :: rest) x = circuitOutput (first :: rest) y := by
  let firstX := evalGate first.fn
    (getWire x [] first.lhs) (getWire x [] first.rhs)
  let firstY := evalGate first.fn
    (getWire y [] first.lhs) (getWire y [] first.rhs)
  have htail := runCircuitAux_eq_of_indexed_head_gap
    rest x y firstX firstY hlocal []
  have hneTail : runCircuitAux y [firstY] rest ≠ [] := by
    cases rest with
    | nil => exact False.elim (hne rfl)
    | cons gd tail => simp [runCircuitAux]
  unfold circuitOutput
  change (firstX :: runCircuitAux x [firstX] rest).getLastD false =
    (firstY :: runCircuitAux y [firstY] rest).getLastD false
  rw [htail]
  exact getLastD_cons_first_irrel firstX firstY _ hneTail

private theorem getWire_head_gap_eq_of_no_special_source
    (x : Nat → Bool) (firstX firstY : Bool) (tail : List Bool)
    (u w k : Nat) (z : Wire)
    (h0 : z ≠ Wire.gate 0)
    (hu : z ≠ Wire.inp u) (hw : z ≠ Wire.inp w)
    (hk : z ≠ Wire.inp k) :
    getWire x (firstX :: tail) z =
      getWire (headGapFlip x u w k) (firstY :: tail) z := by
  cases z with
  | inp i =>
      have hiu : i ≠ u := by
        intro h
        exact hu (congrArg Wire.inp h)
      have hiw : i ≠ w := by
        intro h
        exact hw (congrArg Wire.inp h)
      have hik : i ≠ k := by
        intro h
        exact hk (congrArg Wire.inp h)
      simp [getWire, headGapFlip_off x u w k i hiu hiw hik]
  | gate i =>
      cases i with
      | zero => exact False.elim (h0 rfl)
      | succ i => rfl
  | const b => rfl

private theorem zero_raw_xor_value_flips
    (x : Nat → Bool) (u w k v : Nat) (bias : Bool)
    (hv : v ≠ u) (hvw : v ≠ w) (hvk : v ≠ k)
    (first : GateDef) (hfn : first.fn = .xorLike bias)
    (hshape :
      (first.lhs = .inp k ∧ first.rhs = .inp v) ∨
      (first.lhs = .inp v ∧ first.rhs = .inp k)) :
    evalGate first.fn
        (getWire (headGapFlip x u w k) [] first.lhs)
        (getWire (headGapFlip x u w k) [] first.rhs) =
      !(evalGate first.fn (getWire x [] first.lhs) (getWire x [] first.rhs)) := by
  have hkFlip := headGapFlip_at x u w k k (Or.inr (Or.inr rfl))
  have hvSame := headGapFlip_off x u w k v hv hvw hvk
  rcases hshape with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · simpa only [hfn, hl, hr, getWire, hkFlip, hvSame] using
      xor_head_flip_left bias (x k) (x v)
  · simpa only [hfn, hl, hr, getWire, hkFlip, hvSame] using
      xor_head_flip_right bias (x v) (x k)

/-- The actual three-XOR gate-zero configuration contradicts MOD40. The
    only graph input is the cut justified by the named degree-one and
    degree-two readers. -/
private theorem MOD40_private_zero_xor_compensation_impossible_of_cut
    (c : Circuit) (hcomp : ∀ x : Nat → Bool,
      circuitOutput c x = MOD 3 0 4 x)
    {root s u w k v : Nat} {zb rb sb : Bool}
    (hroot : root < c.length) (hs : s < c.length)
    (_hrootPos : 0 < root) (_hsPos : 0 < s) (_hrs : root ≠ s)
    (hu : u < 4) (hw : w < 4) (hk : k < 4)
    (huw : u ≠ w) (huk : u ≠ k) (hwk : w ≠ k)
    (hvu : v ≠ u) (hvw : v ≠ w) (hvk : v ≠ k)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = .xorLike zb)
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp k ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp k))
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike rb)
    (hrootShape :
      ((c.getD root GATE_DEFAULT).lhs = .inp u ∧
       (c.getD root GATE_DEFAULT).rhs = .inp w) ∨
      ((c.getD root GATE_DEFAULT).lhs = .inp w ∧
       (c.getD root GATE_DEFAULT).rhs = .inp u))
    (hsFn : (c.getD s GATE_DEFAULT).fn = .xorLike sb)
    (hsShape :
      ((c.getD s GATE_DEFAULT).lhs = .inp u ∧
       (c.getD s GATE_DEFAULT).rhs = .gate 0) ∨
      ((c.getD s GATE_DEFAULT).lhs = .gate 0 ∧
       (c.getD s GATE_DEFAULT).rhs = .inp u))
    (hcut : ∀ q : Nat, q < c.length → q ≠ 0 → q ≠ root →
      q ≠ s → ∀ z : Wire,
      (z = (c.getD q GATE_DEFAULT).lhs ∨
       z = (c.getD q GATE_DEFAULT).rhs) →
      z ≠ .inp u ∧ z ≠ .inp w ∧ z ≠ .inp k ∧ z ≠ .gate 0) : False := by
  obtain ⟨x, hMODne⟩ :=
    MOD40_not_invariant_under_three_distinct_flips hu hw hk huw huk hwk
  let y := headGapFlip x u w k
  have huFlip : y u = !x u :=
    headGapFlip_at x u w k u (Or.inl rfl)
  have hwFlip : y w = !x w :=
    headGapFlip_at x u w k w (Or.inr (Or.inl rfl))
  have hMODne' : MOD 3 0 4 x ≠ MOD 3 0 4 y := by
    change MOD 3 0 4 x ≠ MOD 3 0 4 (headGapFlip x u w k)
    exact hMODne
  cases c with
  | nil => simp at hroot
  | cons first rest =>
      have hrest : rest ≠ [] := by
        intro hempty
        subst rest
        have hrootSmall : root < 1 := by simpa using hroot
        omega
      have hfirstFn : first.fn = .xorLike zb := by simpa using hzeroFn
      have hfirstShape :
          ((first.lhs = .inp k ∧ first.rhs = .inp v) ∨
           (first.lhs = .inp v ∧ first.rhs = .inp k)) := by
        simpa using hzeroShape
      let firstX := evalGate first.fn
        (getWire x [] first.lhs) (getWire x [] first.rhs)
      let firstY := evalGate first.fn
        (getWire y [] first.lhs) (getWire y [] first.rhs)
      have hheadFlip : firstY = !firstX :=
        zero_raw_xor_value_flips x u w k v zb hvu hvw hvk
          first hfirstFn hfirstShape
      have hlocal :
          ∀ q : Nat, q < rest.length → ∀ tail : List Bool,
            let gd := rest.getD q GATE_DEFAULT
            evalGate gd.fn (getWire x (firstX :: tail) gd.lhs)
                (getWire x (firstX :: tail) gd.rhs) =
            evalGate gd.fn (getWire y (firstY :: tail) gd.lhs)
                (getWire y (firstY :: tail) gd.rhs) := by
        intro q hq tail
        have hqOrig : q + 1 < (first :: rest).length := by
          simp at hq ⊢
          omega
        have hlookup : (first :: rest).getD (q + 1) GATE_DEFAULT =
            rest.getD q GATE_DEFAULT := by
          rw [getD_eq_get (first :: rest) (q + 1) hqOrig]
          rw [getD_eq_get rest q hq]
          simp
        dsimp only
        rw [← hlookup]
        by_cases hqr : q + 1 = root
        · have hqFn :
              ((first :: rest).getD (q + 1) GATE_DEFAULT).fn = .xorLike rb := by
            rw [hqr]
            exact hrootFn
          have hqShape :
              (((first :: rest).getD (q + 1) GATE_DEFAULT).lhs = .inp u ∧
               ((first :: rest).getD (q + 1) GATE_DEFAULT).rhs = .inp w) ∨
              (((first :: rest).getD (q + 1) GATE_DEFAULT).lhs = .inp w ∧
               ((first :: rest).getD (q + 1) GATE_DEFAULT).rhs = .inp u) := by
            rw [hqr]
            exact hrootShape
          rcases hqShape with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · simpa only [hqFn, hl, hr, getWire] using
              xorLike_two_named_flips rb x y u w huFlip hwFlip
          · simpa only [hqFn, hl, hr, getWire] using
              xorLike_two_named_flips rb x y w u hwFlip huFlip
        · by_cases hqs : q + 1 = s
          · have hqFn :
                ((first :: rest).getD (q + 1) GATE_DEFAULT).fn = .xorLike sb := by
              rw [hqs]
              exact hsFn
            have hqShape :
                (((first :: rest).getD (q + 1) GATE_DEFAULT).lhs = .inp u ∧
                 ((first :: rest).getD (q + 1) GATE_DEFAULT).rhs = .gate 0) ∨
                (((first :: rest).getD (q + 1) GATE_DEFAULT).lhs = .gate 0 ∧
                 ((first :: rest).getD (q + 1) GATE_DEFAULT).rhs = .inp u) := by
              rw [hqs]
              exact hsShape
            rcases hqShape with ⟨hl, hr⟩ | ⟨hl, hr⟩
            · rw [hqFn, hl, hr]
              simp only [getWire]
              rw [huFlip, hheadFlip]
              exact (L4R4SecondReaderAND.xorLike_both_operands_complement
                sb (x u) firstX).symm
            · rw [hqFn, hl, hr]
              simp only [getWire]
              rw [huFlip, hheadFlip]
              exact (L4R4SecondReaderAND.xorLike_both_operands_complement
                sb firstX (x u)).symm
          · have hqNe0 : q + 1 ≠ 0 := by omega
            have hqcut := hcut (q + 1) hqOrig hqNe0 hqr hqs
            have hL := hqcut
              ((first :: rest).getD (q + 1) GATE_DEFAULT).lhs (Or.inl rfl)
            have hR := hqcut
              ((first :: rest).getD (q + 1) GATE_DEFAULT).rhs (Or.inr rfl)
            have hlEq := getWire_head_gap_eq_of_no_special_source
              x firstX firstY tail u w k
              ((first :: rest).getD (q + 1) GATE_DEFAULT).lhs
              hL.2.2.2 hL.1 hL.2.1 hL.2.2.1
            have hrEq := getWire_head_gap_eq_of_no_special_source
              x firstX firstY tail u w k
              ((first :: rest).getD (q + 1) GATE_DEFAULT).rhs
              hR.2.2.2 hR.1 hR.2.1 hR.2.2.1
            rw [hlEq, hrEq]
      have hsame : circuitOutput (first :: rest) x =
          circuitOutput (first :: rest) y :=
        circuitOutput_eq_of_indexed_head_gap first rest x y hrest hlocal
      exact hMODne' (calc
        MOD 3 0 4 x = circuitOutput (first :: rest) x := (hcomp x).symm
        _ = circuitOutput (first :: rest) y := hsame
        _ = MOD 3 0 4 y := hcomp y)

private theorem actual_private_zero_source_cut_of_degree_budgets
    (c : Circuit) {root s u w k : Nat}
    (hroot : root < c.length) (hs : s < c.length)
    (hrootNeS : root ≠ s)
    (huDeg : inpOutDeg c u = 2) (hwDeg : inpOutDeg c w = 1)
    (hkDeg : inpOutDeg c k = 1) (hzeroDeg : gateOutDeg c 0 = 1)
    (hrootReadsU : (c.getD root GATE_DEFAULT).lhs = .inp u ∨
      (c.getD root GATE_DEFAULT).rhs = .inp u)
    (hsReadsU : (c.getD s GATE_DEFAULT).lhs = .inp u ∨
      (c.getD s GATE_DEFAULT).rhs = .inp u)
    (hrootReadsW : (c.getD root GATE_DEFAULT).lhs = .inp w ∨
      (c.getD root GATE_DEFAULT).rhs = .inp w)
    (hzeroReadsK : (c.getD 0 GATE_DEFAULT).lhs = .inp k ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp k)
    (hsReadsZero : ReadsGateAt c s 0) :
    ∀ q : Nat, q < c.length → q ≠ 0 → q ≠ root → q ≠ s →
      ∀ z : Wire,
        (z = (c.getD q GATE_DEFAULT).lhs ∨
         z = (c.getD q GATE_DEFAULT).rhs) →
        z ≠ .inp u ∧ z ≠ .inp w ∧ z ≠ .inp k ∧ z ≠ .gate 0 := by
  have hrootUB := R1Star.refsInpB_true_of_reads _ _ hrootReadsU
  have hsUB := R1Star.refsInpB_true_of_reads _ _ hsReadsU
  intro q hq hqZero hqRoot hqS z hz
  have hreads_of_eq : ∀ t : Wire, z = t →
      (c.getD q GATE_DEFAULT).lhs = t ∨
      (c.getD q GATE_DEFAULT).rhs = t := by
    intro t ht
    rcases hz with hL | hR
    · exact Or.inl (hL.symm.trans ht)
    · exact Or.inr (hR.symm.trans ht)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hzU
    have hqUB := R1Star.refsInpB_true_of_reads _ _ (hreads_of_eq (.inp u) hzU)
    have hwhich := L4R4TwoLeafFirstRootEscape.degree_two_readers_exhausted
      c u root s q huDeg hroot hrootUB hs hrootNeS hsUB hq hqUB
    rcases hwhich with hqR | hqS'
    · exact hqRoot hqR
    · exact hqS hqS'
  · intro hzW
    have hrootQ : root = q :=
      R1Star.inp_reader_unique_of_outDeg_one c w root q hwDeg hroot hq
        hrootReadsW (hreads_of_eq (.inp w) hzW)
    exact hqRoot hrootQ.symm
  · intro hzK
    have hzeroQ : (0 : Nat) = q :=
      R1Star.inp_reader_unique_of_outDeg_one c k 0 q hkDeg (by omega) hq
        hzeroReadsK (hreads_of_eq (.inp k) hzK)
    exact hqZero hzeroQ.symm
  · intro hzGate
    have hqReadsZero : ReadsGateAt c q 0 := by
      unfold ReadsGateAt
      exact hreads_of_eq (.gate 0) hzGate
    have hsQ : s = q :=
      R1Star.gate_reader_unique_of_outDeg_one c 0 s q hzeroDeg hs hq
        hsReadsZero hqReadsZero
    exact hqS hsQ.symm

/-- The gate-zero source branch of the actual nonzero second XOR reader is
    impossible. The source index, fourth raw input, and the entire semantic
    cut are derived from the retained root and reader-degree certificates. -/
theorem positive_root_xor_second_reader_nonzero_gate_zero_source_impossible
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c)
    {root i j u s : Nat} {bias sBias : Bool}
    (hroot : root + 1 < c.length) (hrootPos : 0 < root)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hfirst : ∀ p : Nat, ∀ a : Bool, p < root →
      (c.getD p GATE_DEFAULT).fn = .xorLike a → gateOutDeg c p = 1)
    (hij : i ≠ j) (hi : i < 4) (hj : j < 4)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = .inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = .inp j)
    (hu : u < 4) (huLeaf : u = i ∨ u = j)
    (huDeg : inpOutDeg c u = 2)
    (hs : s < c.length) (hsNeRoot : s ≠ root) (hsNeZero : s ≠ 0)
    (hsReadsU : (c.getD s GATE_DEFAULT).lhs = .inp u ∨
      (c.getD s GATE_DEFAULT).rhs = .inp u)
    (hsFn : (c.getD s GATE_DEFAULT).fn = .xorLike sBias)
    (hSsource :
      ((c.getD s GATE_DEFAULT).lhs = .inp u ∧
       (c.getD s GATE_DEFAULT).rhs = .gate 0) ∨
      ((c.getD s GATE_DEFAULT).lhs = .gate 0 ∧
       (c.getD s GATE_DEFAULT).rhs = .inp u)) : False := by
  have hcase :=
    positive_root_xor_second_reader_BX_one_gate0_bad_input_dichotomy
      c hcan hroot hrootPos hrootFn hrootDeg hfirst hij hi hj
      hrootL hrootR hu huLeaf huDeg hs hsNeRoot hsReadsU hsFn
  rcases hcase with hzero | ⟨k, v, hbranch, hk, hki, hkj, hku,
      hkDeg, _hkBad, hv, hvi, hvj, hvk, hzeroShape⟩
  · exact hsNeZero hzero.1
  obtain ⟨zb, hzeroFn⟩ :=
    raw_gate_zero_is_xor c hnoAnd (by have := hcan.1.2.2; omega) hzeroShape
  have hzeroDeg : gateOutDeg c 0 = 1 := hfirst 0 zb hrootPos hzeroFn
  have hsPos : 0 < s := by omega
  have hrootC : root < c.length := by omega
  have hrootNeS : root ≠ s := hsNeRoot.symm
  have huk : u ≠ k := by
    intro h
    exact hku h.symm
  have hprofile :=
    positive_root_xor_second_reader_other_leaf_degree_one
      c hcan hroot hrootFn hrootDeg hi hj hij hrootL hrootR huLeaf huDeg
  rcases hprofile with ⟨hui, hwDeg⟩ | ⟨huj, hwDeg⟩
  · have huw : u ≠ j := by
      intro h
      exact hij (hui.symm.trans h)
    have hwk : j ≠ k := hkj.symm
    have hvu : v ≠ u := by
      intro h
      exact hvi (h.trans hui)
    have hrootShape :
        ((c.getD root GATE_DEFAULT).lhs = .inp u ∧
         (c.getD root GATE_DEFAULT).rhs = .inp j) ∨
        ((c.getD root GATE_DEFAULT).lhs = .inp j ∧
         (c.getD root GATE_DEFAULT).rhs = .inp u) :=
      Or.inl ⟨by simpa [hui] using hrootL, hrootR⟩
    have hrootReadsU :
        (c.getD root GATE_DEFAULT).lhs = .inp u ∨
        (c.getD root GATE_DEFAULT).rhs = .inp u :=
      Or.inl (by simpa [hui] using hrootL)
    have hrootReadsW :
        (c.getD root GATE_DEFAULT).lhs = .inp j ∨
        (c.getD root GATE_DEFAULT).rhs = .inp j := Or.inr hrootR
    have hzeroReadsK :
        (c.getD 0 GATE_DEFAULT).lhs = .inp k ∨
        (c.getD 0 GATE_DEFAULT).rhs = .inp k := by
      rcases hzeroShape with h | h
      · exact Or.inl h.1
      · exact Or.inr h.2
    have hsReadsZero : ReadsGateAt c s 0 := by
      rcases hSsource with h | h
      · exact Or.inr h.2
      · exact Or.inl h.1
    exact MOD40_private_zero_xor_compensation_impossible_of_cut
      c hcan.1.2.1 hrootC hs hrootPos hsPos hrootNeS
      hu hj hk huw huk hwk hvu hvj hvk hzeroFn hzeroShape
      hrootFn hrootShape hsFn hSsource
      (actual_private_zero_source_cut_of_degree_budgets c hrootC hs hrootNeS
        huDeg hwDeg hkDeg hzeroDeg hrootReadsU hsReadsU hrootReadsW
        hzeroReadsK hsReadsZero)
  · have huw : u ≠ i := by
      intro h
      exact hij (h.symm.trans huj)
    have hwk : i ≠ k := hki.symm
    have hvu : v ≠ u := by
      intro h
      exact hvj (h.trans huj)
    have hrootShape :
        ((c.getD root GATE_DEFAULT).lhs = .inp u ∧
         (c.getD root GATE_DEFAULT).rhs = .inp i) ∨
        ((c.getD root GATE_DEFAULT).lhs = .inp i ∧
         (c.getD root GATE_DEFAULT).rhs = .inp u) :=
      Or.inr ⟨hrootL, by simpa [huj] using hrootR⟩
    have hrootReadsU :
        (c.getD root GATE_DEFAULT).lhs = .inp u ∨
        (c.getD root GATE_DEFAULT).rhs = .inp u :=
      Or.inr (by simpa [huj] using hrootR)
    have hrootReadsW :
        (c.getD root GATE_DEFAULT).lhs = .inp i ∨
        (c.getD root GATE_DEFAULT).rhs = .inp i := Or.inl hrootL
    have hzeroReadsK :
        (c.getD 0 GATE_DEFAULT).lhs = .inp k ∨
        (c.getD 0 GATE_DEFAULT).rhs = .inp k := by
      rcases hzeroShape with h | h
      · exact Or.inl h.1
      · exact Or.inr h.2
    have hsReadsZero : ReadsGateAt c s 0 := by
      rcases hSsource with h | h
      · exact Or.inr h.2
      · exact Or.inl h.1
    exact MOD40_private_zero_xor_compensation_impossible_of_cut
      c hcan.1.2.1 hrootC hs hrootPos hsPos hrootNeS
      hu hi hk huw huk hwk hvu hvi hvk hzeroFn hzeroShape
      hrootFn hrootShape hsFn hSsource
      (actual_private_zero_source_cut_of_degree_budgets c hrootC hs hrootNeS
        huDeg hwDeg hkDeg hzeroDeg hrootReadsU hsReadsU hrootReadsW
        hzeroReadsK hsReadsZero)

/-- With gate zero and the retained root both reading `u`, the triple
    `(u,k,w)` is exhausted by two raw XOR gates. Complementing it preserves
    the output but changes MOD40. -/
theorem zero_companion_external_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {root u v w k : Nat} {rootBias zeroBias : Bool}
    (hroot : root < c.length) (hrootPos : 0 < root)
    (hu : u < 4) (_hv : v < 4) (hw : w < 4) (hk : k < 4)
    (huw : u ≠ w) (huk : u ≠ k) (hwk : w ≠ k)
    (huDeg : inpOutDeg c u = 2)
    (hwDeg : inpOutDeg c w = 1) (hkDeg : inpOutDeg c k = 1)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike rootBias)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = .xorLike zeroBias)
    (hrootShape :
      ((c.getD root GATE_DEFAULT).lhs = .inp u ∧
       (c.getD root GATE_DEFAULT).rhs = .inp w) ∨
      ((c.getD root GATE_DEFAULT).lhs = .inp w ∧
       (c.getD root GATE_DEFAULT).rhs = .inp u))
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp u ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp u))
    (hvk : v = k) : False := by
  have hzeroC : 0 < c.length := by omega
  have hrootNeZero : root ≠ 0 := by omega
  have hzeroShapeK :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp u ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp k) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp k ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp u) := by
    simpa [hvk] using hzeroShape
  have hrootReadU :
      (c.getD root GATE_DEFAULT).lhs = .inp u ∨
      (c.getD root GATE_DEFAULT).rhs = .inp u := by
    rcases hrootShape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hzeroReadU :
      (c.getD 0 GATE_DEFAULT).lhs = .inp u ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp u := by
    rcases hzeroShapeK with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hzeroReadK :
      (c.getD 0 GATE_DEFAULT).lhs = .inp k ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp k := by
    rcases hzeroShapeK with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  have hrootReadW :
      (c.getD root GATE_DEFAULT).lhs = .inp w ∨
      (c.getD root GATE_DEFAULT).rhs = .inp w := by
    rcases hrootShape with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  have hcut := L4R4SecondReaderAND.three_raw_inputs_exhausted_by_two_gates
    c huDeg hkDeg hwDeg hroot hzeroC hrootNeZero
    hrootReadU hzeroReadU hzeroReadK hrootReadW
  exact L4R4SecondReaderAND.MOD40_two_raw_xor_gate_cut_impossible
    c hcan.1.2.1 hu hk hw huk huw hwk.symm
    hrootFn hzeroFn hrootShape hzeroShapeK hcut

private theorem fourth_degree_two_of_two_named_degree_one
    (c : Circuit) (hcan : Canonical40 c)
    {w k v : Nat}
    (hw : w < 4) (hk : k < 4) (hv : v < 4)
    (hwk : w ≠ k) (hvw : v ≠ w) (hvk : v ≠ k)
    (hd1 : d1 c = 2)
    (hdw : inpOutDeg c w = 1) (hdk : inpOutDeg c k = 1) :
    inpOutDeg c v = 2 := by
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have hvPos : 0 < inpOutDeg c v := hred.inputs_live v hv
  have hvLe : inpOutDeg c v ≤ 2 :=
    L4SixGateActualSlack.canonical40_inputOutDeg_le_two c hcan hv
  have hvNeOne : inpOutDeg c v ≠ 1 := by
    intro hvOne
    let xs := (List.range 4).filter
      (fun i => decide (inpOutDeg c i = 1))
    have hwMem : w ∈ xs := by
      apply List.mem_filter.2
      exact ⟨List.mem_range.2 hw, by simp [hdw]⟩
    have hkMem : k ∈ xs := by
      apply List.mem_filter.2
      exact ⟨List.mem_range.2 hk, by simp [hdk]⟩
    have hvMem : v ∈ xs := by
      apply List.mem_filter.2
      exact ⟨List.mem_range.2 hv, by simp [hvOne]⟩
    have hthree := L4R1Counting.list_length_ge_three_of_mem_pairwise
      hwMem hkMem hvMem hwk (by intro h; exact hvw h.symm)
      (by intro h; exact hvk h.symm)
    have htwo : xs.length = 2 := by
      simpa [xs, d1] using hd1
    omega
  omega

/-- The raw companion `v` in the s=0 branch is not the external bad input.
    It has degree two and one actual reader q besides gate zero; root cannot
    be q because its two actual sources are u and w. -/
theorem zero_companion_has_second_actual_reader
    (c : Circuit) (hcan : Canonical40 c)
    {root u v w k : Nat} {rootBias zeroBias : Bool}
    (hroot : root < c.length) (hrootPos : 0 < root)
    (hu : u < 4) (hv : v < 4) (hw : w < 4) (hk : k < 4)
    (hvu : v ≠ u) (hvw : v ≠ w)
    (huw : u ≠ w) (huk : u ≠ k) (hwk : w ≠ k)
    (huDeg : inpOutDeg c u = 2) (hd1 : d1 c = 2)
    (hdw : inpOutDeg c w = 1) (hdk : inpOutDeg c k = 1)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike rootBias)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = .xorLike zeroBias)
    (hrootShape :
      ((c.getD root GATE_DEFAULT).lhs = .inp u ∧
       (c.getD root GATE_DEFAULT).rhs = .inp w) ∨
      ((c.getD root GATE_DEFAULT).lhs = .inp w ∧
       (c.getD root GATE_DEFAULT).rhs = .inp u))
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp u ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp u)) :
    v ≠ k ∧ inpOutDeg c v = 2 ∧
      ∃ q : Nat, q < c.length ∧ q ≠ 0 ∧ q ≠ root ∧
        ((c.getD q GATE_DEFAULT).lhs = .inp v ∨
         (c.getD q GATE_DEFAULT).rhs = .inp v) := by
  have hvk : v ≠ k := by
    intro heq
    exact zero_companion_external_impossible c hcan hroot hrootPos
      hu hv hw hk huw huk hwk huDeg hdw hdk hrootFn hzeroFn
      hrootShape hzeroShape heq
  have hvDegree := fourth_degree_two_of_two_named_degree_one
    c hcan hw hk hv hwk hvw hvk hd1 hdw hdk
  have hzeroReadsV :
      (c.getD 0 GATE_DEFAULT).lhs = .inp v ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp v := by
    rcases hzeroShape with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  obtain ⟨q, hq, hqNeZero, hqReadsV⟩ :=
    L4R4TwoLeafFirstRootEscape.second_actual_reader_of_degree_two
      c v 0 hvDegree (by omega)
      (R1Star.refsInpB_true_of_reads _ _ hzeroReadsV)
  have hrootNotV :
      ¬ ((c.getD root GATE_DEFAULT).lhs = .inp v ∨
         (c.getD root GATE_DEFAULT).rhs = .inp v) := by
    intro hr
    rcases hr with hrL | hrR <;> rcases hrootShape with hs | hs
    · exact hvu (Wire.inp.inj (hrL.symm.trans hs.1))
    · exact hvw (Wire.inp.inj (hrL.symm.trans hs.1))
    · exact hvw (Wire.inp.inj (hrR.symm.trans hs.2))
    · exact hvu (Wire.inp.inj (hrR.symm.trans hs.2))
  have hqNeRoot : q ≠ root := by
    intro h
    subst q
    exact hrootNotV hqReadsV
  exact ⟨hvk, hvDegree, q, hq, hqNeZero, hqNeRoot, hqReadsV⟩

private theorem zero_companion_three_raw_xor_path_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {root q u v w k : Nat} {rootBias zeroBias qBias : Bool}
    (hroot : root < c.length) (hq : q < c.length)
    (hrootNeZero : root ≠ 0) (hrootNeQ : root ≠ q) (hzeroNeQ : 0 ≠ q)
    (hu : u < 4) (hv : v < 4) (hw : w < 4) (hk : k < 4)
    (huv : u ≠ v) (huw : u ≠ w) (huk : u ≠ k)
    (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k)
    (huDeg : inpOutDeg c u = 2) (hvDeg : inpOutDeg c v = 2)
    (hwDeg : inpOutDeg c w = 1) (hkDeg : inpOutDeg c k = 1)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike rootBias)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = .xorLike zeroBias)
    (hqFn : (c.getD q GATE_DEFAULT).fn = .xorLike qBias)
    (hrootShape :
      ((c.getD root GATE_DEFAULT).lhs = .inp u ∧
       (c.getD root GATE_DEFAULT).rhs = .inp w) ∨
      ((c.getD root GATE_DEFAULT).lhs = .inp w ∧
       (c.getD root GATE_DEFAULT).rhs = .inp u))
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp u ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp u))
    (hqShape :
      ((c.getD q GATE_DEFAULT).lhs = .inp v ∧
       (c.getD q GATE_DEFAULT).rhs = .inp k) ∨
      ((c.getD q GATE_DEFAULT).lhs = .inp k ∧
       (c.getD q GATE_DEFAULT).rhs = .inp v)) : False := by
  have hrootU :
      (c.getD root GATE_DEFAULT).lhs = .inp u ∨
      (c.getD root GATE_DEFAULT).rhs = .inp u := by
    rcases hrootShape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hrootW :
      (c.getD root GATE_DEFAULT).lhs = .inp w ∨
      (c.getD root GATE_DEFAULT).rhs = .inp w := by
    rcases hrootShape with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  have hzeroU :
      (c.getD 0 GATE_DEFAULT).lhs = .inp u ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp u := by
    rcases hzeroShape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hzeroV :
      (c.getD 0 GATE_DEFAULT).lhs = .inp v ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp v := by
    rcases hzeroShape with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  have hqV :
      (c.getD q GATE_DEFAULT).lhs = .inp v ∨
      (c.getD q GATE_DEFAULT).rhs = .inp v := by
    rcases hqShape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hqK :
      (c.getD q GATE_DEFAULT).lhs = .inp k ∨
      (c.getD q GATE_DEFAULT).rhs = .inp k := by
    rcases hqShape with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  have hcut := xor_four_primary_exhausted_by_three_gates
    c hroot (by omega) hq hrootNeZero hrootNeQ hzeroNeQ
    hu hv hw hk huv huw huk hvw hvk hwk huDeg hvDeg hwDeg hkDeg
    hrootU hzeroU hzeroV hqV hrootW hqK
  exact MOD40_three_raw_xor_gate_cut_impossible
    c hcan.1.2.1 hroot (by omega) hq
    hrootFn hzeroFn hqFn hu hw hu hv hv hk
    hrootShape hzeroShape hqShape hcut

private theorem xor_of_noInputAND_two_raw_at
    (c : Circuit) (hnoAnd : NoInputAND c)
    {q v k : Nat} (hq : q < c.length)
    (hqShape :
      ((c.getD q GATE_DEFAULT).lhs = .inp v ∧
       (c.getD q GATE_DEFAULT).rhs = .inp k) ∨
      ((c.getD q GATE_DEFAULT).lhs = .inp k ∧
       (c.getD q GATE_DEFAULT).rhs = .inp v)) :
    ∃ qb : Bool, (c.getD q GATE_DEFAULT).fn = .xorLike qb := by
  cases hfn : (c.getD q GATE_DEFAULT).fn with
  | xorLike qb => exact ⟨qb, rfl⟩
  | andLike a b cc =>
      have hno := L4R4ConeANDSemanticEscape.no_input_and_at c hnoAnd q hq
      have hbad : isInputANDGateB (c.getD q GATE_DEFAULT) = true := by
        rcases hqShape with h | h
        · unfold isInputANDGateB
          rw [hfn, h.1, h.2]
        · unfold isInputANDGateB
          rw [hfn, h.1, h.2]
      rw [hbad] at hno
      cases hno

private theorem zero_companion_second_reader_not_raw_external
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c)
    {root q u v w k : Nat} {rootBias zeroBias : Bool}
    (hroot : root < c.length) (hq : q < c.length)
    (hrootNeZero : root ≠ 0) (hrootNeQ : root ≠ q) (hzeroNeQ : 0 ≠ q)
    (hu : u < 4) (hv : v < 4) (hw : w < 4) (hk : k < 4)
    (huv : u ≠ v) (huw : u ≠ w) (huk : u ≠ k)
    (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k)
    (huDeg : inpOutDeg c u = 2) (hwDeg : inpOutDeg c w = 1)
    (hkDeg : inpOutDeg c k = 1) (hd1 : d1 c = 2)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike rootBias)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = .xorLike zeroBias)
    (hrootShape :
      ((c.getD root GATE_DEFAULT).lhs = .inp u ∧
       (c.getD root GATE_DEFAULT).rhs = .inp w) ∨
      ((c.getD root GATE_DEFAULT).lhs = .inp w ∧
       (c.getD root GATE_DEFAULT).rhs = .inp u))
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp u ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp u))
    (hqShape :
      ((c.getD q GATE_DEFAULT).lhs = .inp v ∧
       (c.getD q GATE_DEFAULT).rhs = .inp k) ∨
      ((c.getD q GATE_DEFAULT).lhs = .inp k ∧
       (c.getD q GATE_DEFAULT).rhs = .inp v)) : False := by
  obtain ⟨qBias, hqFn⟩ := xor_of_noInputAND_two_raw_at c hnoAnd hq hqShape
  have hvDeg : inpOutDeg c v = 2 := by
    have hvLive : 0 < inpOutDeg c v :=
      (L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
        0 (by omega) c hcan.1).inputs_live v hv
    have hvLe := L4SixGateActualSlack.canonical40_inputOutDeg_le_two c hcan hv
    have hvNeOne : inpOutDeg c v ≠ 1 := by
      intro hv1
      let xs := (List.range 4).filter
        (fun i => decide (inpOutDeg c i = 1))
      have hwMem : w ∈ xs := by
        apply List.mem_filter.2
        exact ⟨List.mem_range.2 hw, by simp [hwDeg]⟩
      have hkMem : k ∈ xs := by
        apply List.mem_filter.2
        exact ⟨List.mem_range.2 hk, by simp [hkDeg]⟩
      have hvMem : v ∈ xs := by
        apply List.mem_filter.2
        exact ⟨List.mem_range.2 hv, by simp [hv1]⟩
      have hthree := L4R1Counting.list_length_ge_three_of_mem_pairwise
        hwMem hkMem hvMem hwk
        (by intro h; exact hvw h.symm)
        (by intro h; exact hvk h.symm)
      have htwo : xs.length = 2 := by simpa [xs, d1] using hd1
      omega
    omega
  exact zero_companion_three_raw_xor_path_impossible c hcan
    hroot hq hrootNeZero hrootNeQ hzeroNeQ hu hv hw hk
    huv huw huk hvw hvk hwk huDeg hvDeg hwDeg hkDeg
    hrootFn hzeroFn hqFn hrootShape
    (by
      rcases hzeroShape with h | h
      · exact Or.inl h
      · exact Or.inr h)
    hqShape

theorem zero_companion_actual_second_reader_has_gate_source
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c)
    {root q u v w k : Nat} {rootBias zeroBias : Bool}
    (hroot : root < c.length) (hrootPos : 0 < root)
    (hq : q < c.length) (hqNeZero : q ≠ 0) (hqNeRoot : q ≠ root)
    (hu : u < 4) (hv : v < 4) (hw : w < 4) (hk : k < 4)
    (huv : u ≠ v) (huw : u ≠ w) (huk : u ≠ k)
    (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k)
    (huDeg : inpOutDeg c u = 2)
    (hwDeg : inpOutDeg c w = 1) (hkDeg : inpOutDeg c k = 1)
    (hd1 : d1 c = 2)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike rootBias)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = .xorLike zeroBias)
    (hrootShape :
      ((c.getD root GATE_DEFAULT).lhs = .inp u ∧
       (c.getD root GATE_DEFAULT).rhs = .inp w) ∨
      ((c.getD root GATE_DEFAULT).lhs = .inp w ∧
       (c.getD root GATE_DEFAULT).rhs = .inp u))
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp u ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp u))
    (hqReadsV :
      (c.getD q GATE_DEFAULT).lhs = .inp v ∨
      (c.getD q GATE_DEFAULT).rhs = .inp v) :
    ∃ g : Nat, g < q ∧
      (((c.getD q GATE_DEFAULT).lhs = .inp v ∧
        (c.getD q GATE_DEFAULT).rhs = .gate g) ∨
       ((c.getD q GATE_DEFAULT).rhs = .inp v ∧
        (c.getD q GATE_DEFAULT).lhs = .gate g)) := by
  have hzeroC : 0 < c.length := by omega
  have hrootNeZero : root ≠ 0 := by omega
  have hrootNeQ : root ≠ q := by
    intro h
    exact hqNeRoot h.symm
  have hzeroNeQ : 0 ≠ q := by
    intro h
    exact hqNeZero h.symm
  have hrootReadsU :
      (c.getD root GATE_DEFAULT).lhs = .inp u ∨
      (c.getD root GATE_DEFAULT).rhs = .inp u := by
    rcases hrootShape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hzeroReadsU :
      (c.getD 0 GATE_DEFAULT).lhs = .inp u ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp u := by
    rcases hzeroShape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hrootReadsW :
      (c.getD root GATE_DEFAULT).lhs = .inp w ∨
      (c.getD root GATE_DEFAULT).rhs = .inp w := by
    rcases hrootShape with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨hLsrc, hRsrc, hne⟩ :=
    L4FormulaUnrollBridge.graphReduced4_sources_valid_distinct
      c hcan.1.1 hred hq
  have hruB := R1Star.refsInpB_true_of_reads _ _ hrootReadsU
  have hzuB := R1Star.refsInpB_true_of_reads _ _ hzeroReadsU
  have rawImpossible : ∀ r : Nat, r < 4 →
      (((c.getD q GATE_DEFAULT).lhs = .inp v ∧
        (c.getD q GATE_DEFAULT).rhs = .inp r) ∨
       ((c.getD q GATE_DEFAULT).rhs = .inp v ∧
        (c.getD q GATE_DEFAULT).lhs = .inp r)) → False := by
    intro r hr hrShape
    have hrv : r ≠ v := by
      intro heq
      apply hne
      rcases hrShape with h | h
      · calc
          (c.getD q GATE_DEFAULT).lhs = .inp v := h.1
          _ = .inp r := by rw [heq]
          _ = (c.getD q GATE_DEFAULT).rhs := h.2.symm
      · calc
          (c.getD q GATE_DEFAULT).lhs = .inp r := h.2
          _ = .inp v := by rw [heq]
          _ = (c.getD q GATE_DEFAULT).rhs := h.1.symm
    have hru : r ≠ u := by
      intro heq
      have hqReadsU :
          (c.getD q GATE_DEFAULT).lhs = .inp u ∨
          (c.getD q GATE_DEFAULT).rhs = .inp u := by
        rcases hrShape with h | h
        · exact Or.inr (by simpa [heq] using h.2)
        · exact Or.inl (by simpa [heq] using h.2)
      have hthird := degree_two_readers_exhausted
        c u root 0 q huDeg hroot hruB hzeroC hrootNeZero
        hzuB hq (R1Star.refsInpB_true_of_reads _ _ hqReadsU)
      rcases hthird with hqRoot | hqZero
      · exact hqNeRoot hqRoot
      · exact hqNeZero hqZero
    have hrw : r ≠ w := by
      intro heq
      have hqReadsW :
          (c.getD q GATE_DEFAULT).lhs = .inp w ∨
          (c.getD q GATE_DEFAULT).rhs = .inp w := by
        rcases hrShape with h | h
        · exact Or.inr (by simpa [heq] using h.2)
        · exact Or.inl (by simpa [heq] using h.2)
      have hqRoot : q = root :=
        R1Star.inp_reader_unique_of_outDeg_one
          c w q root hwDeg hq hroot hqReadsW hrootReadsW
      exact hqNeRoot hqRoot
    have hrk : r = k := by omega
    have hqShapeK :
        ((c.getD q GATE_DEFAULT).lhs = .inp v ∧
         (c.getD q GATE_DEFAULT).rhs = .inp k) ∨
        ((c.getD q GATE_DEFAULT).lhs = .inp k ∧
         (c.getD q GATE_DEFAULT).rhs = .inp v) := by
      rcases hrShape with h | h
      · exact Or.inl ⟨h.1, by simpa [hrk] using h.2⟩
      · exact Or.inr ⟨by simpa [hrk] using h.2, h.1⟩
    exact zero_companion_second_reader_not_raw_external
      c hcan hnoAnd hroot hq hrootNeZero hrootNeQ hzeroNeQ
      hu hv hw hk huv huw huk hvw hvk hwk huDeg hwDeg hkDeg hd1
      hrootFn hzeroFn hrootShape hzeroShape hqShapeK
  rcases hqReadsV with hqL | hqR
  · rcases L4R4ConeANDSemanticEscape.source4Before_shape
        q _ hRsrc with ⟨r, hr, hrRaw⟩ | ⟨g, hg, hgGate⟩
    · exact False.elim (rawImpossible r hr (Or.inl ⟨hqL, hrRaw⟩))
    · exact ⟨g, hg, Or.inl ⟨hqL, hgGate⟩⟩
  · rcases L4R4ConeANDSemanticEscape.source4Before_shape
        q _ hLsrc with ⟨r, hr, hrRaw⟩ | ⟨g, hg, hgGate⟩
    · exact False.elim (rawImpossible r hr (Or.inr ⟨hqR, hrRaw⟩))
    · exact ⟨g, hg, Or.inr ⟨hqR, hgGate⟩⟩

theorem zero_companion_xor_gate_zero_source_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {q u v : Nat} {zeroBias qBias : Bool}
    (hq : q < c.length) (_hu : u < 4) (_hv : v < 4)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = .xorLike zeroBias)
    (hqFn : (c.getD q GATE_DEFAULT).fn = .xorLike qBias)
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp u ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp u))
    (hqShape :
      ((c.getD q GATE_DEFAULT).lhs = .inp v ∧
       (c.getD q GATE_DEFAULT).rhs = .gate 0) ∨
      ((c.getD q GATE_DEFAULT).lhs = .gate 0 ∧
       (c.getD q GATE_DEFAULT).rhs = .inp v)) : False := by
  have hzeroC : 0 < c.length := by omega
  have hzeroSem : ∀ x : Nat → Bool,
      computedWireFrom x [] c (.gate 0) =
        evalGate (.xorLike zeroBias) (x v) (x u) := by
    intro x
    have heval := computedWireFrom_gate_eval c hcan.1.1 x hzeroC
    rcases hzeroShape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hzeroFn, hl, hr] at heval
      calc
        computedWireFrom x [] c (.gate 0) =
            evalGate (.xorLike zeroBias) (x u) (x v) := by
              simpa [computedWireFrom, getWire] using heval
        _ = evalGate (.xorLike zeroBias) (x v) (x u) :=
          xorGateSymm zeroBias (x u) (x v)
    · rw [hzeroFn, hl, hr] at heval
      simpa [computedWireFrom, getWire] using heval
  have hqUnary : ∀ x : Nat → Bool,
      evalGate (c.getD q GATE_DEFAULT).fn
        (computedWireFrom x [] c (c.getD q GATE_DEFAULT).lhs)
        (computedWireFrom x [] c (c.getD q GATE_DEFAULT).rhs) =
      evalGate (.xorLike qBias) (x u) zeroBias := by
    intro x
    rcases hqShape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hqFn, hl, hr, hzeroSem x]
      simpa [computedWireFrom, getWire] using
        xorRootCancel zeroBias qBias (x v) (x u)
    · rw [hqFn, hl, hr, hzeroSem x]
      simpa [computedWireFrom, getWire] using
        (xorGateSymm qBias
          (evalGate (.xorLike zeroBias) (x v) (x u)) (x v)).trans
          (xorRootCancel zeroBias qBias (x v) (x u))
  exact canonical40_no_unary_primary_xor_gate
    c hcan hq hqFn hqUnary

theorem zero_companion_gate_zero_source_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {root q u v : Nat} {zeroBias : Bool}
    (hrootPos : 0 < root)
    (hfirst : ∀ k : Nat, ∀ a : Bool, k < root →
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
      gateOutDeg c k = 1)
    (hq : q < c.length) (hu : u < 4) (hv : v < 4)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = .xorLike zeroBias)
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp u ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp u))
    (hqShape :
      ((c.getD q GATE_DEFAULT).lhs = .inp v ∧
       (c.getD q GATE_DEFAULT).rhs = .gate 0) ∨
      ((c.getD q GATE_DEFAULT).lhs = .gate 0 ∧
       (c.getD q GATE_DEFAULT).rhs = .inp v)) : False := by
  cases hqFn : (c.getD q GATE_DEFAULT).fn with
  | xorLike qBias =>
      exact zero_companion_xor_gate_zero_source_impossible
        c hcan hq hu hv hzeroFn hqFn hzeroShape hqShape
  | andLike a b cc =>
      have hzeroDeg : gateOutDeg c 0 = 1 :=
        hfirst 0 zeroBias hrootPos hzeroFn
      have hzeroC : 0 < c.length := by omega
      have hzeroSem : ∀ x : Nat → Bool,
          computedWireFrom x [] c (.gate 0) =
            evalGate (.xorLike zeroBias) (x v) (x u) := by
        intro x
        have heval := computedWireFrom_gate_eval c hcan.1.1 x hzeroC
        rcases hzeroShape with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · rw [hzeroFn, hl, hr] at heval
          calc
            computedWireFrom x [] c (.gate 0) =
                evalGate (.xorLike zeroBias) (x u) (x v) := by
                  simpa [computedWireFrom, getWire] using heval
            _ = evalGate (.xorLike zeroBias) (x v) (x u) :=
              xorGateSymm zeroBias (x u) (x v)
        · rw [hzeroFn, hl, hr] at heval
          simpa [computedWireFrom, getWire] using heval
      exact L4Parity.canonical40_gate0_private_collision_impossible
        c hcan hq hzeroDeg hzeroSem hqFn hqShape

theorem zero_companion_actual_gate_source_positive
    (c : Circuit) (hcan : Canonical40 c)
    {root q u v g : Nat} {zeroBias : Bool}
    (hrootPos : 0 < root)
    (hfirst : ∀ k : Nat, ∀ a : Bool, k < root →
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
      gateOutDeg c k = 1)
    (hq : q < c.length) (hu : u < 4) (hv : v < 4)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = .xorLike zeroBias)
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp u ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp u))
    (_hgq : g < q)
    (hqShape :
      ((c.getD q GATE_DEFAULT).lhs = .inp v ∧
       (c.getD q GATE_DEFAULT).rhs = .gate g) ∨
      ((c.getD q GATE_DEFAULT).lhs = .gate g ∧
       (c.getD q GATE_DEFAULT).rhs = .inp v)) :
    0 < g := by
  apply Nat.pos_of_ne_zero
  intro hzero
  have hshapeZero :
      ((c.getD q GATE_DEFAULT).lhs = .inp v ∧
       (c.getD q GATE_DEFAULT).rhs = .gate 0) ∨
      ((c.getD q GATE_DEFAULT).lhs = .gate 0 ∧
       (c.getD q GATE_DEFAULT).rhs = .inp v) := by
    simpa [hzero] using hqShape
  exact zero_companion_gate_zero_source_impossible
    c hcan hrootPos hfirst hq hu hv hzeroFn hzeroShape hshapeZero

private theorem and_source_not_at_one_of_raw_only_v
    (c : Circuit) (hcan : Canonical40 c)
    {root s g k v : Nat} {zeroBias : Bool}
    (hrootPos : 0 < root)
    (hfirst : ∀ p : Nat, ∀ a : Bool, p < root →
      (c.getD p GATE_DEFAULT).fn = .xorLike a →
      gateOutDeg c p = 1)
    (hgs : g < s) (hs : s < c.length)
    (hk : k < 4) (hv : v < 4)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = .xorLike zeroBias)
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp k ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp k))
    (hrawOnly : ∀ t : Nat, t < 4 →
      ((c.getD g GATE_DEFAULT).lhs = .inp t ∨
       (c.getD g GATE_DEFAULT).rhs = .inp t) → t = v) :
    g ≠ 1 := by
  intro hgOne
  have hgC : g < c.length := by omega
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨hLsrc, hRsrc, hne⟩ :=
    L4FormulaUnrollBridge.graphReduced4_sources_valid_distinct
      c hcan.1.1 hred hgC
  have hLsrc1 : L4FormulaUnrollBridge.Source4Before 1
      (c.getD 1 GATE_DEFAULT).lhs := by
    simpa only [hgOne] using hLsrc
  have hRsrc1 : L4FormulaUnrollBridge.Source4Before 1
      (c.getD 1 GATE_DEFAULT).rhs := by
    simpa only [hgOne] using hRsrc
  have hraw1 : ∀ t : Nat, t < 4 →
      ((c.getD 1 GATE_DEFAULT).lhs = .inp t ∨
       (c.getD 1 GATE_DEFAULT).rhs = .inp t) → t = v := by
    simpa only [hgOne] using hrawOnly
  rcases L4R4ConeANDSemanticEscape.source4Before_shape 1 _ hLsrc1 with
    ⟨l, hl, hlRaw⟩ | ⟨p, hp, hpGate⟩
  · have hlv : l = v := hraw1 l hl (Or.inl hlRaw)
    have hleft : (c.getD 1 GATE_DEFAULT).lhs = .inp v := by
      simpa [hlv] using hlRaw
    rcases L4R4ConeANDSemanticEscape.source4Before_shape 1 _ hRsrc1 with
      ⟨r, hr, hrRaw⟩ | ⟨q, hq, hqGate⟩
    · have hrv : r = v := hraw1 r hr (Or.inr hrRaw)
      have hright : (c.getD 1 GATE_DEFAULT).rhs = .inp v := by
        simpa [hrv] using hrRaw
      exact hne (by simpa only [hgOne] using hleft.trans hright.symm)
    · have hq0 : q = 0 := by omega
      have hright : (c.getD 1 GATE_DEFAULT).rhs = .gate 0 := by
        simpa [hq0] using hqGate
      have hshape :
          ((c.getD 1 GATE_DEFAULT).lhs = .inp v ∧
           (c.getD 1 GATE_DEFAULT).rhs = .gate 0) ∨
          ((c.getD 1 GATE_DEFAULT).lhs = .gate 0 ∧
           (c.getD 1 GATE_DEFAULT).rhs = .inp v) :=
        Or.inl ⟨hleft, hright⟩
      exact zero_companion_gate_zero_source_impossible
        c hcan hrootPos hfirst (by omega : 1 < c.length)
        hk hv hzeroFn hzeroShape hshape
  · have hp0 : p = 0 := by omega
    have hleft : (c.getD 1 GATE_DEFAULT).lhs = .gate 0 := by
      simpa [hp0] using hpGate
    rcases L4R4ConeANDSemanticEscape.source4Before_shape 1 _ hRsrc1 with
      ⟨r, hr, hrRaw⟩ | ⟨q, hq, hqGate⟩
    · have hrv : r = v := hraw1 r hr (Or.inr hrRaw)
      have hright : (c.getD 1 GATE_DEFAULT).rhs = .inp v := by
        simpa [hrv] using hrRaw
      have hshape :
          ((c.getD 1 GATE_DEFAULT).lhs = .inp v ∧
           (c.getD 1 GATE_DEFAULT).rhs = .gate 0) ∨
          ((c.getD 1 GATE_DEFAULT).lhs = .gate 0 ∧
           (c.getD 1 GATE_DEFAULT).rhs = .inp v) :=
        Or.inr ⟨hleft, hright⟩
      exact zero_companion_gate_zero_source_impossible
        c hcan hrootPos hfirst (by omega : 1 < c.length)
        hk hv hzeroFn hzeroShape hshape
    · have hq0 : q = 0 := by omega
      have hright : (c.getD 1 GATE_DEFAULT).rhs = .gate 0 := by
        simpa [hq0] using hqGate
      exact hne (by simpa only [hgOne] using hleft.trans hright.symm)

theorem nonzero_actual_xor_and_source_index_ge_two
    (c : Circuit) (hcan : Canonical40 c)
    {root s g u w k v : Nat} {rb sb zb a b cc : Bool}
    (hroot : root < c.length) (hrootPos : 0 < root)
    (hs : s < c.length) (hrootNeS : root ≠ s) (_hsNeZero : s ≠ 0)
    (hgs : g < s)
    (hu : u < 4) (hw : w < 4) (hk : k < 4) (hv : v < 4)
    (huw : u ≠ w) (huk : u ≠ k) (huv : u ≠ v)
    (hwk : w ≠ k) (hvw : v ≠ w) (hvk : v ≠ k)
    (huDeg : inpOutDeg c u = 2)
    (hwDeg : inpOutDeg c w = 1) (hkDeg : inpOutDeg c k = 1)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike rb)
    (_hsFn : (c.getD s GATE_DEFAULT).fn = .xorLike sb)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = .xorLike zb)
    (hgFn : (c.getD g GATE_DEFAULT).fn = .andLike a b cc)
    (hrootU :
      (c.getD root GATE_DEFAULT).lhs = .inp u ∨
      (c.getD root GATE_DEFAULT).rhs = .inp u)
    (hrootW :
      (c.getD root GATE_DEFAULT).lhs = .inp w ∨
      (c.getD root GATE_DEFAULT).rhs = .inp w)
    (hsU :
      (c.getD s GATE_DEFAULT).lhs = .inp u ∨
      (c.getD s GATE_DEFAULT).rhs = .inp u)
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp k ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp k))
    (hfirst : ∀ p : Nat, ∀ a : Bool, p < root →
      (c.getD p GATE_DEFAULT).fn = GateFn.xorLike a →
      gateOutDeg c p = 1) : 2 ≤ g := by
  have hzeroK :
      (c.getD 0 GATE_DEFAULT).lhs = .inp k ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp k := by
    rcases hzeroShape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hrawOnly : ∀ t : Nat, t < 4 →
      ((c.getD g GATE_DEFAULT).lhs = .inp t ∨
       (c.getD g GATE_DEFAULT).rhs = .inp t) → t = v :=
    (L4R4SecondReaderAND.nonzero_xor_actual_and_source_raw_input_only_fourth
      c hcan hroot hs hrootPos hrootNeS _hsNeZero hgs
      hu hw hk hv huw huk huv hwk hvw hvk
      huDeg hwDeg hkDeg hrootFn _hsFn hzeroFn hgFn
      hrootU hrootW hsU hzeroK).2
  have hgNeZero : g ≠ 0 := by
    intro hg0
    have hfn0 : (c.getD 0 GATE_DEFAULT).fn = .andLike a b cc := by
      simpa [hg0] using hgFn
    rw [hzeroFn] at hfn0
    cases hfn0
  have hgNeOne : g ≠ 1 :=
    and_source_not_at_one_of_raw_only_v
      c hcan hrootPos hfirst hgs hs hk hv
      hzeroFn hzeroShape hrawOnly
  omega

theorem nonzero_actual_xor_and_source_root_eq_one
    (c : Circuit) (hcan : Canonical40 c)
    {root s g u w k v : Nat} {rb sb zb a b cc : Bool}
    (hroot : root + 1 < c.length) (hrootPos : 0 < root)
    (hs : s < c.length) (hrootNeS : root ≠ s) (hsNeZero : s ≠ 0)
    (hgs : g < s)
    (hu : u < 4) (hw : w < 4) (hk : k < 4) (hv : v < 4)
    (huw : u ≠ w) (huk : u ≠ k) (huv : u ≠ v)
    (hwk : w ≠ k) (hvw : v ≠ w) (hvk : v ≠ k)
    (huDeg : inpOutDeg c u = 2)
    (hwDeg : inpOutDeg c w = 1) (hkDeg : inpOutDeg c k = 1)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike rb)
    (hsFn : (c.getD s GATE_DEFAULT).fn = .xorLike sb)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = .xorLike zb)
    (hgFn : (c.getD g GATE_DEFAULT).fn = .andLike a b cc)
    (hrootU :
      (c.getD root GATE_DEFAULT).lhs = .inp u ∨
      (c.getD root GATE_DEFAULT).rhs = .inp u)
    (hrootW :
      (c.getD root GATE_DEFAULT).lhs = .inp w ∨
      (c.getD root GATE_DEFAULT).rhs = .inp w)
    (hsU :
      (c.getD s GATE_DEFAULT).lhs = .inp u ∨
      (c.getD s GATE_DEFAULT).rhs = .inp u)
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp k ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp k))
    (hfirst : ∀ p : Nat, ∀ a : Bool, p < root →
      (c.getD p GATE_DEFAULT).fn = .xorLike a →
      gateOutDeg c p = 1) :
    root = 1 ∧ root < g ∧ g < s := by
  have hrootC : root < c.length := by omega
  have hgLower := nonzero_actual_xor_and_source_index_ge_two
    c hcan hrootC hrootPos hs hrootNeS hsNeZero hgs
    hu hw hk hv huw huk huv hwk hvw hvk huDeg hwDeg hkDeg
    hrootFn hsFn hzeroFn hgFn hrootU hrootW hsU hzeroShape hfirst
  have hsGreaterOne : 1 < s := by omega
  have hzeroK :
      (c.getD 0 GATE_DEFAULT).lhs = .inp k ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp k := by
    rcases hzeroShape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hrootUB : refsInpB (c.getD root GATE_DEFAULT) u = true :=
    R1Star.refsInpB_true_of_reads _ _ hrootU
  have hsUB : refsInpB (c.getD s GATE_DEFAULT) u = true :=
    R1Star.refsInpB_true_of_reads _ _ hsU
  have hrootOne : root = 1 := by
    by_cases hrootEqOne : root = 1
    · exact hrootEqOne
    · have hOneNeRoot : (1 : Nat) ≠ root := by omega
      have hOneNeS : (1 : Nat) ≠ s := by omega
      have hOneC : 1 < c.length := by omega
      have hrawOnlyOne : ∀ t : Nat, t < 4 →
          ((c.getD 1 GATE_DEFAULT).lhs = .inp t ∨
           (c.getD 1 GATE_DEFAULT).rhs = .inp t) → t = v := by
        intro t ht htRead
        have hcases : t = u ∨ t = w ∨ t = k ∨ t = v := by omega
        rcases hcases with htu | htw | htk | htv
        · have htReadU :
              (c.getD 1 GATE_DEFAULT).lhs = .inp u ∨
              (c.getD 1 GATE_DEFAULT).rhs = .inp u := by
            simpa [htu] using htRead
          have hthird := degree_two_readers_exhausted
            c u root s 1 huDeg hrootC hrootUB hs hrootNeS hsUB
            hOneC (R1Star.refsInpB_true_of_reads _ _ htReadU)
          rcases hthird with hOneRoot | hOneS
          · exact False.elim (hOneNeRoot hOneRoot)
          · exact False.elim (hOneNeS hOneS)
        · have htReadW :
              (c.getD 1 GATE_DEFAULT).lhs = .inp w ∨
              (c.getD 1 GATE_DEFAULT).rhs = .inp w := by
            simpa [htw] using htRead
          have hRootOne : root = 1 :=
            R1Star.inp_reader_unique_of_outDeg_one
              c w root 1 hwDeg hrootC hOneC hrootW htReadW
          exact False.elim (hOneNeRoot hRootOne.symm)
        · have htReadK :
              (c.getD 1 GATE_DEFAULT).lhs = .inp k ∨
              (c.getD 1 GATE_DEFAULT).rhs = .inp k := by
            simpa [htk] using htRead
          have hZeroOne : (0 : Nat) = 1 :=
            R1Star.inp_reader_unique_of_outDeg_one
              c k 0 1 hkDeg (by omega) hOneC hzeroK htReadK
          omega
        · exact htv
      have hgateOneNeOne : (1 : Nat) ≠ 1 :=
        and_source_not_at_one_of_raw_only_v
          (g := 1) (s := s) (root := root) (k := k) (v := v)
          c hcan hrootPos hfirst (by omega) hs hk hv
          hzeroFn hzeroShape hrawOnlyOne
      exact False.elim (hgateOneNeOne rfl)
  exact ⟨hrootOne, by omega, hgs⟩

private theorem and_source_at_two_pair_classification
    (c : Circuit) (hcan : Canonical40 c)
    {root k v : Nat} {zeroBias : Bool}
    (hrootOne : root = 1)
    (hfirst : ∀ p : Nat, ∀ a : Bool, p < root →
      (c.getD p GATE_DEFAULT).fn = GateFn.xorLike a →
      gateOutDeg c p = 1)
    (hk : k < 4) (hv : v < 4)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike zeroBias)
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp k ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp k))
    (hrawOnly : ∀ t : Nat, t < 4 →
      ((c.getD 2 GATE_DEFAULT).lhs = .inp t ∨
       (c.getD 2 GATE_DEFAULT).rhs = .inp t) → t = v) :
    (((c.getD 2 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 2 GATE_DEFAULT).rhs = .gate root) ∨
      ((c.getD 2 GATE_DEFAULT).lhs = .gate root ∧
       (c.getD 2 GATE_DEFAULT).rhs = .inp v)) ∨
    (((c.getD 2 GATE_DEFAULT).lhs = .gate 0 ∧
       (c.getD 2 GATE_DEFAULT).rhs = .gate root) ∨
      ((c.getD 2 GATE_DEFAULT).lhs = .gate root ∧
       (c.getD 2 GATE_DEFAULT).rhs = .gate 0)) := by
  have hlen : c.length = 6 := hcan.1.2.2
  have htwo : 2 < c.length := by omega
  have hrootPos : 0 < root := by omega
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨hLsrc, hRsrc, hne⟩ :=
    L4FormulaUnrollBridge.graphReduced4_sources_valid_distinct
      c hcan.1.1 hred htwo
  rcases L4R4ConeANDSemanticEscape.source4Before_shape
      2 _ hLsrc with ⟨i, hi, hLraw⟩ | ⟨p, hp, hLgate⟩
  · have hiv : i = v := hrawOnly i hi (Or.inl hLraw)
    have hleft : (c.getD 2 GATE_DEFAULT).lhs = .inp v := by
      simpa [hiv] using hLraw
    rcases L4R4ConeANDSemanticEscape.source4Before_shape
        2 _ hRsrc with ⟨j, hj, hRraw⟩ | ⟨q, hq, hRgate⟩
    · have hjv : j = v := hrawOnly j hj (Or.inr hRraw)
      have hright : (c.getD 2 GATE_DEFAULT).rhs = .inp v := by
        simpa [hjv] using hRraw
      exact False.elim (hne (hleft.trans hright.symm))
    · have hqChoice : q = 0 ∨ q = 1 := by omega
      rcases hqChoice with hq0 | hq1
      · have hright : (c.getD 2 GATE_DEFAULT).rhs = .gate 0 := by
          simpa [hq0] using hRgate
        have hcollision :
            ((c.getD 2 GATE_DEFAULT).lhs = .inp v ∧
             (c.getD 2 GATE_DEFAULT).rhs = .gate 0) ∨
            ((c.getD 2 GATE_DEFAULT).lhs = .gate 0 ∧
             (c.getD 2 GATE_DEFAULT).rhs = .inp v) :=
          Or.inl ⟨hleft, hright⟩
        exact False.elim
          (zero_companion_gate_zero_source_impossible
            c hcan hrootPos hfirst htwo hk hv
            hzeroFn hzeroShape hcollision)
      · left
        left
        refine ⟨hleft, ?_⟩
        simpa [hrootOne, hq1] using hRgate
  · have hpChoice : p = 0 ∨ p = 1 := by omega
    rcases L4R4ConeANDSemanticEscape.source4Before_shape
        2 _ hRsrc with ⟨j, hj, hRraw⟩ | ⟨q, hq, hRgate⟩
    · have hjv : j = v := hrawOnly j hj (Or.inr hRraw)
      have hright : (c.getD 2 GATE_DEFAULT).rhs = .inp v := by
        simpa [hjv] using hRraw
      rcases hpChoice with hp0 | hp1
      · have hleft : (c.getD 2 GATE_DEFAULT).lhs = .gate 0 := by
          simpa [hp0] using hLgate
        have hcollision :
            ((c.getD 2 GATE_DEFAULT).lhs = .inp v ∧
             (c.getD 2 GATE_DEFAULT).rhs = .gate 0) ∨
            ((c.getD 2 GATE_DEFAULT).lhs = .gate 0 ∧
             (c.getD 2 GATE_DEFAULT).rhs = .inp v) :=
          Or.inr ⟨hleft, hright⟩
        exact False.elim
          (zero_companion_gate_zero_source_impossible
            c hcan hrootPos hfirst htwo hk hv
            hzeroFn hzeroShape hcollision)
      · left
        right
        refine ⟨?_, hright⟩
        simpa [hrootOne, hp1] using hLgate
    · have hpNeq : p ≠ q := by
        intro heq
        have hsame :
            (c.getD 2 GATE_DEFAULT).lhs =
              (c.getD 2 GATE_DEFAULT).rhs := by
          calc
            (c.getD 2 GATE_DEFAULT).lhs = .gate p := hLgate
            _ = .gate q := by rw [heq]
            _ = (c.getD 2 GATE_DEFAULT).rhs := hRgate.symm
        exact hne hsame
      have hpqChoice : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by
        omega
      rcases hpqChoice with ⟨hp0, hq1⟩ | ⟨hp1, hq0⟩
      · right
        left
        refine ⟨?_, ?_⟩
        · simpa [hp0] using hLgate
        · simpa [hrootOne, hq1] using hRgate
      · right
        right
        refine ⟨?_, ?_⟩
        · simpa [hrootOne, hp1] using hLgate
        · simpa [hq0] using hRgate

theorem nonzero_actual_xor_and_source_gate_two_operands_normal_form
    (c : Circuit) (hcan : Canonical40 c)
    {root s g u w k v : Nat} {rb sb zb a b cc : Bool}
    (hroot : root + 1 < c.length) (hrootPos : 0 < root)
    (hs : s < c.length) (hrootNeS : root ≠ s) (hsNeZero : s ≠ 0)
    (hgs : g < s)
    (hu : u < 4) (hw : w < 4) (hk : k < 4) (hv : v < 4)
    (huw : u ≠ w) (huk : u ≠ k) (huv : u ≠ v)
    (hwk : w ≠ k) (hvw : v ≠ w) (hvk : v ≠ k)
    (huDeg : inpOutDeg c u = 2)
    (hwDeg : inpOutDeg c w = 1) (hkDeg : inpOutDeg c k = 1)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike rb)
    (hsFn : (c.getD s GATE_DEFAULT).fn = .xorLike sb)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = .xorLike zb)
    (hgFn : (c.getD g GATE_DEFAULT).fn = .andLike a b cc)
    (hrootU :
      (c.getD root GATE_DEFAULT).lhs = .inp u ∨
      (c.getD root GATE_DEFAULT).rhs = .inp u)
    (hrootW :
      (c.getD root GATE_DEFAULT).lhs = .inp w ∨
      (c.getD root GATE_DEFAULT).rhs = .inp w)
    (hsU :
      (c.getD s GATE_DEFAULT).lhs = .inp u ∨
      (c.getD s GATE_DEFAULT).rhs = .inp u)
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp k ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp k))
    (hfirst : ∀ p : Nat, ∀ bias : Bool, p < root →
      (c.getD p GATE_DEFAULT).fn = .xorLike bias →
      gateOutDeg c p = 1) :
    ∃ a2 b2 c2,
      (c.getD 2 GATE_DEFAULT).fn = .andLike a2 b2 c2 ∧
      ((((c.getD 2 GATE_DEFAULT).lhs = .inp v ∧
          (c.getD 2 GATE_DEFAULT).rhs = .gate root) ∨
        ((c.getD 2 GATE_DEFAULT).lhs = .gate root ∧
          (c.getD 2 GATE_DEFAULT).rhs = .inp v)) ∨
       (((c.getD 2 GATE_DEFAULT).lhs = .gate 0 ∧
          (c.getD 2 GATE_DEFAULT).rhs = .gate root) ∨
        ((c.getD 2 GATE_DEFAULT).lhs = .gate root ∧
          (c.getD 2 GATE_DEFAULT).rhs = .gate 0))) := by
  have hrootOne := nonzero_actual_xor_and_source_root_eq_one
    c hcan hroot hrootPos hs hrootNeS hsNeZero hgs
    hu hw hk hv huw huk huv hwk hvw hvk
    huDeg hwDeg hkDeg hrootFn hsFn hzeroFn hgFn
    hrootU hrootW hsU hzeroShape hfirst |>.1
  have hrootC : root < c.length := by omega
  have hrootOneC : 1 < c.length := by
    have hlen : c.length = 6 := hcan.1.2.2
    omega
  have htwoC : 2 < c.length := by omega
  have htwoNeRoot : (2 : Nat) ≠ root := by omega
  have htwoNeS : (2 : Nat) ≠ s := by
    have hgLower := nonzero_actual_xor_and_source_index_ge_two
      c hcan hrootC hrootPos hs hrootNeS hsNeZero hgs
      hu hw hk hv huw huk huv hwk hvw hvk
      huDeg hwDeg hkDeg hrootFn hsFn hzeroFn hgFn
      hrootU hrootW hsU hzeroShape hfirst
    omega
  have hrootBias : (c.getD 1 GATE_DEFAULT).fn = .xorLike rb := by
    simpa [hrootOne] using hrootFn
  have hzeroK :
      (c.getD 0 GATE_DEFAULT).lhs = .inp k ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp k := by
    rcases hzeroShape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hrootUB : refsInpB (c.getD 1 GATE_DEFAULT) u = true := by
    simpa [hrootOne] using
      (R1Star.refsInpB_true_of_reads _ _ hrootU)
  have hsUB : refsInpB (c.getD s GATE_DEFAULT) u = true :=
    R1Star.refsInpB_true_of_reads _ _ hsU
  have hrawOnlyTwo : ∀ t : Nat, t < 4 →
      ((c.getD 2 GATE_DEFAULT).lhs = .inp t ∨
       (c.getD 2 GATE_DEFAULT).rhs = .inp t) → t = v := by
    intro t ht htRead
    have hcases : t = u ∨ t = w ∨ t = k ∨ t = v := by omega
    rcases hcases with htu | htw | htk | htv
    · have htReadU :
          (c.getD 2 GATE_DEFAULT).lhs = .inp u ∨
          (c.getD 2 GATE_DEFAULT).rhs = .inp u := by
        simpa [htu] using htRead
      have hthird := degree_two_readers_exhausted
        c u 1 s 2 huDeg hrootOneC hrootUB hs (by omega) hsUB
        htwoC (R1Star.refsInpB_true_of_reads _ _ htReadU)
      rcases hthird with htwoRoot | htwoS
      · omega
      · exact False.elim (htwoNeS htwoS)
    · have htReadW :
          (c.getD 2 GATE_DEFAULT).lhs = .inp w ∨
          (c.getD 2 GATE_DEFAULT).rhs = .inp w := by
        simpa [htw] using htRead
      have hrootTwo : (1 : Nat) = 2 :=
        R1Star.inp_reader_unique_of_outDeg_one
          c w 1 2 hwDeg hrootOneC htwoC
          (by simpa [hrootOne] using hrootW) htReadW
      omega
    · have htReadK :
          (c.getD 2 GATE_DEFAULT).lhs = .inp k ∨
          (c.getD 2 GATE_DEFAULT).rhs = .inp k := by
        simpa [htk] using htRead
      have hzeroTwo : (0 : Nat) = 2 :=
        R1Star.inp_reader_unique_of_outDeg_one
          c k 0 2 hkDeg (by omega) htwoC hzeroK htReadK
      omega
    · exact htv
  have hzeroC : 0 < c.length := by omega
  have hzeroMem := L4R9ListCore.mem_xorPositions c hzeroC hzeroFn
  have hrootOneFn : (c.getD 1 GATE_DEFAULT).fn = .xorLike rb := by
    simpa [hrootOne] using hrootFn
  have hrootOneC : 1 < c.length := by omega
  have hrootMem := L4R9ListCore.mem_xorPositions c hrootOneC hrootOneFn
  have hsMem := L4R9ListCore.mem_xorPositions c hs hsFn
  have h0One : (0 : Nat) ≠ 1 := by omega
  have h0s : (0 : Nat) ≠ s := by omega
  have h1s : (1 : Nat) ≠ s := by omega
  have hthree : 3 ≤ (L4R9ListCore.xorPositions c).length :=
    L4R1Counting.list_length_ge_three_of_mem_pairwise
      hzeroMem hrootMem hsMem h0One h0s h1s
  have hXcount : Xcount c = 3 := by
    rw [L4R9ListCore.xorPositions_length] at hthree
    have hle : Xcount c ≤ 3 := L4Canonical.canonical40_Xcount_le_three hcan
    omega
  cases htwoFn : (c.getD 2 GATE_DEFAULT).fn with
  | andLike a2 b2 c2 =>
      have hform := and_source_at_two_pair_classification
        c hcan hrootOne hfirst hk hv hzeroFn hzeroShape hrawOnlyTwo
      exact ⟨a2, b2, c2, rfl, hform⟩
  | xorLike b2 =>
      have htwoMem := L4R9ListCore.mem_xorPositions c htwoC htwoFn
      have h0two : (0 : Nat) ≠ 2 := by omega
      have h1two : (1 : Nat) ≠ 2 := by omega
      have hsTwo : s ≠ 2 := by omega
      have hNodup : ([0, 1, s, 2] : List Nat).Nodup := by
        simp [List.nodup_cons, h0One, h0s, h0two, h1s, h1two, hsTwo]
      have hsub : ∀ z : Nat, z ∈ [0, 1, s, 2] →
          z ∈ L4R9ListCore.xorPositions c := by
        intro z hz
        have hz' : z = 0 ∨ z = 1 ∨ z = s ∨ z = 2 := by
          simpa using hz
        rcases hz' with rfl | rfl | rfl | rfl
        · exact hzeroMem
        · exact hrootMem
        · exact hsMem
        · exact htwoMem
      have hfour := L4R9ListCore.nodup_subset_length_le
        [0, 1, s, 2] (L4R9ListCore.xorPositions c) hNodup hsub
      rw [L4R9ListCore.xorPositions_length, hXcount] at hfour
      simp at hfour

private theorem getWire_eq_of_masked_head
    (x y : Nat → Bool) (k : Nat)
    (hx : ∀ i : Nat, i ≠ k → x i = y i)
    (v0x v0y : Bool) (tail : List Bool) (z : Wire)
    (hz0 : z ≠ .gate 0) (hzk : z ≠ .inp k) :
    getWire x (v0x :: tail) z = getWire y (v0y :: tail) z := by
  cases z with
  | inp i =>
      have hik : i ≠ k := by
        intro h
        exact hzk (by simp [h])
      exact hx i hik
  | gate i =>
      cases i with
      | zero => exact False.elim (hz0 rfl)
      | succ j => rfl
  | const b => rfl

private theorem runCircuitAux_eq_of_masked_head_suffix
    (rest : Circuit) (x y : Nat → Bool) (k : Nat)
    (hx : ∀ i : Nat, i ≠ k → x i = y i)
    (v0x v0y : Bool)
    (hcut : ∀ gd : GateDef, gd ∈ rest →
      gd.lhs ≠ .gate 0 ∧ gd.rhs ≠ .gate 0 ∧
      gd.lhs ≠ .inp k ∧ gd.rhs ≠ .inp k) :
    ∀ tail : List Bool,
      runCircuitAux x (v0x :: tail) rest =
        runCircuitAux y (v0y :: tail) rest := by
  induction rest with
  | nil =>
      intro tail
      rfl
  | cons gd rest ih =>
      intro tail
      have hgd := hcut gd (by simp)
      have hleft := getWire_eq_of_masked_head
        x y k hx v0x v0y tail gd.lhs hgd.1 hgd.2.2.1
      have hright := getWire_eq_of_masked_head
        x y k hx v0x v0y tail gd.rhs hgd.2.1 hgd.2.2.2
      have hv :
          evalGate gd.fn
            (getWire x (v0x :: tail) gd.lhs)
            (getWire x (v0x :: tail) gd.rhs) =
          evalGate gd.fn
            (getWire y (v0y :: tail) gd.lhs)
            (getWire y (v0y :: tail) gd.rhs) := by
        rw [hleft, hright]
      let v := evalGate gd.fn
        (getWire y (v0y :: tail) gd.lhs)
        (getWire y (v0y :: tail) gd.rhs)
      have hcutRest : ∀ gd' : GateDef, gd' ∈ rest →
          gd'.lhs ≠ .gate 0 ∧ gd'.rhs ≠ .gate 0 ∧
          gd'.lhs ≠ .inp k ∧ gd'.rhs ≠ .inp k := by
        intro gd' hmem
        exact hcut gd' (by simp [hmem])
      have hrec := ih hcutRest (tail ++ [v])
      change
        (evalGate gd.fn
          (getWire x (v0x :: tail) gd.lhs)
          (getWire x (v0x :: tail) gd.rhs)) ::
          runCircuitAux x ((v0x :: tail) ++
            [evalGate gd.fn
              (getWire x (v0x :: tail) gd.lhs)
              (getWire x (v0x :: tail) gd.rhs)]) rest =
        v :: runCircuitAux y ((v0y :: tail) ++ [v]) rest
      rw [hv]
      simpa only [List.cons_append] using congrArg (List.cons v) hrec

private theorem circuitOutput_eq_of_three_gate_prefix_mask
    (first middle third : GateDef) (rest : Circuit)
    (x y : Nat → Bool) (k : Nat)
    (hx : ∀ i : Nat, i ≠ k → x i = y i)
    (hcut : ∀ gd : GateDef, gd ∈ rest →
      gd.lhs ≠ .gate 0 ∧ gd.rhs ≠ .gate 0 ∧
      gd.lhs ≠ .inp k ∧ gd.rhs ≠ .inp k)
    (hmid :
      let a := evalGate first.fn (getWire x [] first.lhs)
        (getWire x [] first.rhs)
      let b := evalGate first.fn (getWire y [] first.lhs)
        (getWire y [] first.rhs)
      evalGate middle.fn (getWire x [a] middle.lhs)
          (getWire x [a] middle.rhs) =
        evalGate middle.fn (getWire y [b] middle.lhs)
          (getWire y [b] middle.rhs))
    (hthird :
      let a := evalGate first.fn (getWire x [] first.lhs)
        (getWire x [] first.rhs)
      let b := evalGate first.fn (getWire y [] first.lhs)
        (getWire y [] first.rhs)
      let m := evalGate middle.fn (getWire x [a] middle.lhs)
        (getWire x [a] middle.rhs)
      let n := evalGate middle.fn (getWire y [b] middle.lhs)
        (getWire y [b] middle.rhs)
      evalGate third.fn (getWire x [a, m] third.lhs)
          (getWire x [a, m] third.rhs) =
        evalGate third.fn (getWire y [b, n] third.lhs)
          (getWire y [b, n] third.rhs)) :
    circuitOutput (first :: middle :: third :: rest) x =
      circuitOutput (first :: middle :: third :: rest) y := by
  let ax := evalGate first.fn (getWire x [] first.lhs)
    (getWire x [] first.rhs)
  let ay := evalGate first.fn (getWire y [] first.lhs)
    (getWire y [] first.rhs)
  let mx := evalGate middle.fn (getWire x [ax] middle.lhs)
    (getWire x [ax] middle.rhs)
  let my := evalGate middle.fn (getWire y [ay] middle.lhs)
    (getWire y [ay] middle.rhs)
  let tx := evalGate third.fn (getWire x [ax, mx] third.lhs)
    (getWire x [ax, mx] third.rhs)
  let ty := evalGate third.fn (getWire y [ay, my] third.lhs)
    (getWire y [ay, my] third.rhs)
  have hm : mx = my := hmid
  have ht : tx = ty := hthird
  have htail := runCircuitAux_eq_of_masked_head_suffix
    rest x y k hx ax ay hcut [my, ty]
  unfold circuitOutput
  change (ax :: mx :: tx :: runCircuitAux x [ax, mx, tx] rest).getLastD false =
    (ay :: my :: ty :: runCircuitAux y [ay, my, ty] rest).getLastD false
  rw [hm, ht, htail]
  exact getLastD_cons_first_irrel ax ay
    (my :: ty :: runCircuitAux y [ay, my, ty] rest) (by simp)

private theorem xorLike_comm_at (bias p q : Bool) :
    evalGate (.xorLike bias) p q = evalGate (.xorLike bias) q p := by
  cases bias <;> cases p <;> cases q <;> rfl

private theorem andLike_blocked_rhs (a b cc t : Bool) :
    evalGate (.andLike a b cc) t b = cc := by
  cases a <;> cases b <;> cases cc <;> cases t <;> rfl

private theorem andLike_blocked_lhs (a b cc t : Bool) :
    evalGate (.andLike a b cc) a t = cc := by
  cases a <;> cases b <;> cases cc <;> cases t <;> rfl

private theorem circuitOutput_eq_of_blocked_gate_two_zero_source
    (first middle third : GateDef) (rest : Circuit)
    (x y : Nat → Bool) {u w k : Nat} {rb a b cc : Bool}
    (huk : u ≠ k) (hwk : w ≠ k)
    (hx : ∀ i : Nat, i ≠ k → x i = y i)
    (hmFn : middle.fn = .xorLike rb)
    (hmShape :
      (middle.lhs = .inp u ∧ middle.rhs = .inp w) ∨
      (middle.lhs = .inp w ∧ middle.rhs = .inp u))
    (htFn : third.fn = .andLike a b cc)
    (htShapeBlock :
      ((third.lhs = .gate 0 ∧ third.rhs = .gate 1) ∧
        evalGate (.xorLike rb) (x u) (x w) = b) ∨
      ((third.lhs = .gate 1 ∧ third.rhs = .gate 0) ∧
        evalGate (.xorLike rb) (x u) (x w) = a))
    (hcut : ∀ gd : GateDef, gd ∈ rest →
      gd.lhs ≠ .gate 0 ∧ gd.rhs ≠ .gate 0 ∧
      gd.lhs ≠ .inp k ∧ gd.rhs ≠ .inp k) :
    circuitOutput (first :: middle :: third :: rest) x =
      circuitOutput (first :: middle :: third :: rest) y := by
  let ax := evalGate first.fn (getWire x [] first.lhs)
    (getWire x [] first.rhs)
  let ay := evalGate first.fn (getWire y [] first.lhs)
    (getWire y [] first.rhs)
  let mx := evalGate middle.fn (getWire x [ax] middle.lhs)
    (getWire x [ax] middle.rhs)
  let my := evalGate middle.fn (getWire y [ay] middle.lhs)
    (getWire y [ay] middle.rhs)
  let tx := evalGate third.fn (getWire x [ax, mx] third.lhs)
    (getWire x [ax, mx] third.rhs)
  let ty := evalGate third.fn (getWire y [ay, my] third.lhs)
    (getWire y [ay, my] third.rhs)
  have hxu : x u = y u := hx u huk
  have hxw : x w = y w := hx w hwk
  have hmX : mx = evalGate (.xorLike rb) (x u) (x w) := by
    rcases hmShape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp only [mx, hmFn, hl, hr, getWire]
    · simpa only [mx, hmFn, hl, hr, getWire] using
        xorLike_comm_at rb (x w) (x u)
  have hmY : my = evalGate (.xorLike rb) (y u) (y w) := by
    rcases hmShape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp only [my, hmFn, hl, hr, getWire]
    · simpa only [my, hmFn, hl, hr, getWire] using
        xorLike_comm_at rb (y w) (y u)
  have hmid : mx = my := by rw [hmX, hmY, hxu, hxw]
  have hblockY (z : Bool)
      (hblockX : evalGate (.xorLike rb) (x u) (x w) = z) :
      evalGate (.xorLike rb) (y u) (y w) = z := by
    calc
      evalGate (.xorLike rb) (y u) (y w) =
          evalGate (.xorLike rb) (x u) (x w) := by rw [hxu, hxw]
      _ = z := hblockX
  have hthird : tx = ty := by
    rcases htShapeBlock with ⟨⟨hl, hr⟩, hblock⟩ |
      ⟨⟨hl, hr⟩, hblock⟩
    · change
        evalGate third.fn (getWire x [ax, mx] third.lhs)
          (getWire x [ax, mx] third.rhs) =
        evalGate third.fn (getWire y [ay, my] third.lhs)
          (getWire y [ay, my] third.rhs)
      rw [htFn, hl, hr]
      change evalGate (.andLike a b cc) ax mx =
        evalGate (.andLike a b cc) ay my
      rw [hmX, hmY, hblock, hblockY b hblock]
      exact (andLike_blocked_rhs a b cc ax).trans
        (andLike_blocked_rhs a b cc ay).symm
    · change
        evalGate third.fn (getWire x [ax, mx] third.lhs)
          (getWire x [ax, mx] third.rhs) =
        evalGate third.fn (getWire y [ay, my] third.lhs)
          (getWire y [ay, my] third.rhs)
      rw [htFn, hl, hr]
      change evalGate (.andLike a b cc) mx ax =
        evalGate (.andLike a b cc) my ay
      rw [hmX, hmY, hblock, hblockY a hblock]
      exact (andLike_blocked_lhs a b cc ax).trans
        (andLike_blocked_lhs a b cc ay).symm
  exact circuitOutput_eq_of_three_gate_prefix_mask
    first middle third rest x y k hx hcut hmid hthird

private theorem getWire_eq_of_two_raw_cut_early
    (x y : Nat → Bool) (k v : Nat)
    (hx : ∀ i : Nat, i ≠ k → i ≠ v → x i = y i)
    (prior : List Bool) (z : Wire)
    (hk : z ≠ .inp k) (hv : z ≠ .inp v) :
    getWire x prior z = getWire y prior z := by
  cases z with
  | inp i =>
      have hik : i ≠ k := by
        intro h
        exact hk (by simp [h])
      have hiv : i ≠ v := by
        intro h
        exact hv (by simp [h])
      exact hx i hik hiv
  | gate i => rfl
  | const b => rfl

private theorem runCircuitAux_eq_of_two_raw_suffix_cut_early
    (rest : Circuit) (x y : Nat → Bool) (k v : Nat)
    (hx : ∀ i : Nat, i ≠ k → i ≠ v → x i = y i)
    (hcut : ∀ gd : GateDef, gd ∈ rest →
      gd.lhs ≠ .inp k ∧ gd.rhs ≠ .inp k ∧
      gd.lhs ≠ .inp v ∧ gd.rhs ≠ .inp v) :
    ∀ prior : List Bool,
      runCircuitAux x prior rest = runCircuitAux y prior rest := by
  have hgate : ∀ gd : GateDef, gd ∈ rest → ∀ prior : List Bool,
      evalGate gd.fn (getWire x prior gd.lhs)
          (getWire x prior gd.rhs) =
        evalGate gd.fn (getWire y prior gd.lhs)
          (getWire y prior gd.rhs) := by
    intro gd hmem prior
    have hgd := hcut gd hmem
    have hl := getWire_eq_of_two_raw_cut_early
      x y k v hx prior gd.lhs hgd.1 hgd.2.2.1
    have hr := getWire_eq_of_two_raw_cut_early
      x y k v hx prior gd.rhs hgd.2.1 hgd.2.2.2
    rw [hl, hr]
  exact runCircuitAux_eq_of_gatewise rest x y hgate

private theorem circuitOutput_eq_of_three_gate_pair_mask_early
    (first middle third : GateDef) (rest : Circuit)
    (x y : Nat → Bool) (k v : Nat)
    (hx : ∀ i : Nat, i ≠ k → i ≠ v → x i = y i)
    (hcut : ∀ gd : GateDef, gd ∈ rest →
      gd.lhs ≠ .inp k ∧ gd.rhs ≠ .inp k ∧
      gd.lhs ≠ .inp v ∧ gd.rhs ≠ .inp v)
    (hfirst :
      evalGate first.fn (getWire x [] first.lhs)
          (getWire x [] first.rhs) =
        evalGate first.fn (getWire y [] first.lhs)
          (getWire y [] first.rhs))
    (hmid :
      let a := evalGate first.fn (getWire x [] first.lhs)
        (getWire x [] first.rhs)
      let b := evalGate first.fn (getWire y [] first.lhs)
        (getWire y [] first.rhs)
      evalGate middle.fn (getWire x [a] middle.lhs)
          (getWire x [a] middle.rhs) =
        evalGate middle.fn (getWire y [b] middle.lhs)
          (getWire y [b] middle.rhs))
    (hthird :
      let a := evalGate first.fn (getWire x [] first.lhs)
        (getWire x [] first.rhs)
      let b := evalGate first.fn (getWire y [] first.lhs)
        (getWire y [] first.rhs)
      let m := evalGate middle.fn (getWire x [a] middle.lhs)
        (getWire x [a] middle.rhs)
      let n := evalGate middle.fn (getWire y [b] middle.lhs)
        (getWire y [b] middle.rhs)
      evalGate third.fn (getWire x [a, m] third.lhs)
          (getWire x [a, m] third.rhs) =
        evalGate third.fn (getWire y [b, n] third.lhs)
          (getWire y [b, n] third.rhs)) :
    circuitOutput (first :: middle :: third :: rest) x =
      circuitOutput (first :: middle :: third :: rest) y := by
  let ax := evalGate first.fn (getWire x [] first.lhs)
    (getWire x [] first.rhs)
  let ay := evalGate first.fn (getWire y [] first.lhs)
    (getWire y [] first.rhs)
  let mx := evalGate middle.fn (getWire x [ax] middle.lhs)
    (getWire x [ax] middle.rhs)
  let my := evalGate middle.fn (getWire y [ay] middle.lhs)
    (getWire y [ay] middle.rhs)
  let tx := evalGate third.fn (getWire x [ax, mx] third.lhs)
    (getWire x [ax, mx] third.rhs)
  let ty := evalGate third.fn (getWire y [ay, my] third.lhs)
    (getWire y [ay, my] third.rhs)
  have ha : ax = ay := hfirst
  have hm : mx = my := hmid
  have ht : tx = ty := hthird
  have htail := runCircuitAux_eq_of_two_raw_suffix_cut_early
    rest x y k v hx hcut [ay, my, ty]
  unfold circuitOutput
  change (ax :: mx :: tx :: runCircuitAux x [ax, mx, tx] rest).getLastD false =
    (ay :: my :: ty :: runCircuitAux y [ay, my, ty] rest).getLastD false
  rw [ha, hm, ht, htail]

private theorem circuitOutput_eq_of_blocked_gate_two_raw_v_source
    (first middle third : GateDef) (rest : Circuit)
    (x y : Nat → Bool) {u w k v : Nat} {zb rb a b cc : Bool}
    (huk : u ≠ k) (huv : u ≠ v)
    (hwk : w ≠ k) (hwv : w ≠ v)
    (hx : ∀ i : Nat, i ≠ k → i ≠ v → x i = y i)
    (hfirstFn : first.fn = .xorLike zb)
    (hfirstShape :
      (first.lhs = .inp k ∧ first.rhs = .inp v) ∨
      (first.lhs = .inp v ∧ first.rhs = .inp k))
    (hfirstPair : evalGate (.xorLike zb) (x k) (x v) =
      evalGate (.xorLike zb) (y k) (y v))
    (hmFn : middle.fn = .xorLike rb)
    (hmShape :
      (middle.lhs = .inp u ∧ middle.rhs = .inp w) ∨
      (middle.lhs = .inp w ∧ middle.rhs = .inp u))
    (htFn : third.fn = .andLike a b cc)
    (htShapeBlock :
      ((third.lhs = .inp v ∧ third.rhs = .gate 1) ∧
        evalGate (.xorLike rb) (x u) (x w) = b) ∨
      ((third.lhs = .gate 1 ∧ third.rhs = .inp v) ∧
        evalGate (.xorLike rb) (x u) (x w) = a))
    (hcut : ∀ gd : GateDef, gd ∈ rest →
      gd.lhs ≠ .inp k ∧ gd.rhs ≠ .inp k ∧
      gd.lhs ≠ .inp v ∧ gd.rhs ≠ .inp v) :
    circuitOutput (first :: middle :: third :: rest) x =
      circuitOutput (first :: middle :: third :: rest) y := by
  let ax := evalGate first.fn (getWire x [] first.lhs)
    (getWire x [] first.rhs)
  let ay := evalGate first.fn (getWire y [] first.lhs)
    (getWire y [] first.rhs)
  let mx := evalGate middle.fn (getWire x [ax] middle.lhs)
    (getWire x [ax] middle.rhs)
  let my := evalGate middle.fn (getWire y [ay] middle.lhs)
    (getWire y [ay] middle.rhs)
  let tx := evalGate third.fn (getWire x [ax, mx] third.lhs)
    (getWire x [ax, mx] third.rhs)
  let ty := evalGate third.fn (getWire y [ay, my] third.lhs)
    (getWire y [ay, my] third.rhs)
  have hxu : x u = y u := hx u huk huv
  have hxw : x w = y w := hx w hwk hwv
  have hfirst : ax = ay := by
    rcases hfirstShape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simpa only [ax, ay, hfirstFn, hl, hr, getWire] using hfirstPair
    · have hswap :
        evalGate (.xorLike zb) (x v) (x k) =
          evalGate (.xorLike zb) (y v) (y k) := by
        calc
          evalGate (.xorLike zb) (x v) (x k) =
              evalGate (.xorLike zb) (x k) (x v) := xorLike_comm_at zb _ _
          _ = evalGate (.xorLike zb) (y k) (y v) := hfirstPair
          _ = evalGate (.xorLike zb) (y v) (y k) := xorLike_comm_at zb _ _
      simpa only [ax, ay, hfirstFn, hl, hr, getWire] using hswap
  have hmX : mx = evalGate (.xorLike rb) (x u) (x w) := by
    rcases hmShape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp only [mx, hmFn, hl, hr, getWire]
    · simpa only [mx, hmFn, hl, hr, getWire] using xorLike_comm_at rb _ _
  have hmY : my = evalGate (.xorLike rb) (y u) (y w) := by
    rcases hmShape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp only [my, hmFn, hl, hr, getWire]
    · simpa only [my, hmFn, hl, hr, getWire] using xorLike_comm_at rb _ _
  have hmid : mx = my := by rw [hmX, hmY, hxu, hxw]
  have hblockY (z : Bool)
      (hblockX : evalGate (.xorLike rb) (x u) (x w) = z) :
      evalGate (.xorLike rb) (y u) (y w) = z := by
    calc
      evalGate (.xorLike rb) (y u) (y w) =
          evalGate (.xorLike rb) (x u) (x w) := by rw [hxu, hxw]
      _ = z := hblockX
  have hthird : tx = ty := by
    rcases htShapeBlock with ⟨⟨hl, hr⟩, hblock⟩ |
      ⟨⟨hl, hr⟩, hblock⟩
    · change
        evalGate third.fn (getWire x [ax, mx] third.lhs)
          (getWire x [ax, mx] third.rhs) =
        evalGate third.fn (getWire y [ay, my] third.lhs)
          (getWire y [ay, my] third.rhs)
      rw [htFn, hl, hr]
      change evalGate (.andLike a b cc) (x v) mx =
        evalGate (.andLike a b cc) (y v) my
      rw [hmX, hmY, hblock, hblockY b hblock]
      exact (andLike_blocked_rhs a b cc (x v)).trans
        (andLike_blocked_rhs a b cc (y v)).symm
    · change
        evalGate third.fn (getWire x [ax, mx] third.lhs)
          (getWire x [ax, mx] third.rhs) =
        evalGate third.fn (getWire y [ay, my] third.lhs)
          (getWire y [ay, my] third.rhs)
      rw [htFn, hl, hr]
      change evalGate (.andLike a b cc) mx (x v) =
        evalGate (.andLike a b cc) my (y v)
      rw [hmX, hmY, hblock, hblockY a hblock]
      exact (andLike_blocked_lhs a b cc (x v)).trans
        (andLike_blocked_lhs a b cc (y v)).symm
  exact circuitOutput_eq_of_three_gate_pair_mask_early
    first middle third rest x y k v hx hcut hfirst hmid hthird

private def gateTwoPairBase (w : Nat) (b : Bool) : Nat → Bool :=
  fun q => if q = w then b else false

private def gateTwoPairRaised (w k v : Nat) (b : Bool) : Nat → Bool :=
  fun q => if q = k ∨ q = v then true else gateTwoPairBase w b q

private theorem gateTwoPairBase_weight
    {w : Nat} (hw : w < 4) (b : Bool) :
    popcountBelow 4 (gateTwoPairBase w b) = if b then 1 else 0 := by
  have hwCases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rw [L4R9PortLower.popcountBelow4]
  rcases hwCases with rfl | rfl | rfl | rfl <;>
    cases b <;> simp [gateTwoPairBase]

private theorem gateTwoPairRaised_weight
    {w k v : Nat} (hw : w < 4) (hk : k < 4) (hv : v < 4)
    (hwk : w ≠ k) (hwv : w ≠ v) (hkv : k ≠ v) (b : Bool) :
    popcountBelow 4 (gateTwoPairRaised w k v b) = if b then 3 else 2 := by
  have hwCases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have hvCases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rw [L4R9PortLower.popcountBelow4]
  rcases hwCases with rfl | rfl | rfl | rfl <;>
    rcases hkCases with rfl | rfl | rfl | rfl <;>
    rcases hvCases with rfl | rfl | rfl | rfl <;>
    cases b <;> simp_all [gateTwoPairRaised, gateTwoPairBase]

private theorem MOD40_pair_flip_root_block_eq_off
    {u w k v : Nat}
    (hw : w < 4) (hk : k < 4) (hv : v < 4)
    (huw : u ≠ w)
    (hwk : w ≠ k) (hwv : w ≠ v) (hkv : k ≠ v)
    (rootBias block : Bool) :
    ∃ x y : Nat → Bool,
      (∀ i : Nat, i ≠ k → i ≠ v → x i = y i) ∧
      evalGate (.xorLike rootBias) (x u) (x w) = block ∧
      (∀ zeroBias : Bool,
        evalGate (.xorLike zeroBias) (x k) (x v) =
          evalGate (.xorLike zeroBias) (y k) (y v)) ∧
      MOD 3 0 4 x ≠ MOD 3 0 4 y := by
  let phase := xor block rootBias
  let x := gateTwoPairBase w phase
  let y := gateTwoPairRaised w k v phase
  have hEqOff : ∀ i : Nat, i ≠ k → i ≠ v → x i = y i := by
    intro i hik hiv
    simp [x, y, gateTwoPairRaised, hik, hiv]
  have hxu : x u = false := by simp [x, gateTwoPairBase, huw]
  have hxw : x w = phase := by simp [x, gateTwoPairBase]
  have hxk : x k = false := by simp [x, gateTwoPairBase, hwk.symm]
  have hxv : x v = false := by simp [x, gateTwoPairBase, hwv.symm]
  have hyk : y k = true := by simp [y, gateTwoPairRaised]
  have hyv : y v = true := by simp [y, gateTwoPairRaised]
  have hRoot : evalGate (.xorLike rootBias) (x u) (x w) = block := by
    rw [hxu, hxw]
    cases block <;> cases rootBias <;> rfl
  have hZero : ∀ zeroBias : Bool,
      evalGate (.xorLike zeroBias) (x k) (x v) =
        evalGate (.xorLike zeroBias) (y k) (y v) := by
    intro zeroBias
    rw [hxk, hxv, hyk, hyv]
    cases zeroBias <;> rfl
  have hxwt : popcountBelow 4 x = if phase then 1 else 0 :=
    gateTwoPairBase_weight hw phase
  have hywt : popcountBelow 4 y = if phase then 3 else 2 :=
    gateTwoPairRaised_weight hw hk hv hwk hwv hkv phase
  have hMOD : MOD 3 0 4 x ≠ MOD 3 0 4 y := by
    cases hphase : phase
    · have hxmod : MOD 3 0 4 x = true := by simp [MOD, hxwt, hphase]
      have hymod : MOD 3 0 4 y = false := by simp [MOD, hywt, hphase]
      intro heq
      have hbad : (true : Bool) = false := hxmod.symm.trans (heq.trans hymod)
      cases hbad
    · have hxmod : MOD 3 0 4 x = false := by simp [MOD, hxwt, hphase]
      have hymod : MOD 3 0 4 y = true := by simp [MOD, hywt, hphase]
      intro heq
      have hbad : (false : Bool) = true := hxmod.symm.trans (heq.trans hymod)
      cases hbad
  exact ⟨x, y, hEqOff, hRoot, hZero, hMOD⟩

private def gateTwoSingleBase (w v : Nat) (b : Bool) : Nat → Bool :=
  fun q => if q = w ∨ q = v then b else false

private def gateTwoSingleRaised (w v k : Nat) (b : Bool) : Nat → Bool :=
  fun q => if q = k then true else gateTwoSingleBase w v b q

private theorem gateTwoSingleBase_weight
    {w v : Nat} (hw : w < 4) (hv : v < 4) (hwv : w ≠ v)
    (b : Bool) :
    popcountBelow 4 (gateTwoSingleBase w v b) = if b then 2 else 0 := by
  have hwCases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  have hvCases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rw [L4R9PortLower.popcountBelow4]
  rcases hwCases with rfl | rfl | rfl | rfl <;>
    rcases hvCases with rfl | rfl | rfl | rfl <;>
    cases b <;> simp_all [gateTwoSingleBase]

private theorem gateTwoSingleRaised_weight
    {w v k : Nat} (hw : w < 4) (hv : v < 4) (hk : k < 4)
    (hwv : w ≠ v) (hwk : w ≠ k) (hvk : v ≠ k) (b : Bool) :
    popcountBelow 4 (gateTwoSingleRaised w v k b) = if b then 3 else 1 := by
  have hwCases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  have hvCases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rw [L4R9PortLower.popcountBelow4]
  rcases hwCases with rfl | rfl | rfl | rfl <;>
    rcases hvCases with rfl | rfl | rfl | rfl <;>
    rcases hkCases with rfl | rfl | rfl | rfl <;>
    cases b <;> simp_all [gateTwoSingleRaised, gateTwoSingleBase]

private theorem MOD40_single_flip_root_block_eq_off
    {u w k v : Nat}
    (hw : w < 4) (hk : k < 4) (hv : v < 4)
    (huw : u ≠ w) (huv : u ≠ v)
    (hwk : w ≠ k) (hwv : w ≠ v) (hkv : k ≠ v)
    (rootBias block : Bool) :
    ∃ x y : Nat → Bool,
      (∀ i : Nat, i ≠ k → x i = y i) ∧
      evalGate (.xorLike rootBias) (x u) (x w) = block ∧
      MOD 3 0 4 x ≠ MOD 3 0 4 y := by
  let phase := xor block rootBias
  let x := gateTwoSingleBase w v phase
  let y := gateTwoSingleRaised w v k phase
  have hEqOff : ∀ i : Nat, i ≠ k → x i = y i := by
    intro i hik
    simp [x, y, gateTwoSingleRaised, hik]
  have hxu : x u = false := by
    simp [x, gateTwoSingleBase, huw, huv]
  have hxw : x w = phase := by simp [x, gateTwoSingleBase]
  have hxk : x k = false := by simp [x, gateTwoSingleBase, hwk.symm, hkv]
  have hRoot : evalGate (.xorLike rootBias) (x u) (x w) = block := by
    rw [hxu, hxw]
    cases block <;> cases rootBias <;> rfl
  have hxwt : popcountBelow 4 x = if phase then 2 else 0 :=
    gateTwoSingleBase_weight hw hv hwv phase
  have hywt : popcountBelow 4 y = if phase then 3 else 1 :=
    gateTwoSingleRaised_weight hw hv hk hwv hwk hkv.symm phase
  have hMOD : MOD 3 0 4 x ≠ MOD 3 0 4 y := by
    cases hphase : phase
    · have hxmod : MOD 3 0 4 x = true := by simp [MOD, hxwt, hphase]
      have hymod : MOD 3 0 4 y = false := by simp [MOD, hywt, hphase]
      intro heq
      have hbad : (true : Bool) = false := hxmod.symm.trans (heq.trans hymod)
      cases hbad
    · have hxmod : MOD 3 0 4 x = false := by simp [MOD, hxwt, hphase]
      have hymod : MOD 3 0 4 y = true := by simp [MOD, hywt, hphase]
      intro heq
      have hbad : (false : Bool) = true := hxmod.symm.trans (heq.trans hymod)
      cases hbad
  exact ⟨x, y, hEqOff, hRoot, hMOD⟩

private theorem member_of_three_gate_suffix_has_position
    (first middle third : GateDef) (rest : Circuit)
    (gd : GateDef) (hmem : gd ∈ rest) :
    ∃ q : Nat, 3 ≤ q ∧ q <
      (first :: middle :: third :: rest).length ∧
      (first :: middle :: third :: rest).getD q GATE_DEFAULT = gd := by
  have hmember : ∀ (xs : Circuit) (d : GateDef), d ∈ xs →
      ∃ q : Nat, q < xs.length ∧ xs.getD q GATE_DEFAULT = d := by
    intro xs
    induction xs with
    | nil => intro d hd; cases hd
    | cons head tail ih =>
        intro d hd
        rcases List.mem_cons.mp hd with hhead | htail
        · subst d
          exact ⟨0, by simp, by simp⟩
        · obtain ⟨q, hq, hget⟩ := ih d htail
          refine ⟨q + 1, by simp; omega, ?_⟩
          simpa [List.getD] using hget
  obtain ⟨q, hq, hget⟩ := hmember rest gd hmem
  refine ⟨q + 3, by omega, by simp; omega, ?_⟩
  simpa [List.getD] using hget

private theorem blocked_gate_two_zero_source_suffix_cut
    (first middle third : GateDef) (rest : Circuit) (k : Nat)
    (hkDeg : inpOutDeg (first :: middle :: third :: rest) k = 1)
    (hzeroDeg : gateOutDeg (first :: middle :: third :: rest) 0 = 1)
    (hzeroReadsK : first.lhs = .inp k ∨ first.rhs = .inp k)
    (hthirdReadsZero : third.lhs = .gate 0 ∨ third.rhs = .gate 0) :
    ∀ gd : GateDef, gd ∈ rest →
      gd.lhs ≠ .gate 0 ∧ gd.rhs ≠ .gate 0 ∧
      gd.lhs ≠ .inp k ∧ gd.rhs ≠ .inp k := by
  let c : Circuit := first :: middle :: third :: rest
  have hzeroC : 0 < c.length := by simp [c]
  have htwoC : 2 < c.length := by simp [c]
  have hzeroK :
      (c.getD 0 GATE_DEFAULT).lhs = .inp k ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp k := by
    simpa [c] using hzeroReadsK
  have htwoZero : ReadsGateAt c 2 0 := by
    unfold ReadsGateAt
    simpa [c] using hthirdReadsZero
  intro gd hmem
  obtain ⟨q, hqThree, hqC, hqGet⟩ :=
    member_of_three_gate_suffix_has_position first middle third rest gd hmem
  have hq : q < c.length := by simpa [c] using hqC
  have hqGet' : c.getD q GATE_DEFAULT = gd := by simpa [c] using hqGet
  have hNoK :
      (c.getD q GATE_DEFAULT).lhs ≠ .inp k ∧
      (c.getD q GATE_DEFAULT).rhs ≠ .inp k := by
    constructor
    · intro hread
      have hreader := R1Star.inp_reader_unique_of_outDeg_one
        c k 0 q hkDeg hzeroC hq hzeroK (Or.inl hread)
      omega
    · intro hread
      have hreader := R1Star.inp_reader_unique_of_outDeg_one
        c k 0 q hkDeg hzeroC hq hzeroK (Or.inr hread)
      omega
  have hNoZero :
      (c.getD q GATE_DEFAULT).lhs ≠ .gate 0 ∧
      (c.getD q GATE_DEFAULT).rhs ≠ .gate 0 := by
    constructor
    · intro hread
      have hreader := R1Star.gate_reader_unique_of_outDeg_one
        c 0 2 q hzeroDeg htwoC hq htwoZero (Or.inl hread)
      omega
    · intro hread
      have hreader := R1Star.gate_reader_unique_of_outDeg_one
        c 0 2 q hzeroDeg htwoC hq htwoZero (Or.inr hread)
      omega
  rw [hqGet'] at hNoK hNoZero
  exact ⟨hNoZero.1, hNoZero.2, hNoK.1, hNoK.2⟩

private theorem blocked_gate_two_raw_v_suffix_cut
    (first middle third : GateDef) (rest : Circuit) (k v : Nat)
    (hkDeg : inpOutDeg (first :: middle :: third :: rest) k = 1)
    (hvDeg : inpOutDeg (first :: middle :: third :: rest) v = 2)
    (hfirstReadsK : first.lhs = .inp k ∨ first.rhs = .inp k)
    (hfirstReadsV : first.lhs = .inp v ∨ first.rhs = .inp v)
    (hthirdReadsV : third.lhs = .inp v ∨ third.rhs = .inp v) :
    ∀ gd : GateDef, gd ∈ rest →
      gd.lhs ≠ .inp k ∧ gd.rhs ≠ .inp k ∧
      gd.lhs ≠ .inp v ∧ gd.rhs ≠ .inp v := by
  let c : Circuit := first :: middle :: third :: rest
  have hzeroC : 0 < c.length := by simp [c]
  have htwoC : 2 < c.length := by simp [c]
  have hzeroK :
      (c.getD 0 GATE_DEFAULT).lhs = .inp k ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp k := by
    simpa [c] using hfirstReadsK
  have hzeroV :
      (c.getD 0 GATE_DEFAULT).lhs = .inp v ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp v := by
    simpa [c] using hfirstReadsV
  have htwoV :
      (c.getD 2 GATE_DEFAULT).lhs = .inp v ∨
      (c.getD 2 GATE_DEFAULT).rhs = .inp v := by
    simpa [c] using hthirdReadsV
  have hzeroVB := R1Star.refsInpB_true_of_reads _ _ hzeroV
  have htwoVB := R1Star.refsInpB_true_of_reads _ _ htwoV
  intro gd hmem
  obtain ⟨q, hqThree, hqC, hqGet⟩ :=
    member_of_three_gate_suffix_has_position first middle third rest gd hmem
  have hq : q < c.length := by simpa [c] using hqC
  have hqGet' : c.getD q GATE_DEFAULT = gd := by simpa [c] using hqGet
  have hNoK :
      (c.getD q GATE_DEFAULT).lhs ≠ .inp k ∧
      (c.getD q GATE_DEFAULT).rhs ≠ .inp k := by
    constructor
    · intro hread
      have hreader := R1Star.inp_reader_unique_of_outDeg_one
        c k 0 q hkDeg hzeroC hq hzeroK (Or.inl hread)
      omega
    · intro hread
      have hreader := R1Star.inp_reader_unique_of_outDeg_one
        c k 0 q hkDeg hzeroC hq hzeroK (Or.inr hread)
      omega
  have hNoV :
      (c.getD q GATE_DEFAULT).lhs ≠ .inp v ∧
      (c.getD q GATE_DEFAULT).rhs ≠ .inp v := by
    constructor
    · intro hread
      have hqReads := R1Star.refsInpB_true_of_reads _ _ (Or.inl hread)
      have hreader := degree_two_readers_exhausted
        c v 0 2 q hvDeg hzeroC hzeroVB htwoC (by omega)
        htwoVB hq (by simpa [c, hqGet] using hqReads)
      rcases hreader with hqZero | hqTwo <;> omega
    · intro hread
      have hqReads := R1Star.refsInpB_true_of_reads _ _ (Or.inr hread)
      have hreader := degree_two_readers_exhausted
        c v 0 2 q hvDeg hzeroC hzeroVB htwoC (by omega)
        htwoVB hq (by simpa [c, hqGet] using hqReads)
      rcases hreader with hqZero | hqTwo <;> omega
  rw [hqGet'] at hNoK hNoV
  exact ⟨hNoK.1, hNoK.2, hNoV.1, hNoV.2⟩

theorem MOD40_gate_two_zero_source_impossible_of_actual_degrees
    (first middle third : GateDef) (rest : Circuit)
    (hcomp : ∀ x : Nat → Bool,
      circuitOutput (first :: middle :: third :: rest) x = MOD 3 0 4 x)
    {u w k v : Nat} {rb a b cc : Bool}
    (hw : w < 4) (hk : k < 4) (hv : v < 4)
    (huw : u ≠ w) (huk : u ≠ k) (huv : u ≠ v)
    (hwk : w ≠ k) (hwv : w ≠ v) (hkv : k ≠ v)
    (hkDeg : inpOutDeg (first :: middle :: third :: rest) k = 1)
    (hzeroDeg : gateOutDeg (first :: middle :: third :: rest) 0 = 1)
    (hfirstReadsK : first.lhs = .inp k ∨ first.rhs = .inp k)
    (hmFn : middle.fn = .xorLike rb)
    (hmShape :
      (middle.lhs = .inp u ∧ middle.rhs = .inp w) ∨
      (middle.lhs = .inp w ∧ middle.rhs = .inp u))
    (htFn : third.fn = .andLike a b cc)
    (htShape :
      (third.lhs = .gate 0 ∧ third.rhs = .gate 1) ∨
      (third.lhs = .gate 1 ∧ third.rhs = .gate 0)) : False := by
  have hthirdReadsZero : third.lhs = .gate 0 ∨ third.rhs = .gate 0 := by
    rcases htShape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hcut := blocked_gate_two_zero_source_suffix_cut
    first middle third rest k hkDeg hzeroDeg hfirstReadsK
    hthirdReadsZero
  rcases htShape with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · obtain ⟨x, y, hxy, hblock, hMOD⟩ :=
      MOD40_single_flip_root_block_eq_off
        hw hk hv huw huv hwk hwv hkv rb b
    have heq := circuitOutput_eq_of_blocked_gate_two_zero_source
      first middle third rest x y huk hwk hxy hmFn hmShape htFn
      (Or.inl ⟨⟨hl, hr⟩, hblock⟩) hcut
    exact hMOD ((hcomp x).symm.trans (heq.trans (hcomp y)))
  · obtain ⟨x, y, hxy, hblock, hMOD⟩ :=
      MOD40_single_flip_root_block_eq_off
        hw hk hv huw huv hwk hwv hkv rb a
    have heq := circuitOutput_eq_of_blocked_gate_two_zero_source
      first middle third rest x y huk hwk hxy hmFn hmShape htFn
      (Or.inr ⟨⟨hl, hr⟩, hblock⟩) hcut
    exact hMOD ((hcomp x).symm.trans (heq.trans (hcomp y)))

theorem MOD40_gate_two_raw_v_source_impossible_of_actual_degrees
    (first middle third : GateDef) (rest : Circuit)
    (hcomp : ∀ x : Nat → Bool,
      circuitOutput (first :: middle :: third :: rest) x = MOD 3 0 4 x)
    {u w k v : Nat} {zb rb a b cc : Bool}
    (hw : w < 4) (hk : k < 4) (hv : v < 4)
    (huw : u ≠ w) (huk : u ≠ k) (huv : u ≠ v)
    (hwk : w ≠ k) (hwv : w ≠ v) (hkv : k ≠ v)
    (hkDeg : inpOutDeg (first :: middle :: third :: rest) k = 1)
    (hvDeg : inpOutDeg (first :: middle :: third :: rest) v = 2)
    (hfirstFn : first.fn = .xorLike zb)
    (hfirstShape :
      (first.lhs = .inp k ∧ first.rhs = .inp v) ∨
      (first.lhs = .inp v ∧ first.rhs = .inp k))
    (hmFn : middle.fn = .xorLike rb)
    (hmShape :
      (middle.lhs = .inp u ∧ middle.rhs = .inp w) ∨
      (middle.lhs = .inp w ∧ middle.rhs = .inp u))
    (htFn : third.fn = .andLike a b cc)
    (htShape :
      (third.lhs = .inp v ∧ third.rhs = .gate 1) ∨
      (third.lhs = .gate 1 ∧ third.rhs = .inp v)) : False := by
  have hfirstReadsK : first.lhs = .inp k ∨ first.rhs = .inp k := by
    rcases hfirstShape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hfirstReadsV : first.lhs = .inp v ∨ first.rhs = .inp v := by
    rcases hfirstShape with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  have hthirdReadsV : third.lhs = .inp v ∨ third.rhs = .inp v := by
    rcases htShape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hcut := blocked_gate_two_raw_v_suffix_cut
    first middle third rest k v hkDeg hvDeg hfirstReadsK hfirstReadsV hthirdReadsV
  rcases htShape with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · obtain ⟨x, y, hxy, hblock, hzero, hMOD⟩ :=
      MOD40_pair_flip_root_block_eq_off
        hw hk hv huw hwk hwv hkv rb b
    have heq := circuitOutput_eq_of_blocked_gate_two_raw_v_source
      first middle third rest x y huk huv hwk hwv hxy
      hfirstFn hfirstShape (hzero zb) hmFn hmShape htFn
      (Or.inl ⟨⟨hl, hr⟩, hblock⟩) hcut
    exact hMOD ((hcomp x).symm.trans (heq.trans (hcomp y)))
  · obtain ⟨x, y, hxy, hblock, hzero, hMOD⟩ :=
      MOD40_pair_flip_root_block_eq_off
        hw hk hv huw hwk hwv hkv rb a
    have heq := circuitOutput_eq_of_blocked_gate_two_raw_v_source
      first middle third rest x y huk huv hwk hwv hxy
      hfirstFn hfirstShape (hzero zb) hmFn hmShape htFn
      (Or.inr ⟨⟨hl, hr⟩, hblock⟩) hcut
    exact hMOD ((hcomp x).symm.trans (heq.trans (hcomp y)))

/-- The progress24 blocked-cofactor argument closes the entire
nonzero-reader AND-source branch.  Gate two is forced to be AND by the
retained XOR budget, and each of its two actual source forms contradicts
MOD40 after evaluating the real prefix and then inducting over its suffix. -/
theorem nonzero_actual_xor_and_source_branch_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {root s g u w k v : Nat} {rb sb zb a b cc : Bool}
    (hroot : root + 1 < c.length) (hrootPos : 0 < root)
    (hs : s < c.length) (hrootNeS : root ≠ s) (hsNeZero : s ≠ 0)
    (hgs : g < s)
    (hu : u < 4) (hw : w < 4) (hk : k < 4) (hv : v < 4)
    (huw : u ≠ w) (huk : u ≠ k) (huv : u ≠ v)
    (hwk : w ≠ k) (hvw : v ≠ w) (hvk : v ≠ k)
    (huDeg : inpOutDeg c u = 2)
    (hwDeg : inpOutDeg c w = 1) (hkDeg : inpOutDeg c k = 1)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike rb)
    (hsFn : (c.getD s GATE_DEFAULT).fn = .xorLike sb)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = .xorLike zb)
    (hgFn : (c.getD g GATE_DEFAULT).fn = .andLike a b cc)
    (hrootU :
      (c.getD root GATE_DEFAULT).lhs = .inp u ∨
      (c.getD root GATE_DEFAULT).rhs = .inp u)
    (hrootW :
      (c.getD root GATE_DEFAULT).lhs = .inp w ∨
      (c.getD root GATE_DEFAULT).rhs = .inp w)
    (hsU :
      (c.getD s GATE_DEFAULT).lhs = .inp u ∨
      (c.getD s GATE_DEFAULT).rhs = .inp u)
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = .inp k ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = .inp k))
    (hfirst : ∀ p : Nat, ∀ a : Bool, p < root →
      (c.getD p GATE_DEFAULT).fn = GateFn.xorLike a →
      gateOutDeg c p = 1) : False := by
  obtain ⟨a2, b2, c2, htwoFn, hnormal⟩ :=
    nonzero_actual_xor_and_source_gate_two_operands_normal_form
      c hcan hroot hrootPos hs hrootNeS hsNeZero hgs
      hu hw hk hv huw huk huv hwk hvw hvk
      huDeg hwDeg hkDeg hrootFn hsFn hzeroFn hgFn
      hrootU hrootW hsU hzeroShape hfirst
  have hrootOne := (nonzero_actual_xor_and_source_root_eq_one
      c hcan hroot hrootPos hs hrootNeS hsNeZero hgs
      hu hw hk hv huw huk huv hwk hvw hvk
      huDeg hwDeg hkDeg hrootFn hsFn hzeroFn hgFn
      hrootU hrootW hsU hzeroShape hfirst).1
  have hrootShape :
      ((c.getD 1 GATE_DEFAULT).lhs = .inp u ∧
       (c.getD 1 GATE_DEFAULT).rhs = .inp w) ∨
      ((c.getD 1 GATE_DEFAULT).lhs = .inp w ∧
       (c.getD 1 GATE_DEFAULT).rhs = .inp u) := by
    have hru :
        (c.getD 1 GATE_DEFAULT).lhs = .inp u ∨
        (c.getD 1 GATE_DEFAULT).rhs = .inp u := by
      simpa [hrootOne] using hrootU
    have hrw :
        (c.getD 1 GATE_DEFAULT).lhs = .inp w ∨
        (c.getD 1 GATE_DEFAULT).rhs = .inp w := by
      simpa [hrootOne] using hrootW
    rcases hru with huL | huR
    · rcases hrw with hwL | hwR
      · have hbad : u = w := by
          injection huL.symm.trans hwL
        exact False.elim (huw hbad)
      · exact Or.inl ⟨huL, hwR⟩
    · rcases hrw with hwL | hwR
      · exact Or.inr ⟨hwL, huR⟩
      · have hbad : u = w := by
          injection huR.symm.trans hwR
        exact False.elim (huw hbad)
  have htwoC : 2 < c.length := by
    rw [hcan.1.2.2]
    omega
  have hzeroReadsK :
      (c.getD 0 GATE_DEFAULT).lhs = .inp k ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp k := by
    rcases hzeroShape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hzeroReadsV :
      (c.getD 0 GATE_DEFAULT).lhs = .inp v ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp v := by
    rcases hzeroShape with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  have hzeroDeg : gateOutDeg c 0 = 1 :=
    hfirst 0 zb hrootPos hzeroFn
  have hthree : 3 ≤ c.length := by rw [hcan.1.2.2]; omega
  have hdecomp : ∃ first middle third : GateDef, ∃ rest : Circuit,
      c = first :: middle :: third :: rest := by
    cases c with
    | nil => simp at hthree
    | cons first tail =>
      cases tail with
      | nil => simp at hthree
      | cons middle tail =>
        cases tail with
        | nil => simp at hthree
        | cons third rest => exact ⟨first, middle, third, rest, rfl⟩
  obtain ⟨first, middle, third, rest, hc⟩ := hdecomp
  subst c
  have hcomp : ∀ x : Nat → Bool,
      circuitOutput (first :: middle :: third :: rest) x = MOD 3 0 4 x :=
    hcan.1.2.1
  have hfirstFn : first.fn = .xorLike zb := by simpa using hzeroFn
  have hfirstShape :
      (first.lhs = .inp k ∧ first.rhs = .inp v) ∨
      (first.lhs = .inp v ∧ first.rhs = .inp k) := by simpa using hzeroShape
  have hmFn : middle.fn = .xorLike rb := by simpa [hrootOne] using hrootFn
  have hmShape :
      (middle.lhs = .inp u ∧ middle.rhs = .inp w) ∨
      (middle.lhs = .inp w ∧ middle.rhs = .inp u) := by
    simpa using hrootShape
  have htFn : third.fn = .andLike a2 b2 c2 := by simpa using htwoFn
  rcases hnormal with hraw | hzero
  · have hvUpper := L4SixGateActualSlack.canonical40_inputOutDeg_le_two
      (first :: middle :: third :: rest) hcan hv
    have hrawActual :
        (third.lhs = .inp v ∧ third.rhs = .gate 1) ∨
        (third.lhs = .gate 1 ∧ third.rhs = .inp v) := by
      simpa [hrootOne] using hraw
    have hvZero : 0 ∈ consumersOfInp (first :: middle :: third :: rest) v := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr (by omega),
        R1Star.refsInpB_true_of_reads _ _ hzeroReadsV⟩
    have hvTwoRead :
        ((first :: middle :: third :: rest).getD 2 GATE_DEFAULT).lhs = .inp v ∨
        ((first :: middle :: third :: rest).getD 2 GATE_DEFAULT).rhs = .inp v := by
      rcases hraw with h | h
      · exact Or.inl h.1
      · exact Or.inr h.2
    have hvTwo : 2 ∈ consumersOfInp (first :: middle :: third :: rest) v := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr htwoC,
        R1Star.refsInpB_true_of_reads _ _ hvTwoRead⟩
    have hvLower :
        2 ≤ inpOutDeg (first :: middle :: third :: rest) v := by
      have hlen := L4R1Counting.list_length_ge_two_of_mem_ne
        hvZero hvTwo (by omega)
      simpa [inpOutDeg, consumersOfInp] using hlen
    have hvDeg : inpOutDeg (first :: middle :: third :: rest) v = 2 := by
      omega
    exact MOD40_gate_two_raw_v_source_impossible_of_actual_degrees
      first middle third rest hcomp hw hk hv huw huk huv hwk hvw.symm hvk.symm
      hkDeg hvDeg hfirstFn hfirstShape hmFn hmShape htFn hrawActual
  · have hzeroActual :
        (third.lhs = .gate 0 ∧ third.rhs = .gate 1) ∨
        (third.lhs = .gate 1 ∧ third.rhs = .gate 0) := by
      simpa [hrootOne] using hzero
    exact MOD40_gate_two_zero_source_impossible_of_actual_degrees
      first middle third rest hcomp hw hk hv huw huk huv hwk hvw.symm hvk.symm
      hkDeg hzeroDeg hzeroReadsK hmFn hmShape htFn hzeroActual

theorem positive_root_xor_second_reader_nonzero_and_source_impossible
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c)
    {root i j u s g : Nat} {bias sBias a b cc : Bool}
    (hroot : root + 1 < c.length) (hrootPos : 0 < root)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hfirst : ∀ p : Nat, ∀ z : Bool, p < root →
      (c.getD p GATE_DEFAULT).fn = .xorLike z → gateOutDeg c p = 1)
    (hij : i ≠ j) (hi : i < 4) (hj : j < 4)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = .inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = .inp j)
    (hu : u < 4) (huLeaf : u = i ∨ u = j)
    (huDeg : inpOutDeg c u = 2)
    (hs : s < c.length) (hsNeRoot : s ≠ root) (hsNeZero : s ≠ 0)
    (hsReadsU : (c.getD s GATE_DEFAULT).lhs = .inp u ∨
      (c.getD s GATE_DEFAULT).rhs = .inp u)
    (hsFn : (c.getD s GATE_DEFAULT).fn = .xorLike sBias)
    (hsource :
      ((c.getD s GATE_DEFAULT).lhs = .inp u ∧
       (c.getD s GATE_DEFAULT).rhs = .gate g) ∨
      ((c.getD s GATE_DEFAULT).rhs = .inp u ∧
       (c.getD s GATE_DEFAULT).lhs = .gate g))
    (hgFn : (c.getD g GATE_DEFAULT).fn = .andLike a b cc) :
    False := by
  have hsplit :=
    positive_root_xor_second_reader_BX_one_gate0_bad_input_dichotomy
      c hcan hroot hrootPos hrootFn hrootDeg hfirst hij hi hj
      hrootL hrootR hu huLeaf huDeg hs hsNeRoot hsReadsU hsFn
  rcases hsplit with hzero | hexternal
  · exact hsNeZero hzero.1
  rcases hexternal with ⟨k, v, _hsNZ, hk, hki, hkj, hku,
      hkDeg, _hkBad, hv, hvi, hvj, hvk, hzeroShape⟩
  have hlocal :=
    L4R3ReplaceGateAt.WFFrom_getD_local 0 c hcan.1.1 s hs
  have hgRef : wireRefOk s (Wire.gate g) := by
    rcases hsource with h | h
    · have hr := hlocal.2
      rw [h.2] at hr
      simpa [wireRefOk] using hr
    · have hl := hlocal.1
      rw [h.2] at hl
      simpa [wireRefOk] using hl
  have hgs : g < s := by simpa [wireRefOk] using hgRef
  obtain ⟨zb, hzeroFn⟩ :=
    raw_gate_zero_is_xor c hnoAnd (by omega) hzeroShape
  have hrootNeS : root ≠ s := hsNeRoot.symm
  have hprofile :=
    positive_root_xor_second_reader_other_leaf_degree_one
      c hcan hroot hrootFn hrootDeg hi hj hij hrootL hrootR huLeaf huDeg
  rcases hprofile with ⟨hui, hwDeg⟩ | ⟨huj, hwDeg⟩
  · have huw : u ≠ j := by omega
    have huk : u ≠ k := by intro h; exact hku h.symm
    have huv : u ≠ v := by simpa [hui] using hvi.symm
    have hwk : j ≠ k := hkj.symm
    exact nonzero_actual_xor_and_source_branch_impossible
      c hcan hroot hrootPos hs hrootNeS hsNeZero hgs
      hu hj hk hv huw huk huv hwk hvj hvk
      huDeg hwDeg hkDeg hrootFn hsFn hzeroFn hgFn
      (Or.inl (by simpa [hui] using hrootL))
      (Or.inr hrootR) hsReadsU hzeroShape hfirst
  · have huw : u ≠ i := by omega
    have huk : u ≠ k := by intro h; exact hku h.symm
    have huv : u ≠ v := by simpa [huj] using hvj.symm
    have hwk : i ≠ k := hki.symm
    exact nonzero_actual_xor_and_source_branch_impossible
      c hcan hroot hrootPos hs hrootNeS hsNeZero hgs
      hu hi hk hv huw huk huv hwk hvi hvk
      huDeg hwDeg hkDeg hrootFn hsFn hzeroFn hgFn
      (Or.inr (by simpa [huj] using hrootR))
      (Or.inl hrootL) hsReadsU hzeroShape hfirst

/-- A nonzero actual XOR second reader is impossible: its earlier source is
either gate zero, which is eliminated by the three-input cut, or an AND gate,
which is eliminated by the blocked gate-two cofactors. -/
theorem positive_root_xor_second_reader_nonzero_impossible
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c)
    {root i j u s : Nat} {bias sBias : Bool}
    (hroot : root + 1 < c.length) (hrootPos : 0 < root)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hfirst : ∀ p : Nat, ∀ z : Bool, p < root →
      (c.getD p GATE_DEFAULT).fn = .xorLike z → gateOutDeg c p = 1)
    (hij : i ≠ j) (hi : i < 4) (hj : j < 4)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = .inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = .inp j)
    (hu : u < 4) (huLeaf : u = i ∨ u = j)
    (huDeg : inpOutDeg c u = 2)
    (hs : s < c.length) (hsNeRoot : s ≠ root) (hsNeZero : s ≠ 0)
    (hsReadsU : (c.getD s GATE_DEFAULT).lhs = .inp u ∨
      (c.getD s GATE_DEFAULT).rhs = .inp u)
    (hsFn : (c.getD s GATE_DEFAULT).fn = .xorLike sBias) :
    False := by
  obtain ⟨g, hgs, hsource, hcase⟩ :=
    positive_root_xor_second_reader_nonzero_source_zero_or_and
      c hcan hnoAnd hroot hrootPos hrootFn hrootDeg hfirst
      hij hi hj hrootL hrootR hu huLeaf huDeg
      hs hsNeRoot hsNeZero hsReadsU hsFn
  rcases hcase with hg0 | ⟨a, b, cc, hgFn⟩
  · have hsource0 :
        ((c.getD s GATE_DEFAULT).lhs = .inp u ∧
         (c.getD s GATE_DEFAULT).rhs = .gate 0) ∨
        ((c.getD s GATE_DEFAULT).lhs = .gate 0 ∧
         (c.getD s GATE_DEFAULT).rhs = .inp u) := by
      rcases hsource with h | h
      · exact Or.inl ⟨h.1, h.2.trans (congrArg Wire.gate hg0)⟩
      · exact Or.inr ⟨h.2.trans (congrArg Wire.gate hg0), h.1⟩
    exact positive_root_xor_second_reader_nonzero_gate_zero_source_impossible
      c hcan hnoAnd hroot hrootPos hrootFn hrootDeg hfirst
      hij hi hj hrootL hrootR hu huLeaf huDeg
      hs hsNeRoot hsNeZero hsReadsU hsFn hsource0
  · exact positive_root_xor_second_reader_nonzero_and_source_impossible
      c hcan hnoAnd hroot hrootPos hrootFn hrootDeg hfirst
      hij hi hj hrootL hrootR hu huLeaf huDeg
      hs hsNeRoot hsNeZero hsReadsU hsFn hsource hgFn

/-- Combining the nonzero-source contradiction with the degree frontier
forces the actual second reader to be gate zero, with the resulting exact
primary-degree profile. -/
theorem positive_root_xor_second_reader_forces_gate_zero_profile
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c)
    {root i j u s : Nat} {bias sBias : Bool}
    (hroot : root + 1 < c.length) (hrootPos : 0 < root)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hfirst : ∀ p : Nat, ∀ z : Bool, p < root →
      (c.getD p GATE_DEFAULT).fn = .xorLike z → gateOutDeg c p = 1)
    (hij : i ≠ j) (hi : i < 4) (hj : j < 4)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = .inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = .inp j)
    (hu : u < 4) (huLeaf : u = i ∨ u = j)
    (huDeg : inpOutDeg c u = 2)
    (hs : s < c.length) (hsNeRoot : s ≠ root)
    (hsReadsU : (c.getD s GATE_DEFAULT).lhs = .inp u ∨
      (c.getD s GATE_DEFAULT).rhs = .inp u)
    (hsFn : (c.getD s GATE_DEFAULT).fn = .xorLike sBias) :
    s = 0 ∧ BX c = 1 ∧ d1 c = 2 := by
  have hsZero : s = 0 := by
    by_cases hs0 : s = 0
    · exact hs0
    · exact False.elim
        (positive_root_xor_second_reader_nonzero_impossible
          c hcan hnoAnd hroot hrootPos hrootFn hrootDeg hfirst
          hij hi hj hrootL hrootR hu huLeaf huDeg
          hs hsNeRoot hs0 hsReadsU hsFn)
  have hprofile :=
    positive_root_xor_second_reader_forces_BX_one
      c hcan hroot hrootPos hrootFn hrootDeg hfirst
      hij hi hj hrootL hrootR hu huLeaf huDeg
      hs hsNeRoot hsReadsU hsFn
  exact ⟨hsZero, hprofile.1, hprofile.2⟩

/-- One provenance-preserving certificate for the surviving `s = 0`
two-leaf branch. It retains the root, both repeated inputs, the outside
degree-one bad input, and the actual second reader/source of its companion. -/
structure R4ZeroCompanionSourceFrontier40 (c : Circuit) where
  root : Nat
  i : Nat
  j : Nat
  u : Nat
  w : Nat
  k : Nat
  v : Nat
  q : Nat
  g : Nat
  rootBias : Bool
  zeroBias : Bool
  root_lt : root + 1 < c.length
  root_pos : 0 < root
  root_fn : (c.getD root GATE_DEFAULT).fn = .xorLike rootBias
  root_deg : gateOutDeg c root = 2
  bx_one : BX c = 1
  d1_two : d1 c = 2
  first : ∀ p : Nat, ∀ z : Bool, p < root →
    (c.getD p GATE_DEFAULT).fn = .xorLike z → gateOutDeg c p = 1
  i_lt : i < 4
  j_lt : j < 4
  ij_ne : i ≠ j
  root_l : (c.getD root GATE_DEFAULT).lhs = .inp i
  root_r : (c.getD root GATE_DEFAULT).rhs = .inp j
  u_lt : u < 4
  u_leaf : u = i ∨ u = j
  u_deg : inpOutDeg c u = 2
  w_lt : w < 4
  w_other : (u = i ∧ w = j) ∨ (u = j ∧ w = i)
  w_deg : inpOutDeg c w = 1
  k_lt : k < 4
  k_ne_i : k ≠ i
  k_ne_j : k ≠ j
  k_ne_u : k ≠ u
  k_deg : inpOutDeg c k = 1
  k_bad : Nonempty (R1Star.BadWitness c k)
  v_lt : v < 4
  v_ne_u : v ≠ u
  v_ne_w : v ≠ w
  v_ne_k : v ≠ k
  v_deg : inpOutDeg c v = 2
  zero_fn : (c.getD 0 GATE_DEFAULT).fn = .xorLike zeroBias
  zero_shape :
    ((c.getD 0 GATE_DEFAULT).lhs = .inp u ∧
     (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
    ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
     (c.getD 0 GATE_DEFAULT).rhs = .inp u)
  q_lt : q < c.length
  q_ne_zero : q ≠ 0
  q_ne_root : q ≠ root
  q_reads_v : (c.getD q GATE_DEFAULT).lhs = .inp v ∨
    (c.getD q GATE_DEFAULT).rhs = .inp v
  g_lt_q : g < q
  g_pos : 0 < g
  q_shape :
    ((c.getD q GATE_DEFAULT).lhs = .inp v ∧
     (c.getD q GATE_DEFAULT).rhs = .gate g) ∨
    ((c.getD q GATE_DEFAULT).lhs = .gate g ∧
     (c.getD q GATE_DEFAULT).rhs = .inp v)

/-- The positive-root subcase of the retained two-leaf escape certificate.
The root-zero branch needs a separate analysis. -/
def CertifiedPositiveEscapingTwoLeafFirstRoot40 (c : Circuit) : Prop :=
  ∃ root : Nat, ∃ bias : Bool, ∃ i j : Nat,
    root + 1 < c.length ∧ 0 < root ∧
    (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias ∧
    gateOutDeg c root = 2 ∧
    (∀ k : Nat, ∀ a : Bool, k < root →
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
      gateOutDeg c k = 1) ∧
    i < 4 ∧ j < 4 ∧ i ≠ j ∧
    (c.getD root GATE_DEFAULT).lhs = .inp i ∧
    (c.getD root GATE_DEFAULT).rhs = .inp j ∧
    (inpOutDeg c i = 2 ∨ inpOutDeg c j = 2)

/-- The root-zero leaf of the first-root residual, kept separate because the
positive-root second-reader lemmas do not apply at index zero. -/
def R4ZeroRootTwoLeafResidual40 (c : Circuit) : Prop :=
  ∃ bias : Bool, ∃ i j : Nat,
    gateOutDeg c 0 = 2 ∧
    (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike bias ∧
    i < 4 ∧ j < 4 ∧ i ≠ j ∧
    (c.getD 0 GATE_DEFAULT).lhs = .inp i ∧
    (c.getD 0 GATE_DEFAULT).rhs = .inp j ∧
    (inpOutDeg c i = 2 ∨ inpOutDeg c j = 2)

/-- Every certified two-leaf first root reduces to the actual zero-companion
frontier, after the nonzero second-reader branch is eliminated by the
integrated progress24 blocked-cofactor argument. -/
theorem canonical40_two_leaf_zero_companion_frontier
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c)
    (hcase : CertifiedPositiveEscapingTwoLeafFirstRoot40 c) :
    Nonempty (R4ZeroCompanionSourceFrontier40 c) := by
  obtain ⟨root, rootBias, i, j, hroot, hrootPos, hrootFn, hrootDeg, hfirst,
      hi, hj, hij, hrootL, hrootR, hEscape⟩ :=
    hcase
  rcases hEscape with huIsI | huIsJ
  · obtain ⟨s, sBias, hs, hsNeRoot, hsReadsU, hsFn⟩ :=
      positive_root_escaping_leaf_second_reader_is_xor
        c hcan hnoAnd hroot hrootPos hrootFn hrootDeg hfirst
        hij hrootL hrootR hi (Or.inl rfl) huIsI
    obtain ⟨hsZero, hBX, hd1⟩ :=
      positive_root_xor_second_reader_forces_gate_zero_profile
        c hcan hnoAnd hroot hrootPos hrootFn hrootDeg hfirst
        hij hi hj hrootL hrootR hi (Or.inl rfl) huIsI
        hs hsNeRoot hsReadsU hsFn
    have hzeroFn :
        (c.getD 0 GATE_DEFAULT).fn = .xorLike sBias := by
      simpa [hsZero] using hsFn
    have hred : GraphReduced 4 c :=
      L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
        0 (by omega) c hcan.1
    obtain ⟨a0, b0, ha0, hb0, hab0, hzeroL, hzeroR⟩ :=
      L4R4TwoInputGate.gate_zero_reads_two_inputs
        c hcan.1.1 hred (by omega)
    have hzeroReadsU :
        (c.getD 0 GATE_DEFAULT).lhs = .inp i ∨
        (c.getD 0 GATE_DEFAULT).rhs = .inp i := by
      simpa [hsZero] using hsReadsU
    obtain ⟨v, hv, hvNeU, hzeroShape, hvReadsZero⟩ :
        ∃ v : Nat, v < 4 ∧ v ≠ i ∧
          (((c.getD 0 GATE_DEFAULT).lhs = .inp i ∧
            (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
           ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
            (c.getD 0 GATE_DEFAULT).rhs = .inp i)) ∧
          ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∨
           (c.getD 0 GATE_DEFAULT).rhs = .inp v) := by
      rcases hzeroReadsU with hL | hR
      · have haEq : a0 = i := Wire.inp.inj (hzeroL.symm.trans hL)
        refine ⟨b0, hb0, ?_, Or.inl ⟨?_, hzeroR⟩, Or.inr hzeroR⟩
        · intro heq
          exact hab0 (haEq.trans heq.symm)
        · rw [haEq] at hzeroL
          exact hzeroL
      · have hbEq : b0 = i := Wire.inp.inj (hzeroR.symm.trans hR)
        refine ⟨a0, ha0, ?_, Or.inr ⟨hzeroL, ?_⟩, Or.inl hzeroL⟩
        · intro heq
          exact hab0 (heq.trans hbEq.symm)
        · rw [hbEq] at hzeroR
          exact hzeroR
    obtain ⟨k, hk, hki, hkj, hku, hkDeg, hkBad⟩ :=
      (positive_root_xor_second_reader_BX_one_has_named_outside_bad_input
        c hcan hroot hrootPos hrootFn hrootDeg hfirst
        hij hi hj hrootL hrootR hi (Or.inl rfl) huIsI
        hs hsNeRoot hsReadsU hsFn).2.2
    have hprofile :=
      positive_root_xor_second_reader_other_leaf_degree_one
        c hcan hroot hrootFn hrootDeg hi hj hij hrootL hrootR
        (Or.inl rfl) huIsI
    rcases hprofile with ⟨_, hwDeg⟩ | hImpossible
    · have hrootShape :
          ((c.getD root GATE_DEFAULT).lhs = .inp i ∧
           (c.getD root GATE_DEFAULT).rhs = .inp j) ∨
          ((c.getD root GATE_DEFAULT).lhs = .inp j ∧
           (c.getD root GATE_DEFAULT).rhs = .inp i) :=
        Or.inl ⟨hrootL, hrootR⟩
      have hvNeW : v ≠ j := by
        intro heq
        have hzReadW :
            (c.getD 0 GATE_DEFAULT).lhs = .inp j ∨
            (c.getD 0 GATE_DEFAULT).rhs = .inp j := by
          rcases hzeroShape with h | h
          · exact Or.inr (by simpa [heq] using h.2)
          · exact Or.inl (by simpa [heq] using h.1)
        have hzeroRoot : (0 : Nat) = root :=
          R1Star.inp_reader_unique_of_outDeg_one
            c j 0 root hwDeg (by omega) (by omega) hzReadW (Or.inr hrootR)
        omega
      obtain ⟨hvk, hvDeg, q, hq, hqNeZero, hqNeRoot, hqReadsV⟩ :=
        zero_companion_has_second_actual_reader
          (c := c) (root := root) (u := i) (v := v) (w := j) (k := k)
          hcan (by omega) hrootPos hi hv hj hk
          hvNeU hvNeW hij hku.symm hkj.symm
          huIsI hd1 hwDeg hkDeg hrootFn hzeroFn hrootShape hzeroShape
      have hrootShape' :
          ((c.getD root GATE_DEFAULT).lhs = .inp i ∧
           (c.getD root GATE_DEFAULT).rhs = .inp j) ∨
          ((c.getD root GATE_DEFAULT).lhs = .inp j ∧
           (c.getD root GATE_DEFAULT).rhs = .inp i) := hrootShape
      obtain ⟨g, hgq, hqShape⟩ :=
        zero_companion_actual_second_reader_has_gate_source
          (c := c) (root := root) (q := q) (u := i) (v := v)
          (w := j) (k := k) hcan hnoAnd (by omega) hrootPos
          hq hqNeZero hqNeRoot
          hi hv hj hk hvNeU.symm hij hku.symm hvNeW hvk hkj.symm
          (by omega) hwDeg hkDeg hd1 hrootFn hzeroFn hrootShape' hzeroShape
          hqReadsV
      have hqShape' :
          ((c.getD q GATE_DEFAULT).lhs = .inp v ∧
           (c.getD q GATE_DEFAULT).rhs = .gate g) ∨
          ((c.getD q GATE_DEFAULT).lhs = .gate g ∧
           (c.getD q GATE_DEFAULT).rhs = .inp v) := by
        rcases hqShape with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.2, h.1⟩
      have hgPos := zero_companion_actual_gate_source_positive
        c hcan hrootPos hfirst hq hi hv hzeroFn hzeroShape hgq hqShape'
      exact ⟨{
        root := root, i := i, j := j, u := i, w := j, k := k, v := v,
        q := q, g := g, rootBias := rootBias, zeroBias := sBias,
        root_lt := hroot, root_pos := by omega, root_fn := hrootFn,
        root_deg := hrootDeg, bx_one := hBX, d1_two := hd1,
        first := hfirst,
        i_lt := hi, j_lt := hj, ij_ne := hij, root_l := hrootL,
        root_r := hrootR, u_lt := hi, u_leaf := Or.inl rfl,
        u_deg := huIsI, w_lt := hj, w_other := Or.inl ⟨rfl, rfl⟩,
        w_deg := hwDeg, k_lt := hk, k_ne_i := hki, k_ne_j := hkj,
        k_ne_u := hku, k_deg := hkDeg, k_bad := hkBad,
        v_lt := hv, v_ne_u := hvNeU, v_ne_w := hvNeW, v_ne_k := hvk,
        v_deg := hvDeg, zero_fn := hzeroFn, zero_shape := hzeroShape,
        q_lt := hq, q_ne_zero := hqNeZero, q_ne_root := hqNeRoot,
        q_reads_v := hqReadsV, g_lt_q := hgq, g_pos := hgPos,
        q_shape := hqShape'
      }⟩
    · rcases hImpossible with ⟨huj, _⟩
      exact False.elim (hij huj)
  · obtain ⟨s, sBias, hs, hsNeRoot, hsReadsU, hsFn⟩ :=
      positive_root_escaping_leaf_second_reader_is_xor
        c hcan hnoAnd hroot (by omega) hrootFn hrootDeg hfirst
        hij hrootL hrootR hj (Or.inr rfl) huIsJ
    obtain ⟨hsZero, hBX, hd1⟩ :=
      positive_root_xor_second_reader_forces_gate_zero_profile
        c hcan hnoAnd hroot (by omega) hrootFn hrootDeg hfirst
        hij hi hj hrootL hrootR hj (Or.inr rfl) huIsJ
        hs hsNeRoot hsReadsU hsFn
    have hzeroFn :
        (c.getD 0 GATE_DEFAULT).fn = .xorLike sBias := by
      simpa [hsZero] using hsFn
    have hred : GraphReduced 4 c :=
      L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
        0 (by omega) c hcan.1
    obtain ⟨a0, b0, ha0, hb0, hab0, hzeroL, hzeroR⟩ :=
      L4R4TwoInputGate.gate_zero_reads_two_inputs
        c hcan.1.1 hred (by omega)
    have hzeroReadsU :
        (c.getD 0 GATE_DEFAULT).lhs = .inp j ∨
        (c.getD 0 GATE_DEFAULT).rhs = .inp j := by
      simpa [hsZero] using hsReadsU
    obtain ⟨v, hv, hvNeU, hzeroShape, hvReadsZero⟩ :
        ∃ v : Nat, v < 4 ∧ v ≠ j ∧
          (((c.getD 0 GATE_DEFAULT).lhs = .inp j ∧
            (c.getD 0 GATE_DEFAULT).rhs = .inp v) ∨
           ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∧
            (c.getD 0 GATE_DEFAULT).rhs = .inp j)) ∧
          ((c.getD 0 GATE_DEFAULT).lhs = .inp v ∨
           (c.getD 0 GATE_DEFAULT).rhs = .inp v) := by
      rcases hzeroReadsU with hL | hR
      · have haEq : a0 = j := Wire.inp.inj (hzeroL.symm.trans hL)
        refine ⟨b0, hb0, ?_, Or.inl ⟨?_, hzeroR⟩, Or.inr hzeroR⟩
        · intro heq
          exact hab0 (haEq.trans heq.symm)
        · rw [haEq] at hzeroL
          exact hzeroL
      · have hbEq : b0 = j := Wire.inp.inj (hzeroR.symm.trans hR)
        refine ⟨a0, ha0, ?_, Or.inr ⟨hzeroL, ?_⟩, Or.inl hzeroL⟩
        · intro heq
          exact hab0 (heq.trans hbEq.symm)
        · rw [hbEq] at hzeroR
          exact hzeroR
    obtain ⟨k, hk, hki, hkj, hku, hkDeg, hkBad⟩ :=
      (positive_root_xor_second_reader_BX_one_has_named_outside_bad_input
        c hcan hroot (by omega) hrootFn hrootDeg hfirst
        hij hi hj hrootL hrootR hj (Or.inr rfl) huIsJ
        hs hsNeRoot hsReadsU hsFn).2.2
    have hprofile :=
      positive_root_xor_second_reader_other_leaf_degree_one
        c hcan hroot hrootFn hrootDeg hi hj hij hrootL hrootR
        (Or.inr rfl) huIsJ
    rcases hprofile with hImpossible | ⟨huj, hwDeg⟩
    · rcases hImpossible with ⟨hui, _⟩
      exact False.elim (hij hui.symm)
    · have hvNeW : v ≠ i := by
        intro heq
        have hzReadW :
            (c.getD 0 GATE_DEFAULT).lhs = .inp i ∨
            (c.getD 0 GATE_DEFAULT).rhs = .inp i := by
          rcases hzeroShape with h | h
          · exact Or.inr (by simpa [heq] using h.2)
          · exact Or.inl (by simpa [heq] using h.1)
        have hzeroRoot : (0 : Nat) = root :=
          R1Star.inp_reader_unique_of_outDeg_one
            c i 0 root hwDeg (by omega) (by omega) hzReadW (Or.inl hrootL)
        omega
      obtain ⟨hvk, hvDeg, q, hq, hqNeZero, hqNeRoot, hqReadsV⟩ :=
        zero_companion_has_second_actual_reader
          (c := c) (root := root) (u := j) (v := v) (w := i) (k := k)
          hcan (by omega) hrootPos hj hv hi hk
          hvNeU hvNeW hij.symm hkj.symm hki.symm
          huIsJ hd1 hwDeg hkDeg hrootFn hzeroFn
          (Or.inr ⟨hrootL, hrootR⟩) hzeroShape
      have hrootShape' :
          ((c.getD root GATE_DEFAULT).lhs = .inp j ∧
           (c.getD root GATE_DEFAULT).rhs = .inp i) ∨
          ((c.getD root GATE_DEFAULT).lhs = .inp i ∧
           (c.getD root GATE_DEFAULT).rhs = .inp j) :=
        Or.inr ⟨hrootL, hrootR⟩
      obtain ⟨g, hgq, hqShape⟩ :=
        zero_companion_actual_second_reader_has_gate_source
          (c := c) (root := root) (q := q) (u := j) (v := v)
          (w := i) (k := k) hcan hnoAnd (by omega) hrootPos
          hq hqNeZero hqNeRoot
          hj hv hi hk hvNeU.symm hij.symm hkj.symm hvNeW hvk hki.symm
          (by omega) hwDeg hkDeg hd1 hrootFn hzeroFn hrootShape' hzeroShape
          hqReadsV
      have hqShape' :
          ((c.getD q GATE_DEFAULT).lhs = .inp v ∧
           (c.getD q GATE_DEFAULT).rhs = .gate g) ∨
          ((c.getD q GATE_DEFAULT).lhs = .gate g ∧
           (c.getD q GATE_DEFAULT).rhs = .inp v) := by
        rcases hqShape with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.2, h.1⟩
      have hgPos := zero_companion_actual_gate_source_positive
        c hcan hrootPos hfirst hq hj hv hzeroFn hzeroShape hgq hqShape'
      exact ⟨{
        root := root, i := i, j := j, u := j, w := i, k := k, v := v,
        q := q, g := g, rootBias := rootBias, zeroBias := sBias,
        root_lt := hroot, root_pos := by omega, root_fn := hrootFn,
        root_deg := hrootDeg, bx_one := hBX, d1_two := hd1,
        first := hfirst,
        i_lt := hi, j_lt := hj, ij_ne := hij, root_l := hrootL,
        root_r := hrootR, u_lt := hj, u_leaf := Or.inr rfl,
        u_deg := huIsJ, w_lt := hi, w_other := Or.inr ⟨rfl, rfl⟩,
        w_deg := hwDeg, k_lt := hk, k_ne_i := hki, k_ne_j := hkj,
        k_ne_u := hku, k_deg := hkDeg, k_bad := hkBad,
        v_lt := hv, v_ne_u := hvNeU, v_ne_w := hvNeW, v_ne_k := hvk,
        v_deg := hvDeg, zero_fn := hzeroFn, zero_shape := hzeroShape,
        q_lt := hq, q_ne_zero := hqNeZero, q_ne_root := hqNeRoot,
        q_reads_v := hqReadsV, g_lt_q := hgq, g_pos := hgPos,
        q_shape := hqShape'
      }⟩

/-- Connect the established two-leaf residual to its two honest branches:
the positive-root case has the fully classified actual companion source, and
the index-zero case retains its exact primary operands. -/
theorem canonical40_two_leaf_residual_root_zero_or_companion_frontier
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c)
    (hres : L4R4PrimaryExtractionProgress.R4TwoLeafFirstRootResidual40 c) :
    R4ZeroRootTwoLeafResidual40 c ∨
      Nonempty (R4ZeroCompanionSourceFrontier40 c) := by
  rcases hres with
    ⟨root, bias, i, j, hroot, hfn, hdeg, hfirst,
      hi, hj, hij, hleft, hright⟩
  have hrootC : root < c.length := by omega
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hiPos : 0 < inpOutDeg c i := hred.inputs_live i hi
  have hjPos : 0 < inpOutDeg c j := hred.inputs_live j hj
  have hiLe : inpOutDeg c i ≤ 2 :=
    L4SixGateActualSlack.canonical40_inputOutDeg_le_two c hcan hi
  have hjLe : inpOutDeg c j ≤ 2 :=
    L4SixGateActualSlack.canonical40_inputOutDeg_le_two c hcan hj
  have hi12 : inpOutDeg c i = 1 ∨ inpOutDeg c i = 2 := by omega
  have hj12 : inpOutDeg c j = 1 ∨ inpOutDeg c j = 2 := by omega
  have hEscape : inpOutDeg c i = 2 ∨ inpOutDeg c j = 2 := by
    rcases hi12 with hi1 | hi2
    · rcases hj12 with hj1 | hj2
      · exact False.elim
          (L4R4TwoLeafEscapeProgress.direct_two_degree_one_same_branch_impossible
            c hcan hrootC hfn (by omega) hi hj hij hleft hright hi1 hj1)
      · exact Or.inr hj2
    · exact Or.inl hi2
  by_cases hrootPos : 0 < root
  · exact Or.inr
      (canonical40_two_leaf_zero_companion_frontier c hcan hnoAnd
        ⟨root, bias, i, j, hroot, hrootPos, hfn, hdeg, hfirst,
          hi, hj, hij, hleft, hright, hEscape⟩)
  · left
    have hrootZero : root = 0 := by omega
    subst root
    refine ⟨bias, i, j, ?_, hfn, hi, hj, hij, hleft, hright, hEscape⟩
    simpa using hdeg

/-- If the companion q is XOR, its earlier source cannot be a fourth XOR:
gate 0, the retained root, and q already occupy three distinct XOR slots.
Thus either q reads the retained root or its source is nonlinear. -/
theorem zero_companion_xor_source_budget
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    {qBias : Bool}
    (hqFn : (c.getD F.q GATE_DEFAULT).fn = .xorLike qBias) :
    F.g = F.root ∨
      ∃ a b cc : Bool,
        (c.getD F.g GATE_DEFAULT).fn = .andLike a b cc := by
  by_cases hgr : F.g = F.root
  · exact Or.inl hgr
  · right
    cases hgFn : (c.getD F.g GATE_DEFAULT).fn with
    | andLike a b cc => exact ⟨a, b, cc, rfl⟩
    | xorLike gBias =>
        have hrootLt := F.root_lt
        have hrootPos := F.root_pos
        have hqLt := F.q_lt
        have hgLt := F.g_lt_q
        have hqNeZero := F.q_ne_zero
        have hqNeRoot := F.q_ne_root
        have hgPos := F.g_pos
        have h0lt : 0 < c.length := by omega
        have h0root : (0 : Nat) ≠ F.root := by omega
        have h0q : (0 : Nat) ≠ F.q := by omega
        have h0g : (0 : Nat) ≠ F.g := by omega
        have hrq : F.root ≠ F.q := hqNeRoot.symm
        have hrg : F.root ≠ F.g := by
          intro h
          exact hgr h.symm
        have hqg : F.q ≠ F.g := by omega
        have hfour : 4 ≤ Xcount c := by
          apply L4R9ListCore.nodup_xor_positions_length_le c
            [0, F.root, F.q, F.g]
          · simp [h0root, h0q, h0g, hrq, hrg, hqg]
          · intro p hp
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
            rcases hp with hp | hp | hp | hp
            · subst p
              exact ⟨F.zeroBias, h0lt, F.zero_fn⟩
            · subst p
              exact ⟨F.rootBias, by omega, F.root_fn⟩
            · subst p
              exact ⟨qBias, F.q_lt, hqFn⟩
            · subst p
              exact ⟨gBias, by omega, hgFn⟩
        have hle : Xcount c ≤ 3 :=
          L4Canonical.sixGate_Xcount_le_three hcan.1
        omega

/-- With `BX=1`, every internal XOR other than the retained root is private.
This applies to the actual reader and source positions without selecting any
new circuit witness. -/
theorem zero_companion_frontier_other_xor_private
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    {p : Nat} {bias : Bool}
    (hp : p < c.length) (hpInternal : p + 1 < c.length)
    (hfn : (c.getD p GATE_DEFAULT).fn = .xorLike bias)
    (hpr : p ≠ F.root) :
    gateOutDeg c p = 1 := by
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  have hpos : 0 < gateOutDeg c p := hred.gates_live p hpInternal
  have hzeroSlack := L4SixGateActualSlack.canonical40_actual_zero_slack c hcan
  have hle : gateOutDeg c p ≤ 2 :=
    L4SixGateActualSlack.gateOutDeg_le_two_of_QActual_zero
      4 c hzeroSlack.2.1 hp
  have hrootLt := F.root_lt
  have hnotTwo : gateOutDeg c p ≠ 2 := by
    intro htwo
    have hfn' :
        ((c[p]?).getD GATE_DEFAULT).fn = .xorLike bias := by
      simpa only [List.getD_eq_getElem?_getD] using hfn
    have hpMem : p ∈ L4R1Counting.bxPositions c := by
      unfold L4R1Counting.bxPositions
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr hp, ?_⟩
      simp [L4Parity.isXorGateB, hfn', htwo]
    have hrootFn' :
        ((c[F.root]?).getD GATE_DEFAULT).fn = .xorLike F.rootBias := by
      simpa only [List.getD_eq_getElem?_getD] using F.root_fn
    have hrootMem : F.root ∈ L4R1Counting.bxPositions c := by
      unfold L4R1Counting.bxPositions
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (by omega), ?_⟩
      simp [L4Parity.isXorGateB, hrootFn', F.root_deg]
    have hlength : (L4R1Counting.bxPositions c).length = 1 := by
      rw [L4R1Counting.bxPositions_length]
      exact F.bx_one
    have hsame :=
      R1Star.mem_unique_of_length_one
        (L4R1Counting.bxPositions c) hlength hpMem hrootMem
    exact hpr hsame
  omega

/-- The source g is internal. Every internal AND has fanout one, and every
internal XOR other than the unique branching root has fanout one. -/
theorem zero_companion_frontier_source_root_or_private
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c) :
    F.g = F.root ∨ gateOutDeg c F.g = 1 := by
  have hgq := F.g_lt_q
  have hq := F.q_lt
  have hgInternal : F.g + 1 < c.length := by omega
  cases hfn : (c.getD F.g GATE_DEFAULT).fn with
  | andLike a b cc =>
      exact Or.inr
        (L4SixGateActualSlack.sixGate_internal_and_outDeg_eq_one
          0 (by omega) c hcan.1 hgInternal hfn)
  | xorLike b =>
      by_cases hgr : F.g = F.root
      · exact Or.inl hgr
      · exact Or.inr
          (zero_companion_frontier_other_xor_private
            c hcan F (by omega) hgInternal hfn hgr)

private theorem privateXorPath_input_index
    (c : Circuit) {k v : Nat} {w : Wire}
    (hpath : R1Star.PrivateXorPath c k w)
    (hinp : w = Wire.inp v) :
    k = v := by
  induction hpath with
  | input => exact Wire.inp.inj hinp
  | gate_l p b hfn hprivate hpath ih => cases hinp
  | gate_r p b hfn hprivate hpath ih => cases hinp

/-- The actual q-reader cannot be the first nonlinear gate for the named bad
input k. If it were, its private-XOR carrier would have to be `.gate g`, so
its blocker would be the raw input v; the uniform MOD40 cofactor forbids that
blocker value. -/
theorem zero_companion_bad_witness_first_ne_reader
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k) :
    B.first ≠ F.q := by
  intro hfirst
  have hqShape := F.q_shape
  rw [← hfirst] at hqShape
  have hcarrierRaw :
      B.prefixPath.carrier ≠ Wire.inp F.v := by
    intro hinp
    have hkv := privateXorPath_input_index c B.prefixPath.carrier_path hinp
    exact F.v_ne_k hkv.symm
  have hblocker : B.blocker = Wire.inp F.v := by
    rcases B.blocker_operand with hleft | hright
    · rcases hqShape with hq | hq
      · exact False.elim (hcarrierRaw (hleft.1.symm.trans hq.1))
      · exact hleft.2.symm.trans hq.2
    · rcases hqShape with hq | hq
      · exact hright.2.symm.trans hq.1
      · exact False.elim (hcarrierRaw (hright.1.symm.trans hq.2))
  have huniform :
      R1Star.computedWire c
          (L4R4ThreeLeafMixedProgress.oneAgainst4 F.k false B.blockValue)
          B.blocker = B.blockValue := by
    rw [hblocker]
    simp [R1Star.computedWire, getWire,
      L4R4ThreeLeafMixedProgress.oneAgainst4, F.v_ne_k]
  exact
    (bad_witness_blocker_avoids_uniform_cofactors
      c hcan F.k_lt B B.blockValue) huniform

def bitCountCut (b : Bool) : Nat := if b then 1 else 0

/-- Express the four-bit popcount using any ordering of four distinct
input indices. -/
theorem popcountBelow4_eq_named_cut
    (x : Nat → Bool) {i j k l : Nat}
    (hi : i < 4) (hj : j < 4) (hk : k < 4) (hl : l < 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    popcountBelow 4 x =
      bitCountCut (x i) + bitCountCut (x j) +
        bitCountCut (x k) + bitCountCut (x l) := by
  have hcases (z : Nat) (hz : z < 4) :
      z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
  have hpop : popcountBelow 4 x =
      bitCountCut (x 0) + bitCountCut (x 1) +
        bitCountCut (x 2) + bitCountCut (x 3) := by
    calc
      popcountBelow 4 x = popcountBelow 3 x + bitCountCut (x 3) := by
        simpa [bitCountCut, show 4 = 3 + 1 from rfl] using
          popcountBelow_succ 3 x
      _ = popcountBelow 2 x + bitCountCut (x 2) + bitCountCut (x 3) := by
        rw [show 3 = 2 + 1 from rfl, popcountBelow_succ]
        simp only [bitCountCut]
      _ = popcountBelow 1 x + bitCountCut (x 1) +
            bitCountCut (x 2) + bitCountCut (x 3) := by
        rw [show 2 = 1 + 1 from rfl, popcountBelow_succ]
        simp only [bitCountCut]
      _ = bitCountCut (x 0) + bitCountCut (x 1) +
            bitCountCut (x 2) + bitCountCut (x 3) := by
        rw [show 1 = 0 + 1 from rfl, popcountBelow_succ]
        simp [popcountBelow, bitCountCut]
  rcases hcases i hi with rfl | rfl | rfl | rfl <;>
  rcases hcases j hj with rfl | rfl | rfl | rfl <;>
  rcases hcases k hk with rfl | rfl | rfl | rfl <;>
  rcases hcases l hl with rfl | rfl | rfl | rfl <;>
  all_goals
    first
    | omega
    | (simp_all [bitCountCut, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] <;> omega)

private def flipCutInput (x : Nat → Bool) (k : Nat) : Nat → Bool :=
  fun i => if i = k then !x i else x i

private theorem MOD40_sensitive_k_flip
    (x : Nat → Bool) {u v w k : Nat}
    (hu : u < 4) (hv : v < 4) (hw : w < 4) (hk : k < 4)
    (huv : u ≠ v) (huw : u ≠ w) (huk : u ≠ k)
    (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k)
    (hk0 : x k = false)
    (hnotOne : bitCountCut (x u) + bitCountCut (x v) +
        bitCountCut (x w) ≠ 1) :
    MOD 3 0 4 x ≠ MOD 3 0 4 (flipCutInput x k) := by
  let n := bitCountCut (x u) + bitCountCut (x v) + bitCountCut (x w)
  have hxPop : popcountBelow 4 x = n := by
    rw [popcountBelow4_eq_named_cut x hu hv hw hk
      huv huw huk hvw hvk hwk]
    simp [n, bitCountCut, hk0]
  have hyu : flipCutInput x k u = x u := by simp [flipCutInput, huk]
  have hyv : flipCutInput x k v = x v := by simp [flipCutInput, hvk]
  have hyw : flipCutInput x k w = x w := by simp [flipCutInput, hwk]
  have hyk : flipCutInput x k k = true := by
    simp [flipCutInput, hk0]
  have hyPop : popcountBelow 4 (flipCutInput x k) = n + 1 := by
    rw [popcountBelow4_eq_named_cut (flipCutInput x k)
      hu hv hw hk huv huw huk hvw hvk hwk]
    rw [hyu, hyv, hyw, hyk]
    simp [n, bitCountCut]
  have hnle : n ≤ 3 := by
    dsimp [n, bitCountCut]
    cases x u <;> cases x v <;> cases x w <;> simp
  have hnCases : n = 0 ∨ n = 2 ∨ n = 3 := by omega
  change decide (popcountBelow 4 x % 3 = 0) ≠
    decide (popcountBelow 4 (flipCutInput x k) % 3 = 0)
  rw [hxPop, hyPop]
  rcases hnCases with hn | hn | hn <;> simp [hn]

/-- A retained bad-witness blocker can equal its blocking value only on a
weight-one cofactor of the other three primary inputs. -/
theorem zero_companion_bad_blocker_avoids_nonone
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k) (x : Nat → Bool)
    (hk0 : x F.k = false)
    (hnotOne : bitCountCut (x F.u) + bitCountCut (x F.v) +
        bitCountCut (x F.w) ≠ 1) :
    R1Star.computedWire c x B.blocker ≠ B.blockValue := by
  intro hblock
  have huw : F.u ≠ F.w := by
    rcases F.w_other with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · rw [hu, hw]
      exact F.ij_ne
    · rw [hu, hw]
      exact F.ij_ne.symm
  have hwk : F.w ≠ F.k := by
    rcases F.w_other with ⟨_, hw⟩ | ⟨_, hw⟩
    · rw [hw]
      exact F.k_ne_j.symm
    · rw [hw]
      exact F.k_ne_i.symm
  let y := flipCutInput x F.k
  have hagree : ∀ q : Nat, q ≠ F.k → x q = y q := by
    intro q hq
    simp [y, flipCutInput, hq]
  have hmod := MOD40_sensitive_k_flip x
    F.u_lt F.v_lt F.w_lt F.k_lt
    F.v_ne_u.symm huw F.k_ne_u.symm
    F.v_ne_w F.v_ne_k hwk hk0 hnotOne
  have hne := bad_witness_blocker_avoids_MOD_sensitive_flip
    c hcan F.k_lt B x y hagree hblock hmod
  exact hne hblock

/-- Attainment plus MOD sensitivity forces the blocking signal onto a
weight-one cofactor of `{u,v,w}`. -/
theorem zero_companion_bad_blocker_has_singleton_cofactor
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k) :
    ∃ x : Nat → Bool,
      x F.k = false ∧
      bitCountCut (x F.u) + bitCountCut (x F.v) +
        bitCountCut (x F.w) = 1 ∧
      R1Star.computedWire c x B.blocker = B.blockValue := by
  obtain ⟨x, hx⟩ := B.blocker_attains
  let y : Nat → Bool := fun q => if q = F.k then false else x q
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hagree : ∀ q : Nat, q ≠ F.k → y q = x q := by
    intro q hq
    simp [y, hq]
  have hblock : R1Star.computedWire c y B.blocker = B.blockValue := by
    calc
      R1Star.computedWire c y B.blocker =
          R1Star.computedWire c x B.blocker :=
        CircuitTwoBadBridge.computedWire_blocker_independent
          c hwf B y x hagree
      _ = B.blockValue := hx
  have hyk : y F.k = false := by simp [y]
  have hweight :
      bitCountCut (y F.u) + bitCountCut (y F.v) +
        bitCountCut (y F.w) = 1 := by
    by_cases h : bitCountCut (y F.u) + bitCountCut (y F.v) +
        bitCountCut (y F.w) = 1
    · exact h
    · exact False.elim
        (zero_companion_bad_blocker_avoids_nonone
          c hcan F B y hyk h hblock)
  exact ⟨y, hyk, hweight, hblock⟩

private theorem MOD40_flip_two_ones
    {a b c k : Nat}
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hk : k < 4)
    (hab : a ≠ b) (hac : a ≠ c) (hak : a ≠ k)
    (hbc : b ≠ c) (hbk : b ≠ k) (hck : c ≠ k) :
    let x := fun i => if i = b ∨ i = k then false else true
    MOD 3 0 4 x ≠ MOD 3 0 4 (flipCutInput x k) := by
  dsimp
  let x : Nat → Bool := fun i => if i = b ∨ i = k then false else true
  let y := flipCutInput x k
  have hx : popcountBelow 4 x = 2 := by
    rw [popcountBelow4_eq_named_cut x ha hb hc hk hab hac hak hbc hbk hck]
    have hxa : x a = true := by simp [x, hab, hak]
    have hxb : x b = false := by simp [x]
    have hxc : x c = true := by simp [x, hbc.symm, hck]
    have hxk : x k = false := by simp [x]
    rw [hxa, hxb, hxc, hxk]
    simp [bitCountCut]
  have hyfun : y = fun i => if i = b then false else true := by
    funext i
    by_cases hib : i = b
    · subst i
      simp [y, flipCutInput, x, hbk]
    · by_cases hik : i = k
      · subst i
        simp [y, flipCutInput, x, hbk.symm]
      · simp [y, flipCutInput, x, hib, hik]
  have hy : popcountBelow 4 y = 3 := by
    rw [hyfun]
    have hbCases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rw [L4R9PortLower.popcountBelow4]
    rcases hbCases with rfl | rfl | rfl | rfl <;> simp
  have hxmod : MOD 3 0 4 x = false := by simp [MOD, hx]
  have hymod : MOD 3 0 4 y = true := by simp [MOD, hy]
  intro hEq
  have hbad : (false : Bool) = true := by
    calc
      false = MOD 3 0 4 x := hxmod.symm
      _ = MOD 3 0 4 y := hEq
      _ = true := hymod
  cases hbad

private theorem bad_witness_blocker_ne_raw_xor
    (c : Circuit) (hcan : Canonical40 c)
    {k p a b d : Nat} {bias : Bool}
    (hk : k < 4) (hp : p < c.length)
    (ha : a < 4) (hb : b < 4) (hd : d < 4)
    (hab : a ≠ b) (had : a ≠ d) (hak : a ≠ k)
    (hbd : b ≠ d) (hbk : b ≠ k) (hdk : d ≠ k)
    (hfn : (c.getD p GATE_DEFAULT).fn = .xorLike bias)
    (hshape :
      ((c.getD p GATE_DEFAULT).lhs = .inp a ∧
       (c.getD p GATE_DEFAULT).rhs = .inp b) ∨
      ((c.getD p GATE_DEFAULT).lhs = .inp b ∧
       (c.getD p GATE_DEFAULT).rhs = .inp a))
    (B : R1Star.BadWitness c k) :
    B.blocker ≠ .gate p := by
  intro hblocker
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hEval (x : Nat → Bool) :
      R1Star.computedWire c x (.gate p) =
        evalGate (.xorLike bias) (x a) (x b) := by
    rw [R1Star.computedWire_gate,
      CircuitTwoBadBridge.gateValue_eval c hwf x hp, hfn]
    rcases hshape with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]
      change evalGate (.xorLike bias) (x a) (x b) = _
      rfl
    · rw [hl, hr]
      change evalGate (.xorLike bias) (x b) (x a) = _
      exact xorGateSymm bias _ _
  by_cases heq : B.blockValue = bias
  · let x : Nat → Bool := fun _ => false
    let y := flipCutInput x k
    have hsignal : R1Star.computedWire c x B.blocker = B.blockValue := by
      rw [hblocker, hEval]
      simp [x, heq, evalGate]
    have hx : x = L4R4ThreeLeafMixedProgress.oneAgainst4 k false false := by
      funext i
      simp [x, L4R4ThreeLeafMixedProgress.oneAgainst4]
    have hy : y = L4R4ThreeLeafMixedProgress.oneAgainst4 k true false := by
      funext i
      by_cases hik : i = k <;> simp [y, flipCutInput, x,
        L4R4ThreeLeafMixedProgress.oneAgainst4, hik]
    have hmod : MOD 3 0 4 x ≠ MOD 3 0 4 y := by
      rw [hx, hy]
      exact L4R4ThreeLeafMixedProgress.MOD40_oneAgainst_flip k hk false
    have hne := bad_witness_blocker_avoids_MOD_sensitive_flip
      c hcan hk B x y (by
        intro i hik
        simp [y, flipCutInput, hik]) hsignal hmod
    exact hne hsignal
  · let x : Nat → Bool := fun i => if i = b ∨ i = k then false else true
    let y := flipCutInput x k
    have hxA : x a = true := by
      simp [x, hab, hak]
    have hxB : x b = false := by simp [x]
    have hsignal : R1Star.computedWire c x B.blocker = B.blockValue := by
      rw [hblocker, hEval, hxA, hxB]
      have hval : B.blockValue = !bias := by
        cases bias <;> cases hbv : B.blockValue <;> simp_all
      simp [evalGate, hval]
    have hmod : MOD 3 0 4 x ≠ MOD 3 0 4 y := by
      change MOD 3 0 4 (fun i => if i = b ∨ i = k then false else true) ≠
        MOD 3 0 4 (flipCutInput
          (fun i => if i = b ∨ i = k then false else true) k)
      exact MOD40_flip_two_ones ha hb hd hk hab had hak hbd hbk hdk
    have hne := bad_witness_blocker_avoids_MOD_sensitive_flip
      c hcan hk B x y (by
        intro i hik
        simp [x, y, flipCutInput, hik]) hsignal hmod
    exact hne hsignal

/-- The blocker of the retained bad witness is neither of the two named
raw-pair XOR signals. Both of their Boolean cofactors meet a k-sensitive
MOD40 assignment, independent of their biases. -/
theorem zero_companion_bad_blocker_avoids_pair_xors
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k) :
    B.blocker ≠ .gate F.root ∧ B.blocker ≠ .gate 0 := by
  have hrootLt := F.root_lt
  have hrootC : F.root < c.length := by omega
  have hlen := hcan.1.2.2
  have h0C : (0 : Nat) < c.length := by omega
  have huw : F.u ≠ F.w := by
    rcases F.w_other with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · rw [hu, hw]
      exact F.ij_ne
    · rw [hu, hw]
      exact F.ij_ne.symm
  have hwk : F.w ≠ F.k := by
    rcases F.w_other with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · rw [hw]
      exact F.k_ne_j.symm
    · rw [hw]
      exact F.k_ne_i.symm
  have hwv : F.w ≠ F.v := F.v_ne_w.symm
  constructor
  · apply bad_witness_blocker_ne_raw_xor (c := c) (hcan := hcan)
      (k := F.k) (p := F.root) (a := F.u) (b := F.w)
      (d := F.v) (bias := F.rootBias)
      F.k_lt hrootC F.u_lt F.w_lt F.v_lt
      huw F.v_ne_u.symm F.k_ne_u.symm hwv hwk F.v_ne_k
      F.root_fn
      (by
        rcases F.w_other with ⟨hu, hw⟩ | ⟨hu, hw⟩
        · rw [hu, hw]
          exact Or.inl ⟨F.root_l, F.root_r⟩
        · rw [hu, hw]
          exact Or.inr ⟨F.root_l, F.root_r⟩)
      B
  · apply bad_witness_blocker_ne_raw_xor (c := c) (hcan := hcan)
      (k := F.k) (p := 0) (a := F.u) (b := F.v)
      (d := F.w) (bias := F.zeroBias)
      F.k_lt h0C F.u_lt F.v_lt F.w_lt
      F.v_ne_u.symm (by exact huw) F.k_ne_u.symm
      F.v_ne_w F.v_ne_k hwk
      F.zero_fn
      F.zero_shape
      B

/-- The degree-one input `k` has an actual reader outside the named gates
zero, root, and q. -/
theorem zero_companion_k_has_other_actual_reader
    (c : Circuit) (F : R4ZeroCompanionSourceFrontier40 c) :
    ∃ p : Nat, p < c.length ∧ p ≠ 0 ∧ p ≠ F.root ∧ p ≠ F.q ∧
      ((c.getD p GATE_DEFAULT).lhs = .inp F.k ∨
       (c.getD p GATE_DEFAULT).rhs = .inp F.k) := by
  have hlen : (consumersOfInp c F.k).length = 1 := by
    simpa [consumersOfInp, inpOutDeg] using F.k_deg
  obtain ⟨p, hpmem⟩ := List.exists_mem_of_length_pos (by omega :
    0 < (consumersOfInp c F.k).length)
  obtain ⟨hp, hpB⟩ :=
    (R1Star.mem_consumersOfInp_iff c F.k p).mp hpmem
  have hread :
      (c.getD p GATE_DEFAULT).lhs = .inp F.k ∨
      (c.getD p GATE_DEFAULT).rhs = .inp F.k := by
    simpa only [refsInpB, Bool.or_eq_true, beq_iff_eq] using hpB
  have hp0 : p ≠ 0 := by
    intro h
    subst p
    rcases F.zero_shape with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
      rcases hread with hread | hread
    · exact F.k_ne_u (Wire.inp.inj (hread.symm.trans hl))
    · exact F.v_ne_k.symm (Wire.inp.inj (hread.symm.trans hr))
    · exact F.v_ne_k.symm (Wire.inp.inj (hread.symm.trans hl))
    · exact F.k_ne_u (Wire.inp.inj (hread.symm.trans hr))
  have hpr : p ≠ F.root := by
    intro h
    subst p
    rcases hread with hread | hread
    · exact F.k_ne_i (Wire.inp.inj (hread.symm.trans F.root_l))
    · exact F.k_ne_j (Wire.inp.inj (hread.symm.trans F.root_r))
  have hpq : p ≠ F.q := by
    intro h
    subst p
    rcases F.q_shape with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
      rcases hread with hread | hread
    · exact F.v_ne_k.symm (Wire.inp.inj (hread.symm.trans hl))
    · cases hread.symm.trans hr
    · cases hread.symm.trans hl
    · exact F.v_ne_k.symm (Wire.inp.inj (hread.symm.trans hr))
  exact ⟨p, hp, hp0, hpr, hpq, hread⟩

/-- The unique raw reader of `k` lies on the retained private-XOR prefix:
it is either the first AND itself or one of its private XOR gates. -/
theorem zero_companion_bad_input_reader_profile
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k) :
    ∃ p : Nat, p < c.length ∧ p ≠ 0 ∧ p ≠ F.root ∧ p ≠ F.q ∧
      ((c.getD p GATE_DEFAULT).lhs = .inp F.k ∨
       (c.getD p GATE_DEFAULT).rhs = .inp F.k) ∧
      ((∃ b : Bool,
          (c.getD p GATE_DEFAULT).fn = .xorLike b ∧
          gateOutDeg c p = 1 ∧ p < B.first ∧
          CircuitTwoBadBridge.PrivateXorPath.HasGate
            B.prefixPath.carrier_path p) ∨
       (p = B.first ∧
        ∃ a b cc : Bool,
          (c.getD p GATE_DEFAULT).fn = .andLike a b cc)) := by
  obtain ⟨p, hp, hp0, hpr, hpq, hread⟩ :=
    zero_companion_k_has_other_actual_reader c F
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hdepCarrier : R1Star.SynDepends c F.k B.prefixPath.carrier :=
    CircuitTwoBadBridge.PrivateXorPath.synDepends
      B.prefixPath.carrier_path
  have hdepFirst : R1Star.SynDepends c F.k (.gate B.first) := by
    rcases B.prefixPath.carrier_operand with h | h
    · apply R1Star.SynDepends.gate_l
      rw [h]
      exact hdepCarrier
    · apply R1Star.SynDepends.gate_r
      rw [h]
      exact hdepCarrier
  obtain ⟨r, hrle, hrread⟩ :=
    L4Parity.synDepends_gate_has_input_reader c hwf hdepFirst rfl B.first_lt
  have hrshape :
      (c.getD r GATE_DEFAULT).lhs = .inp F.k ∨
      (c.getD r GATE_DEFAULT).rhs = .inp F.k := hrread
  have hrlt : r < c.length := Nat.lt_of_le_of_lt hrle B.first_lt
  have hprEq : p = r :=
    R1Star.inp_reader_unique_of_outDeg_one
      c F.k p r F.k_deg hp hrlt hread hrshape
  have hple : p ≤ B.first := by rw [hprEq]; exact hrle
  have hpDep : R1Star.SynDepends c F.k (.gate p) := by
    rcases hread with h | h
    · apply R1Star.SynDepends.gate_l
      rw [h]
      exact R1Star.SynDepends.inp
    · apply R1Star.SynDepends.gate_r
      rw [h]
      exact R1Star.SynDepends.inp
  cases hpFn : (c.getD p GATE_DEFAULT).fn with
  | xorLike b =>
      have hpNe : p ≠ B.first := by
        intro heq
        have hfirstFn :
            (c.getD B.first GATE_DEFAULT).fn = .xorLike b := by
          rw [← heq]
          exact hpFn
        rcases B.first_nonlinear with ⟨a, b, cc, hand⟩
        rw [hfirstFn] at hand
        cases hand
      have hpFirst : p < B.first := by
        omega
      have hpath :=
        L4R1Paths.synDepends_before_boundary_hasGate
          c hwf B.prefixPath.carrier_path B.first_lt
          B.prefixPath.carrier_operand F.k_deg hpFirst hpDep
      obtain ⟨_, hfn, hprivate⟩ :=
        L4R1Paths.hasGate_is_private_xor hpath
      exact ⟨p, hp, hp0, hpr, hpq, hread,
        Or.inl ⟨b, hpFn, hprivate, hpFirst, hpath⟩⟩
  | andLike a b cc =>
      have hpFirst : B.first ≤ p :=
        B.first_min p hp ⟨a, b, cc, hpFn⟩ hpDep
      have heq : p = B.first := by omega
      exact ⟨p, hp, hp0, hpr, hpq, hread,
        Or.inr ⟨heq, a, b, cc, hpFn⟩⟩

/-- Once q is the third XOR, the sole direct reader of k cannot be a
private-XOR prefix: zero, root, and q already exhaust the XOR budget. -/
theorem zero_companion_third_xor_forces_raw_first_and
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k) {qb : Bool}
    (hqfn : (c.getD F.q GATE_DEFAULT).fn = .xorLike qb) :
    ∃ a b cc : Bool,
      (c.getD B.first GATE_DEFAULT).fn = .andLike a b cc ∧
      ((c.getD B.first GATE_DEFAULT).lhs = .inp F.k ∨
       (c.getD B.first GATE_DEFAULT).rhs = .inp F.k) := by
  obtain ⟨p, hp, hp0, hpr, hpq, hread, hkind⟩ :=
    zero_companion_bad_input_reader_profile c hcan F B
  rcases hkind with ⟨pb, hpfn, _, _, _⟩ | ⟨heq, a, b, cc, hfn⟩
  · have h0len : 0 < c.length := by
      exact Nat.lt_trans F.root_pos
        (Nat.lt_trans (Nat.lt_succ_self F.root) F.root_lt)
    have hrootLen : F.root < c.length :=
      Nat.lt_trans (Nat.lt_succ_self F.root) F.root_lt
    have h0mem := L4R9ListCore.mem_xorPositions c h0len F.zero_fn
    have hrootMem :=
      L4R9ListCore.mem_xorPositions c hrootLen F.root_fn
    have hqMem := L4R9ListCore.mem_xorPositions c F.q_lt hqfn
    have hpMem := L4R9ListCore.mem_xorPositions c hp hpfn
    have hdistinct : ([0, F.root, F.q, p] : List Nat).Nodup := by
      simp [List.nodup_cons, Nat.ne_of_lt F.root_pos,
        F.q_ne_zero.symm, hp0.symm, F.q_ne_root.symm,
        hpr.symm, hpq.symm]
    have hsubset : ∀ z, z ∈ ([0, F.root, F.q, p] : List Nat) →
        z ∈ L4R9ListCore.xorPositions c := by
      intro z hz
      have hz' : z = 0 ∨ z = F.root ∨ z = F.q ∨ z = p := by
        simpa using hz
      rcases hz' with h | h | h | h
      · subst z; exact h0mem
      · subst z; exact hrootMem
      · subst z; exact hqMem
      · subst z; exact hpMem
    have hfour : 4 ≤ (L4R9ListCore.xorPositions c).length :=
      L4R9ListCore.nodup_subset_length_le
        ([0, F.root, F.q, p] : List Nat)
        (L4R9ListCore.xorPositions c) hdistinct hsubset
    have hge : 4 ≤ Xcount c := by
      simpa only [L4R9ListCore.xorPositions_length] using hfour
    have hle : Xcount c ≤ 3 :=
      L4Canonical.sixGate_Xcount_le_three hcan.1
    omega
  · subst p
    exact ⟨a, b, cc, hfn, hread⟩

/-- The named gate positions account for every direct read of the four
primary inputs. -/
theorem zero_companion_primary_reader_cut
    (c : Circuit) (F : R4ZeroCompanionSourceFrontier40 c) :
    ∃ p : Nat, p < c.length ∧
      ((c.getD p GATE_DEFAULT).lhs = .inp F.k ∨
       (c.getD p GATE_DEFAULT).rhs = .inp F.k) ∧
      ∀ z : Nat, z < c.length →
        (((c.getD z GATE_DEFAULT).lhs = .inp F.u ∨
          (c.getD z GATE_DEFAULT).rhs = .inp F.u) →
            z = 0 ∨ z = F.root) ∧
        (((c.getD z GATE_DEFAULT).lhs = .inp F.v ∨
          (c.getD z GATE_DEFAULT).rhs = .inp F.v) →
            z = 0 ∨ z = F.q) ∧
        (((c.getD z GATE_DEFAULT).lhs = .inp F.w ∨
          (c.getD z GATE_DEFAULT).rhs = .inp F.w) → z = F.root) ∧
        (((c.getD z GATE_DEFAULT).lhs = .inp F.k ∨
          (c.getD z GATE_DEFAULT).rhs = .inp F.k) → z = p) := by
  obtain ⟨p, hp, _, _, _, hpRead⟩ :=
    zero_companion_k_has_other_actual_reader c F
  have hrootU :
      (c.getD F.root GATE_DEFAULT).lhs = .inp F.u ∨
      (c.getD F.root GATE_DEFAULT).rhs = .inp F.u := by
    rcases F.u_leaf with h | h
    · simpa [h] using (Or.inl F.root_l)
    · simpa [h] using (Or.inr F.root_r)
  have hrootW :
      (c.getD F.root GATE_DEFAULT).lhs = .inp F.w ∨
      (c.getD F.root GATE_DEFAULT).rhs = .inp F.w := by
    rcases F.w_other with ⟨_, h⟩ | ⟨_, h⟩
    · simpa [h] using (Or.inr F.root_r)
    · simpa [h] using (Or.inl F.root_l)
  have hzeroU :
      (c.getD 0 GATE_DEFAULT).lhs = .inp F.u ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp F.u := by
    rcases F.zero_shape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hzeroV :
      (c.getD 0 GATE_DEFAULT).lhs = .inp F.v ∨
      (c.getD 0 GATE_DEFAULT).rhs = .inp F.v := by
    rcases F.zero_shape with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  have huRoot := R1Star.refsInpB_true_of_reads _ _ hrootU
  have huZero := R1Star.refsInpB_true_of_reads _ _ hzeroU
  have hvZero := R1Star.refsInpB_true_of_reads _ _ hzeroV
  have hvQ := R1Star.refsInpB_true_of_reads _ _ F.q_reads_v
  have hwRoot := R1Star.refsInpB_true_of_reads _ _ hrootW
  have hrootLen : F.root < c.length :=
    Nat.lt_trans (Nat.lt_succ_self F.root) F.root_lt
  have hzeroLen : 0 < c.length := Nat.lt_trans F.root_pos hrootLen
  have hrootNeZero : F.root ≠ 0 := Nat.ne_of_gt F.root_pos
  have hzeroNeQ : (0 : Nat) ≠ F.q := F.q_ne_zero.symm
  refine ⟨p, hp, hpRead, ?_⟩
  intro z hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hread
    have hreadB := R1Star.refsInpB_true_of_reads _ _ hread
    have hcases := L4R4TwoLeafFirstRootEscape.degree_two_readers_exhausted
      c F.u F.root 0 z F.u_deg hrootLen huRoot
      hzeroLen hrootNeZero huZero hz hreadB
    rcases hcases with h | h
    · exact Or.inr h
    · exact Or.inl h
  · intro hread
    have hreadB := R1Star.refsInpB_true_of_reads _ _ hread
    exact L4R4TwoLeafFirstRootEscape.degree_two_readers_exhausted
      c F.v 0 F.q z F.v_deg hzeroLen hvZero F.q_lt
      hzeroNeQ hvQ hz hreadB
  · intro hread
    exact (R1Star.inp_reader_unique_of_outDeg_one
      c F.w F.root z F.w_deg hrootLen hz hrootW hread).symm
  · intro hread
    exact (R1Star.inp_reader_unique_of_outDeg_one
      c F.k p z F.k_deg hp hz hpRead hread).symm

/-- The first AND's independent blocker cannot use a raw primary source,
except the actual companion `q`; every other such blocker is gate-fed. -/
theorem zero_companion_bad_blocker_gate_source_cut
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k) :
    ∃ r : Nat, B.blocker = .gate r ∧ r < B.first ∧
      (r = F.q ∨
       ∃ a b : Nat,
        (c.getD r GATE_DEFAULT).lhs = .gate a ∧
        (c.getD r GATE_DEFAULT).rhs = .gate b) := by
  obtain ⟨r, hblocker, hr, hnotdep⟩ :=
    bad_witness_blocker_is_earlier_gate c hcan F.k_lt B
  obtain ⟨_p, _, _, hraw⟩ := zero_companion_primary_reader_cut c F
  have hpair := zero_companion_bad_blocker_avoids_pair_xors c hcan F B
  have hr0 : r ≠ 0 := by
    intro h
    apply hpair.2
    rw [hblocker, h]
  have hrr : r ≠ F.root := by
    intro h
    apply hpair.1
    rw [hblocker, h]
  have hrLen : r < c.length := Nat.lt_trans hr B.first_lt
  have hraw' := hraw r hrLen
  have hsource : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨hleft, hright, _⟩ :=
    graphReduced4_sources_valid_distinct c hcan.1.1 hsource hrLen
  have hrawInput {t : Nat} (ht : t < 4)
      (hread : (c.getD r GATE_DEFAULT).lhs = .inp t ∨
               (c.getD r GATE_DEFAULT).rhs = .inp t) :
      r = F.q := by
    by_cases htu : t = F.u
    · have huRead :
          (c.getD r GATE_DEFAULT).lhs = .inp F.u ∨
          (c.getD r GATE_DEFAULT).rhs = .inp F.u := by
        rcases hread with h | h
        · exact Or.inl (by simpa [htu] using h)
        · exact Or.inr (by simpa [htu] using h)
      rcases hraw'.1 huRead with h | h
      · exact False.elim (hr0 h)
      · exact False.elim (hrr h)
    · by_cases htv : t = F.v
      · have hvRead :
            (c.getD r GATE_DEFAULT).lhs = .inp F.v ∨
            (c.getD r GATE_DEFAULT).rhs = .inp F.v := by
          rcases hread with h | h
          · exact Or.inl (by simpa [htv] using h)
          · exact Or.inr (by simpa [htv] using h)
        rcases hraw'.2.1 hvRead with h | h
        · exact False.elim (hr0 h)
        · exact h
      · by_cases htw : t = F.w
        · have hwRead :
              (c.getD r GATE_DEFAULT).lhs = .inp F.w ∨
              (c.getD r GATE_DEFAULT).rhs = .inp F.w := by
            rcases hread with h | h
            · exact Or.inl (by simpa [htw] using h)
            · exact Or.inr (by simpa [htw] using h)
          exact False.elim (hrr (hraw'.2.2.1 hwRead))
        · by_cases htk : t = F.k
          · have hkRead :
                (c.getD r GATE_DEFAULT).lhs = .inp F.k ∨
                (c.getD r GATE_DEFAULT).rhs = .inp F.k := by
              rcases hread with h | h
              · exact Or.inl (by simpa [htk] using h)
              · exact Or.inr (by simpa [htk] using h)
            have hdepR : R1Star.SynDepends c F.k (.gate r) := by
              rcases hkRead with h | h
              · apply R1Star.SynDepends.gate_l
                rw [h]
                exact R1Star.SynDepends.inp
              · apply R1Star.SynDepends.gate_r
                rw [h]
                exact R1Star.SynDepends.inp
            exact False.elim (hnotdep hdepR)
          · have huv : F.u ≠ F.v := F.v_ne_u.symm
            have huw : F.u ≠ F.w := by
              rcases F.w_other with ⟨hu, hw⟩ | ⟨hu, hw⟩
              · rw [hu, hw]
                exact F.ij_ne
              · rw [hu, hw]
                exact F.ij_ne.symm
            have huk : F.u ≠ F.k := F.k_ne_u.symm
            have hvw : F.v ≠ F.w := F.v_ne_w
            have hvk : F.v ≠ F.k := F.v_ne_k
            have hwk : F.w ≠ F.k := by
              rcases F.w_other with ⟨_, hw⟩ | ⟨_, hw⟩
              · rw [hw]
                exact F.k_ne_j.symm
              · rw [hw]
                exact F.k_ne_i.symm
            have hu4 := F.u_lt
            have hv4 := F.v_lt
            have hw4 := F.w_lt
            have hk4 := F.k_lt
            omega
  have hleftForm :
      (∃ t : Nat, (c.getD r GATE_DEFAULT).lhs = .inp t ∧ t < 4) ∨
      (∃ a : Nat, (c.getD r GATE_DEFAULT).lhs = .gate a ∧ a < r) := by
    cases hwire : (c.getD r GATE_DEFAULT).lhs with
    | inp t =>
        rw [hwire] at hleft
        cases hleft with
        | inp _ ht => exact Or.inl ⟨t, rfl, ht⟩
    | gate a =>
        rw [hwire] at hleft
        cases hleft with
        | gate _ ha => exact Or.inr ⟨a, rfl, ha⟩
    | const b =>
        rw [hwire] at hleft
        cases hleft
  have hrightForm :
      (∃ t : Nat, (c.getD r GATE_DEFAULT).rhs = .inp t ∧ t < 4) ∨
      (∃ b : Nat, (c.getD r GATE_DEFAULT).rhs = .gate b ∧ b < r) := by
    cases hwire : (c.getD r GATE_DEFAULT).rhs with
    | inp t =>
        rw [hwire] at hright
        cases hright with
        | inp _ ht => exact Or.inl ⟨t, rfl, ht⟩
    | gate b =>
        rw [hwire] at hright
        cases hright with
        | gate _ hb => exact Or.inr ⟨b, rfl, hb⟩
    | const b =>
        rw [hwire] at hright
        cases hright
  rcases hleftForm with ⟨t, hleftWire, ht⟩ | ⟨a, hleftWire, ha⟩
  · exact ⟨r, hblocker, hr,
      Or.inl (hrawInput ht (Or.inl hleftWire))⟩
  · rcases hrightForm with ⟨t, hrightWire, ht⟩ | ⟨b, hrightWire, hb⟩
    · exact ⟨r, hblocker, hr,
        Or.inl (hrawInput ht (Or.inr hrightWire))⟩
    · exact ⟨r, hblocker, hr,
        Or.inr ⟨a, b, hleftWire, hrightWire⟩⟩

/-- When q is the third XOR, no raw input can occupy gate 1. Graph reduction
then forces the retained two-leaf root to be gate 1. -/
theorem zero_companion_third_xor_forces_root_one
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k) {qb : Bool}
    (hqfn : (c.getD F.q GATE_DEFAULT).fn = .xorLike qb) :
    F.root = 1 := by
  obtain ⟨a, b, cc, _, hfirstK⟩ :=
    zero_companion_third_xor_forces_raw_first_and c hcan F B hqfn
  obtain ⟨r, hblocker, hrfirst, _⟩ :=
    bad_witness_blocker_is_earlier_gate c hcan F.k_lt B
  have hpair := zero_companion_bad_blocker_avoids_pair_xors c hcan F B
  have hr0 : r ≠ 0 := by
    intro h
    apply hpair.2
    rw [hblocker, h]
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
  have hfirstTwo : 1 < B.first := by omega
  have hgpos : 0 < F.g := F.g_pos
  have hgq : F.g < F.q := F.g_lt_q
  have hqTwo : 1 < F.q := by omega
  obtain ⟨pk, hpk, hkRead, hcut⟩ :=
    zero_companion_primary_reader_cut c F
  have hpkFirst : pk = B.first :=
    R1Star.inp_reader_unique_of_outDeg_one
      c F.k pk B.first F.k_deg hpk B.first_lt hkRead hfirstK
  have hpkTwo : 1 < pk := by omega
  by_cases hrootEq : F.root = 1
  · exact hrootEq
  · have hrootPos : 0 < F.root := F.root_pos
    have hrootTwo : 1 < F.root := by omega
    have hnoRaw : ∀ t, t < 4 →
        ((c.getD 1 GATE_DEFAULT).lhs = .inp t ∨
         (c.getD 1 GATE_DEFAULT).rhs = .inp t) → False := by
      intro t ht hread
      have hcases : t = F.u ∨ t = F.v ∨ t = F.w ∨ t = F.k := by
        have huw : F.u ≠ F.w := by
          rcases F.w_other with ⟨hu, hw⟩ | ⟨hu, hw⟩
          · rw [hu, hw]; exact F.ij_ne
          · rw [hu, hw]; exact F.ij_ne.symm
        have hwk : F.w ≠ F.k := by
          rcases F.w_other with ⟨_, hw⟩ | ⟨_, hw⟩
          · rw [hw]; exact F.k_ne_j.symm
          · rw [hw]; exact F.k_ne_i.symm
        have huv : F.u ≠ F.v := F.v_ne_u.symm
        have huk : F.u ≠ F.k := F.k_ne_u.symm
        have hvw : F.v ≠ F.w := F.v_ne_w
        have hvk : F.v ≠ F.k := F.v_ne_k
        have hu4 := F.u_lt
        have hv4 := F.v_lt
        have hw4 := F.w_lt
        have hk4 := F.k_lt
        omega
      have hgate1 : 1 < c.length := by omega
      rcases hcases with hu | hv | hw | hk
      · have hreadU : (c.getD 1 GATE_DEFAULT).lhs = .inp F.u ∨
            (c.getD 1 GATE_DEFAULT).rhs = .inp F.u := by
          rcases hread with h | h
          · exact Or.inl (by simpa [hu] using h)
          · exact Or.inr (by simpa [hu] using h)
        rcases (hcut 1 hgate1).1 hreadU with h | h <;> omega
      · have hreadV : (c.getD 1 GATE_DEFAULT).lhs = .inp F.v ∨
            (c.getD 1 GATE_DEFAULT).rhs = .inp F.v := by
          rcases hread with h | h
          · exact Or.inl (by simpa [hv] using h)
          · exact Or.inr (by simpa [hv] using h)
        rcases (hcut 1 hgate1).2.1 hreadV with h | h <;> omega
      · have hreadW : (c.getD 1 GATE_DEFAULT).lhs = .inp F.w ∨
            (c.getD 1 GATE_DEFAULT).rhs = .inp F.w := by
          rcases hread with h | h
          · exact Or.inl (by simpa [hw] using h)
          · exact Or.inr (by simpa [hw] using h)
        have hwEq := (hcut 1 hgate1).2.2.1 hreadW
        omega
      · have hreadK : (c.getD 1 GATE_DEFAULT).lhs = .inp F.k ∨
            (c.getD 1 GATE_DEFAULT).rhs = .inp F.k := by
          rcases hread with h | h
          · exact Or.inl (by simpa [hk] using h)
          · exact Or.inr (by simpa [hk] using h)
        have hkEq := (hcut 1 hgate1).2.2.2 hreadK
        omega
    have hgate1 : 1 < c.length := by omega
    have hred : GraphReduced 4 c :=
      L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
        0 (by omega) c hcan.1
    obtain ⟨hl, hr, hdistinct⟩ :=
      graphReduced4_sources_valid_distinct c hcan.1.1 hred hgate1
    have hlshape := L4R4ConeANDSemanticEscape.source4Before_shape
      1 (c.getD 1 GATE_DEFAULT).lhs hl
    have hleftGate : ∃ d, d < 1 ∧
        (c.getD 1 GATE_DEFAULT).lhs = .gate d := by
      rcases hlshape with ⟨t, ht, hraw⟩ | ⟨d, hdlt, hd⟩
      · exact False.elim (hnoRaw t ht (Or.inl hraw))
      · exact ⟨d, hdlt, hd⟩
    have hrshape := L4R4ConeANDSemanticEscape.source4Before_shape
      1 (c.getD 1 GATE_DEFAULT).rhs hr
    have hrightGate : ∃ e, e < 1 ∧
        (c.getD 1 GATE_DEFAULT).rhs = .gate e := by
      rcases hrshape with ⟨t, ht, hraw⟩ | ⟨e, helt, he⟩
      · exact False.elim (hnoRaw t ht (Or.inr hraw))
      · exact ⟨e, helt, he⟩
    obtain ⟨d, hdlt, hd⟩ := hleftGate
    obtain ⟨e, helt, he⟩ := hrightGate
    have hd0 : d = 0 := by omega
    have he0 : e = 0 := by omega
    have hsame : (c.getD 1 GATE_DEFAULT).lhs =
        (c.getD 1 GATE_DEFAULT).rhs := by rw [hd, he, hd0, he0]
    exact False.elim (hdistinct hsame)

/-- The parity companion `v XOR root` cannot be the blocking signal: each of
its values is attained on a non-singleton cofactor of `{u,v,w}`. -/
theorem zero_companion_bad_blocker_not_q_xor_root
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k)
    {qb : Bool} (hqfn : (c.getD F.q GATE_DEFAULT).fn = .xorLike qb)
    (hgroot : F.g = F.root)
    (hblocker : B.blocker = .gate F.q) : False := by
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hrootLen : F.root < c.length :=
    Nat.lt_trans (Nat.lt_succ_self F.root) F.root_lt
  let z := xor (xor B.blockValue F.rootBias) qb
  let x : Nat → Bool := fun i => if i = F.k then false else z
  have hxk : x F.k = false := by simp [x]
  have hxv : x F.v = z := by simp [x, F.v_ne_k]
  have hkw : F.k ≠ F.w := by
    rcases F.w_other with ⟨_, hw⟩ | ⟨_, hw⟩ <;> rw [hw]
    · exact F.k_ne_j
    · exact F.k_ne_i
  have hxuvw : x F.u = z ∧ x F.v = z ∧ x F.w = z := by
    refine ⟨?_, hxv, ?_⟩
    · simp [x, F.k_ne_u.symm]
    · simp [x, hkw.symm]
  have hrootVal : R1Star.computedWire c x (.gate F.root) = F.rootBias := by
    rw [R1Star.computedWire_gate,
      CircuitTwoBadBridge.gateValue_eval c hwf x hrootLen,
      F.root_fn, F.root_l, F.root_r]
    simp [R1Star.computedWire, getWire, x,
      F.k_ne_i.symm, F.k_ne_j.symm, evalGate]
  have hvVal : R1Star.computedWire c x (.inp F.v) = z := by
    simpa [R1Star.computedWire, getWire] using hxv
  have hqEval :
      R1Star.computedWire c x (.gate F.q) =
        evalGate (.xorLike qb) (R1Star.computedWire c x (.inp F.v))
          (R1Star.computedWire c x (.gate F.root)) := by
    rw [R1Star.computedWire_gate,
      CircuitTwoBadBridge.gateValue_eval c hwf x F.q_lt, hqfn]
    rcases F.q_shape with h | h
    · rw [h.1, h.2, hgroot]
    · rw [h.1, h.2, hgroot]
      exact xorGateSymm qb _ _
  have hqVal : R1Star.computedWire c x (.gate F.q) = B.blockValue := by
    calc
      R1Star.computedWire c x (.gate F.q) =
          evalGate (.xorLike qb) (R1Star.computedWire c x (.inp F.v))
            (R1Star.computedWire c x (.gate F.root)) := hqEval
      _ = evalGate (.xorLike qb) z F.rootBias := by
        rw [hvVal, hrootVal]
      _ = B.blockValue := by
        simp [evalGate, z, Bool.xor_left_comm, Bool.xor_comm]
  have hnotOne :
      bitCountCut (x F.u) + bitCountCut (x F.v) +
        bitCountCut (x F.w) ≠ 1 := by
    rw [hxuvw.1, hxuvw.2.1, hxuvw.2.2]
    cases z <;> simp [bitCountCut]
  have hbad := zero_companion_bad_blocker_avoids_nonone
    c hcan F B x hxk hnotOne
  apply hbad
  rw [hblocker]
  exact hqVal

/-- If q is the third XOR, every other independent blocker gate is an AND;
the canonical XOR budget is already filled by gates zero, root, and q. -/
theorem zero_companion_bad_blocker_and_of_third_xor
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k)
    {r : Nat} (hr : B.blocker = .gate r)
    (hrq : r ≠ F.q) {qb : Bool}
    (hqfn : (c.getD F.q GATE_DEFAULT).fn = .xorLike qb) :
    ∃ a b cc : Bool,
      (c.getD r GATE_DEFAULT).fn = .andLike a b cc := by
  have hpair := zero_companion_bad_blocker_avoids_pair_xors c hcan F B
  have h0r : (0 : Nat) ≠ r := by
    intro h
    apply hpair.2
    rw [hr, h]
  have hrootR : F.root ≠ r := by
    intro h
    apply hpair.1
    rw [hr, h]
  have h0root : (0 : Nat) ≠ F.root := Nat.ne_of_lt F.root_pos
  have h0q : (0 : Nat) ≠ F.q := F.q_ne_zero.symm
  have hrootQ : F.root ≠ F.q := F.q_ne_root.symm
  have hrootLen : F.root < c.length :=
    Nat.lt_trans (Nat.lt_succ_self F.root) F.root_lt
  have h0len : 0 < c.length := Nat.lt_trans F.root_pos hrootLen
  have hrLen : r < c.length := by
    obtain ⟨w, hwire, hlt, _⟩ :=
      bad_witness_blocker_is_earlier_gate c hcan F.k_lt B
    have hrw : r = w := by
      injection (hr.symm.trans hwire)
    subst w
    exact Nat.lt_trans hlt B.first_lt
  cases hfn : (c.getD r GATE_DEFAULT).fn with
  | andLike a b cc => exact ⟨a, b, cc, rfl⟩
  | xorLike rb =>
      have h0mem := L4R9ListCore.mem_xorPositions c h0len F.zero_fn
      have hrootMem :=
        L4R9ListCore.mem_xorPositions c hrootLen F.root_fn
      have hqMem := L4R9ListCore.mem_xorPositions c F.q_lt hqfn
      have hrMem := L4R9ListCore.mem_xorPositions c hrLen hfn
      have hqR : F.q ≠ r := hrq.symm
      have hdistinct :
          ([0, F.root, F.q, r] : List Nat).Nodup := by
        simp [List.nodup_cons, h0root, h0q, h0r,
          hrootQ, hrootR, hqR]
      have hsubset : ∀ p, p ∈ ([0, F.root, F.q, r] : List Nat) →
          p ∈ L4R9ListCore.xorPositions c := by
        intro p hp
        have hp' : p = 0 ∨ p = F.root ∨ p = F.q ∨ p = r := by
          simpa using hp
        rcases hp' with h | h | h | h
        · subst p
          exact h0mem
        · subst p
          exact hrootMem
        · subst p
          exact hqMem
        · subst p
          exact hrMem
      have hfour : 4 ≤ (L4R9ListCore.xorPositions c).length :=
        L4R9ListCore.nodup_subset_length_le
          ([0, F.root, F.q, r] : List Nat)
          (L4R9ListCore.xorPositions c) hdistinct hsubset
      have hge : 4 ≤ Xcount c := by
        simpa only [L4R9ListCore.xorPositions_length] using hfour
      have hle : Xcount c ≤ 3 :=
        L4Canonical.sixGate_Xcount_le_three hcan.1
      omega

/-- If q is the third XOR fed by the retained root, its bad-witness blocker
is a distinct AND gate fed only by earlier gate outputs. -/
theorem zero_companion_xor_root_source_bad_path_shape
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k) {qb : Bool}
    (hqfn : (c.getD F.q GATE_DEFAULT).fn = .xorLike qb)
    (hgroot : F.g = F.root) :
    ∃ r : Nat, ∃ a b cc : Bool, ∃ d e : Nat,
      B.blocker = .gate r ∧ r < B.first ∧ r ≠ F.q ∧
      (c.getD r GATE_DEFAULT).fn = .andLike a b cc ∧
      (c.getD r GATE_DEFAULT).lhs = .gate d ∧
      (c.getD r GATE_DEFAULT).rhs = .gate e := by
  obtain ⟨r, hblocker, hr, hcut⟩ :=
    zero_companion_bad_blocker_gate_source_cut c hcan F B
  have hrq : r ≠ F.q := by
    intro h
    subst r
    exact zero_companion_bad_blocker_not_q_xor_root
      c hcan F B hqfn hgroot hblocker
  obtain ⟨a, b, cc, hfn⟩ :=
    zero_companion_bad_blocker_and_of_third_xor
      c hcan F B hblocker hrq hqfn
  rcases hcut with hq | ⟨d, e, hd, he⟩
  · exact False.elim (hrq hq)
  · exact ⟨r, a, b, cc, d, e, hblocker, hr, hrq,
      hfn, hd, he⟩

/-- The actual q-source cannot itself be the blocker: it would feed both q
and the distinct first AND, contrary to its private-or-root reader count. -/
theorem zero_companion_bad_blocker_ne_companion_source
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (B : R1Star.BadWitness c F.k) :
    B.blocker ≠ .gate F.g := by
  intro hblocker
  have hpair := zero_companion_bad_blocker_avoids_pair_xors c hcan F B
  have hqRead : (c.getD F.q GATE_DEFAULT).lhs = .gate F.g ∨
      (c.getD F.q GATE_DEFAULT).rhs = .gate F.g := by
    rcases F.q_shape with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  have hpRead : (c.getD B.first GATE_DEFAULT).lhs = .gate F.g ∨
      (c.getD B.first GATE_DEFAULT).rhs = .gate F.g := by
    rcases B.blocker_operand with h | h
    · exact Or.inr (h.2.trans hblocker)
    · exact Or.inl (h.2.trans hblocker)
  have hfirstNeQ : B.first ≠ F.q :=
    zero_companion_bad_witness_first_ne_reader c hcan F B
  rcases zero_companion_frontier_source_root_or_private c hcan F with
    hroot | hdeg
  · apply hpair.1
    rw [hblocker, hroot]
  · have hreader := R1Star.gate_reader_unique_of_outDeg_one
      c F.g F.q B.first hdeg F.q_lt B.first_lt hqRead hpRead
    exact hfirstNeQ hreader.symm

end L4R4SecondReaderAND
