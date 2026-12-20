import KnuthConjecture.Small.L4R4OtherOperandFrontier
import KnuthConjecture.Small.L4R4ResidualCofactorObstructions

set_option autoImplicit false
namespace L4Parity
open L4Canonical
open L4ActualGraphCounts
open L4FormulaUnrollBridge
open L4GraphReducedMinimal
open L4R3Antichain
open L4R3CascadeLength
open L4R3ReplaceGateAt
open L4R3RestrictionBridge
open L4R1Paths
open L4SixGateActualSlack
open R1Star
open CircuitTwoBadBridge

structure ShapeAFullFrontierCert (c : Circuit) where
  i : Nat
  m : Nat
  t : Nat
  u : Nat
  k : Nat
  n : Nat
  j : Nat
  r : Nat
  g : Nat
  q : Nat
  e : Nat
  v : Nat
  s : Bool
  b : Bool
  hi : i < 4
  hj : j < 4
  hk : k < 4
  hr : r < 4
  hij : i ≠ j
  hik : i ≠ k
  hjk : j ≠ k
  hri : r ≠ i
  hrj : r ≠ j
  hrk : r ≠ k
  h0fn : (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike s
  h0read :
    (c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∨
    (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i
  hmPos : 0 < m
  hmt : m < t
  ht : t < c.length
  hblock : BlockedDirectAndAt c i m false
  huPos : 0 < u
  hreadM : ReadsGateAt c t m
  huniqM : ∀ z : Nat, z < c.length → ReadsGateAt c z m → z = t
  hum : u < m
  hmShape :
    ((c.getD m GATE_DEFAULT).lhs = Wire.inp i ∧
      (c.getD m GATE_DEFAULT).rhs = Wire.gate u) ∨
    ((c.getD m GATE_DEFAULT).rhs = Wire.inp i ∧
      (c.getD m GATE_DEFAULT).lhs = Wire.gate u)
  hUdeg : gateOutDeg c u = 2
  hUfn : (c.getD u GATE_DEFAULT).fn = GateFn.xorLike b
  hnLt : n < c.length
  hdk : inpOutDeg c k = 1
  hNdirect : IsDirectAndConsumerAt c k n
  hdj : inpOutDeg c j = 1
  hug : u < g
  hgn : g < n
  hNshape :
    ((c.getD n GATE_DEFAULT).lhs = Wire.inp k ∧
      (c.getD n GATE_DEFAULT).rhs = Wire.gate g) ∨
    ((c.getD n GATE_DEFAULT).rhs = Wire.inp k ∧
      (c.getD n GATE_DEFAULT).lhs = Wire.gate g)
  hprivateJ : Nonempty (PrivateXorInto c j u)
  heNeM : e ≠ m
  heLt : e < c.length
  heReadsU : gateReads c e (Wire.gate u)
  hQdirect : IsDirectAndConsumerAt c r q
  hqm : q ≠ m
  hqn : q ≠ n
  hmn : m ≠ n
  hiDeg : inpOutDeg c i = 2
  hrDeg : inpOutDeg c r = 2
  hotherGateDeg :
    ∀ z, z + 1 < c.length → z ≠ u → gateOutDeg c z = 1
  hqInternal : q + 1 < c.length
  hgIsMOrQ : g = m ∨ g = q
  hgQIndex : g = q → u = 1
  hgMIndex : g = m → (u = 1 ∨ (u = 2 ∧ q = 1 ∧ m = 3 ∧ n = 4))
  hvq : v < q
  hQshape :
    ((c.getD q GATE_DEFAULT).lhs = Wire.inp r ∧
      (c.getD q GATE_DEFAULT).rhs = Wire.gate v) ∨
    ((c.getD q GATE_DEFAULT).rhs = Wire.inp r ∧
      (c.getD q GATE_DEFAULT).lhs = Wire.gate v)
  hvCase : v = 0 ∨ v = u ∨ v = m ∨ v = n

theorem canonical40_shapeA_full_frontier_cert
    (c : Circuit) (hcan : Canonical40 c) (hno : NoInputAND c)
    (hp3 : 3 ≤ p c) :
    Nonempty (ShapeAFullFrontierCert c) := by
  obtain ⟨i, m, t, u, k, n, j, r, g, q, e, v, s, b,
    hi, hj, hk, hr, hij, hik, hjk, hri, hrj, hrk,
    h0fn, h0read, hmPos, hmt, ht, hblock, hreadM, huniqM,
    huPos, hum, hmShape, hUdeg, hUfn,
    hdk, hdj, hiDeg, hrDeg, hNdirect, hQdirect,
    hug, hgn, hNshape, hprivateJ, heNeM, heLt, heReadsU,
    hvq, hQshape, hvCase,
    hmn, hmq, hqn, hqInternal, hotherGateDeg,
    hgIsMOrQ, hgQIndex, hgMIndex⟩ :=
    canonical40_p_ge_three_fourth_and_source_slot_full c hcan hno hp3
  exact ⟨{
    i := i
    m := m
    t := t
    u := u
    k := k
    n := n
    j := j
    r := r
    g := g
    q := q
    e := e
    v := v
    s := s
    b := b
    hi := hi
    hj := hj
    hk := hk
    hr := hr
    hij := hij
    hik := hik
    hjk := hjk
    hri := hri
    hrj := hrj
    hrk := hrk
    h0fn := h0fn
    h0read := h0read
    hmPos := hmPos
    hmt := hmt
    ht := ht
    hblock := hblock
    huPos := huPos
    hreadM := hreadM
    huniqM := huniqM
    hum := hum
    hmShape := hmShape
    hUdeg := hUdeg
    hUfn := hUfn
    hnLt := hNdirect.1
    hdk := hdk
    hNdirect := hNdirect
    hdj := hdj
    hug := hug
    hgn := hgn
    hNshape := hNshape
    hprivateJ := hprivateJ
    heNeM := heNeM
    heLt := heLt
    heReadsU := heReadsU
    hQdirect := hQdirect
    hqm := hmq.symm
    hqn := hqn
    hmn := hmn
    hiDeg := hiDeg
    hrDeg := hrDeg
    hotherGateDeg := hotherGateDeg
    hqInternal := hqInternal
    hgIsMOrQ := hgIsMOrQ
    hgQIndex := hgQIndex
    hgMIndex := hgMIndex
    hvq := hvq
    hQshape := hQshape
    hvCase := hvCase
  }⟩

private def OrientedOperands
    (gd : GateDef) (swap : Bool) (x y : Wire) : Prop :=
  match swap with
  | false => gd.lhs = x ∧ gd.rhs = y
  | true => gd.lhs = y ∧ gd.rhs = x

private def orientedEval
    (fn : GateFn) (swap : Bool) (x y : Bool) : Bool :=
  match swap with
  | false => evalGate fn x y
  | true => evalGate fn y x

private def swappedGateFn : GateFn → GateFn
  | .xorLike bias => .xorLike bias
  | .andLike a b cc => .andLike b a cc

private theorem orientedEval_as_evalGate
    (fn : GateFn) (sw x y : Bool) :
    orientedEval fn sw x y =
      evalGate (if sw then swappedGateFn fn else fn) x y := by
  cases sw with
  | false => rfl
  | true =>
      cases fn with
      | xorLike bias =>
          simp [orientedEval, swappedGateFn, evalGate, Bool.xor_comm x y]
      | andLike a b cc =>
          simp [orientedEval, swappedGateFn, evalGate, Bool.and_comm]

private theorem orientedOperands_of_pair
    (gd : GateDef) (x y : Wire)
    (h : (gd.lhs = x ∧ gd.rhs = y) ∨
         (gd.rhs = x ∧ gd.lhs = y)) :
    ∃ swap : Bool, OrientedOperands gd swap x y := by
  rcases h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, ⟨h.2, h.1⟩⟩

private theorem orientedOperands_of_natural_pair
    (gd : GateDef) (x y : Wire)
    (h : (gd.lhs = x ∧ gd.rhs = y) ∨
         (gd.lhs = y ∧ gd.rhs = x)) :
    ∃ swap : Bool, OrientedOperands gd swap x y := by
  rcases h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private theorem runCircuitAux_getD_oriented
    (x : Nat → Bool) (c : Circuit) (hwf : WFFrom 0 c)
    {p : Nat} (hp : p < c.length)
    (fn : GateFn) (swap : Bool) (wl wr : Wire)
    (hfn : (c.getD p GATE_DEFAULT).fn = fn)
    (hop : OrientedOperands (c.getD p GATE_DEFAULT) swap wl wr) :
    (runCircuitAux x [] c).getD p false =
      orientedEval fn swap
        (computedWireFrom x [] c wl)
        (computedWireFrom x [] c wr) := by
  have hlocal := runCircuitAux_getD_local x [] c hwf hp
  dsimp only at hlocal
  rw [hlocal, hfn]
  cases swap with
  | false =>
      simp only [OrientedOperands] at hop
      simp only [orientedEval]
      rw [hop.1, hop.2]
  | true =>
      simp only [OrientedOperands] at hop
      simp only [orientedEval]
      rw [hop.1, hop.2]

private theorem orientedEval_xor
    (bias swap x y : Bool) :
    orientedEval (.xorLike bias) swap x y =
      evalGate (.xorLike bias) x y := by
  cases swap with
  | false => rfl
  | true => simp [orientedEval, evalGate, Bool.xor_comm]

private theorem evalGate_andLike_swap
    (a b cc x y : Bool) :
    evalGate (.andLike a b cc) y x =
      evalGate (.andLike b a cc) x y := by
  simp [evalGate, Bool.and_comm]

private theorem oriented_andLike_is_andLike
    (swap a b cc : Bool) :
    ∃ a' b' cc' : Bool,
      ∀ x y : Bool,
        orientedEval (.andLike a b cc) swap x y =
          evalGate (.andLike a' b' cc') x y := by
  cases swap with
  | false => exact ⟨a, b, cc, fun _ _ => rfl⟩
  | true =>
      refine ⟨b, a, cc, ?_⟩
      intro x y
      exact evalGate_andLike_swap a b cc x y

private theorem input_reader_mem_shapeA
    (c : Circuit) {i p : Nat}
    (hp : p < c.length)
    (hread : gateReads c p (Wire.inp i)) :
    p ∈ readersOfWire c (Wire.inp i) := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hp, ?_⟩
  unfold refsWireB
  rcases hread with h | h
  · rw [h]
    simp
  · rw [h]
    simp

private theorem three_distinct_input_readers_impossible
    (c : Circuit) {i p q r : Nat}
    (hdeg : inpOutDeg c i = 2)
    (hp : p < c.length) (hq : q < c.length) (hr : r < c.length)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hreadP : gateReads c p (Wire.inp i))
    (hreadQ : gateReads c q (Wire.inp i))
    (hreadR : gateReads c r (Wire.inp i)) :
    False := by
  have hpMem := input_reader_mem_shapeA c hp hreadP
  have hqMem := input_reader_mem_shapeA c hq hreadQ
  have hrMem := input_reader_mem_shapeA c hr hreadR
  have hthree :
      3 ≤ (readersOfWire c (Wire.inp i)).length :=
    L4R1Counting.list_length_ge_three_of_mem_pairwise
      hpMem hqMem hrMem hpq hpr hqr
  rw [readers_input_length_eq_outDeg, hdeg] at hthree
  omega

private theorem source4Before_input_or_gate_shapeA
    {q : Nat} {w : Wire}
    (h : Source4Before q w) :
    (∃ j : Nat, j < 4 ∧ w = Wire.inp j) ∨
    (∃ u : Nat, u < q ∧ w = Wire.gate u) := by
  cases h with
  | inp j hj => exact Or.inl ⟨j, hj, rfl⟩
  | gate u hu => exact Or.inr ⟨u, hu, rfl⟩

private theorem gate0_other_primary
    (c : Circuit) (hwf : WFFrom 0 c) (hred : GraphReduced 4 c)
    {i : Nat}
    (h0lt : 0 < c.length)
    (hreadI : gateReads c 0 (Wire.inp i)) :
    ∃ z : Nat, z < 4 ∧ z ≠ i ∧
      (((c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∧
        (c.getD 0 GATE_DEFAULT).rhs = Wire.inp z) ∨
       ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp z ∧
        (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i)) := by
  obtain ⟨hL, hR, hne⟩ :=
    graphReduced4_sources_valid_distinct c hwf hred h0lt
  have leftInput : ∃ a, a < 4 ∧ (c.getD 0 GATE_DEFAULT).lhs = Wire.inp a := by
    rcases source4Before_input_or_gate_shapeA hL with
      ⟨a, ha, hwa⟩ | ⟨a, ha, _⟩
    · exact ⟨a, ha, hwa⟩
    · omega
  have rightInput : ∃ a, a < 4 ∧ (c.getD 0 GATE_DEFAULT).rhs = Wire.inp a := by
    rcases source4Before_input_or_gate_shapeA hR with
      ⟨a, ha, hwa⟩ | ⟨a, ha, _⟩
    · exact ⟨a, ha, hwa⟩
    · omega
  obtain ⟨a, ha, hwa⟩ := leftInput
  obtain ⟨b, hb, hwb⟩ := rightInput
  rcases hreadI with hiL | hiR
  · have hai : a = i := by
      have : Wire.inp a = Wire.inp i := hwa.symm.trans hiL
      injection this
    have hwaI : (c.getD 0 GATE_DEFAULT).lhs = Wire.inp i := by
      simpa [hai] using hwa
    have hbi : b ≠ i := by
      intro h
      subst b
      exact hne (hwaI.trans hwb.symm)
    exact ⟨b, hb, hbi, Or.inl ⟨hwaI, hwb⟩⟩
  · have hbi : b = i := by
      have : Wire.inp b = Wire.inp i := hwb.symm.trans hiR
      injection this
    have hwbI : (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i := by
      simpa [hbi] using hwb
    have hai : a ≠ i := by
      intro h
      subst a
      exact hne (hwa.trans hwbI.symm)
    exact ⟨a, ha, hai, Or.inr ⟨hwa, hwbI⟩⟩

private theorem gate1_other_source
    (c : Circuit) (hwf : WFFrom 0 c) (hred : GraphReduced 4 c)
    {w : Wire}
    (h1lt : 1 < c.length)
    (hread : gateReads c 1 w) :
    ∃ z : Wire,
      Source4Before 1 z ∧ z ≠ w ∧
      (((c.getD 1 GATE_DEFAULT).lhs = w ∧
        (c.getD 1 GATE_DEFAULT).rhs = z) ∨
       ((c.getD 1 GATE_DEFAULT).lhs = z ∧
        (c.getD 1 GATE_DEFAULT).rhs = w)) := by
  obtain ⟨hL, hR, hne⟩ :=
    graphReduced4_sources_valid_distinct c hwf hred h1lt
  rcases hread with hwL | hwR
  · refine ⟨(c.getD 1 GATE_DEFAULT).rhs, hR, ?_, Or.inl ⟨hwL, rfl⟩⟩
    intro heq
    exact hne (hwL.trans heq.symm)
  · refine ⟨(c.getD 1 GATE_DEFAULT).lhs, hL, ?_, Or.inr ⟨rfl, hwR⟩⟩
    intro heq
    exact hne (heq.trans hwR.symm)

private theorem privateXorPath_terminal_shape_shapeA
    {c : Circuit} {j : Nat} {w : Wire}
    (P : PrivateXorPath c j w) :
    w = Wire.inp j ∨ ∃ q : Nat, w = Wire.gate q := by
  cases P with
  | input => exact Or.inl rfl
  | @gate_l q bit hfn hprivate hsub => exact Or.inr ⟨q, rfl⟩
  | @gate_r q bit hfn hprivate hsub => exact Or.inr ⟨q, rfl⟩

private theorem exact_pair_from_two_reads
    (gd : GateDef) {i j : Nat} (hij : i ≠ j)
    (hi : gd.lhs = Wire.inp i ∨ gd.rhs = Wire.inp i)
    (hj : gd.lhs = Wire.inp j ∨ gd.rhs = Wire.inp j) :
    (gd.lhs = Wire.inp i ∧ gd.rhs = Wire.inp j) ∨
    (gd.lhs = Wire.inp j ∧ gd.rhs = Wire.inp i) := by
  rcases hi with hiL | hiR
  · rcases hj with hjL | hjR
    · have hwire : Wire.inp i = Wire.inp j := hiL.symm.trans hjL
      have hindex : i = j := by injection hwire
      exact False.elim (hij hindex)
    · exact Or.inl ⟨hiL, hjR⟩
  · rcases hj with hjL | hjR
    · exact Or.inr ⟨hjL, hiR⟩
    · have hwire : Wire.inp i = Wire.inp j := hiR.symm.trans hjR
      have hindex : i = j := by injection hwire
      exact False.elim (hij hindex)

/-- The two possible syntactic XOR trees at slots 0 and 1. -/
private theorem shapeA_xor_tree_orientations
    (c : Circuit) (hcan : Canonical40 c)
    {i j k r m n q : Nat}
    (hi : i < 4) (hj : j < 4) (hk : k < 4) (hr : r < 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hri : r ≠ i) (hrj : r ≠ j) (hrk : r ≠ k)
    (h0read : gateReads c 0 (Wire.inp i))
    (hmLt : m < c.length) (hm1 : 1 < m)
    (hmRead : gateReads c m (Wire.inp i))
    (hnLt : n < c.length) (hn1 : 1 < n)
    (hnRead : gateReads c n (Wire.inp k))
    (hqLt : q < c.length) (hq1 : 1 < q)
    (hqRead : gateReads c q (Wire.inp r))
    (hiDeg : inpOutDeg c i = 2)
    (hrDeg : inpOutDeg c r = 2)
    (hdj : inpOutDeg c j = 1)
    (hdk : inpOutDeg c k = 1)
    (Pj : PrivateXorInto c j 1) :
    ∃ sw0 sw1 : Bool,
      ((OrientedOperands (c.getD 0 GATE_DEFAULT) sw0
          (Wire.inp i) (Wire.inp j) ∧
        OrientedOperands (c.getD 1 GATE_DEFAULT) sw1
          (Wire.gate 0) (Wire.inp r)) ∨
       (OrientedOperands (c.getD 0 GATE_DEFAULT) sw0
          (Wire.inp i) (Wire.inp r) ∧
        OrientedOperands (c.getD 1 GATE_DEFAULT) sw1
          (Wire.gate 0) (Wire.inp j))) := by
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hred : GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have h0lt : 0 < c.length := by rw [hcan.1.2.2]; omega
  have h1lt : 1 < c.length := by rw [hcan.1.2.2]; omega

  rcases privateXorPath_terminal_shape_shapeA Pj.carrier_path with
    hcarrierJ | ⟨z, hcarrierGate⟩

  · have hreadJ1 : gateReads c 1 (Wire.inp j) := by
      have h := Pj.carrier_operand
      simpa only [gateReads, hcarrierJ] using h
    obtain ⟨x, hx, hxi, h0shapeX⟩ :=
      gate0_other_primary c hcan.1.1 hred h0lt h0read
    have hreadX0 : gateReads c 0 (Wire.inp x) := by
      rcases h0shapeX with h | h
      · exact Or.inr h.2
      · exact Or.inl h.1
    have hxj : x ≠ j := by
      intro hxj
      subst x
      have heq := inp_reader_unique_of_outDeg_one
        c j 0 1 hdj h0lt h1lt hreadX0 hreadJ1
      omega
    have hxk : x ≠ k := by
      intro hxk
      subst x
      have heq := inp_reader_unique_of_outDeg_one
        c k 0 n hdk h0lt hnLt hreadX0 hnRead
      omega
    have hxr : x = r := by omega
    subst x
    have h0pairIR := h0shapeX

    obtain ⟨w, hwsrc, hwne, h1shapeW⟩ :=
      gate1_other_source c hcan.1.1 hred h1lt hreadJ1
    rcases source4Before_input_or_gate_shapeA hwsrc with
      ⟨x, hx, hwx⟩ | ⟨z, hz, hwz⟩
    · have hxi' : x ≠ i := by
        intro hxi'
        subst x
        have hreadI1 : gateReads c 1 (Wire.inp i) := by
          rw [hwx] at h1shapeW
          rcases h1shapeW with h | h
          · exact Or.inr h.2
          · exact Or.inl h.1
        exact three_distinct_input_readers_impossible
          c hiDeg h0lt hmLt h1lt
          (by omega) (by omega) (by omega)
          h0read hmRead hreadI1
      have hxj' : x ≠ j := by
        intro hxj'
        subst x
        exact hwne hwx
      have hxk' : x ≠ k := by
        intro hxk'
        subst x
        have hreadK1 : gateReads c 1 (Wire.inp k) := by
          rw [hwx] at h1shapeW
          rcases h1shapeW with h | h
          · exact Or.inr h.2
          · exact Or.inl h.1
        have heq := inp_reader_unique_of_outDeg_one
          c k 1 n hdk h1lt hnLt hreadK1 hnRead
        omega
      have hxr' : x ≠ r := by
        intro hxr'
        subst x
        have hreadR1 : gateReads c 1 (Wire.inp r) := by
          rw [hwx] at h1shapeW
          rcases h1shapeW with h | h
          · exact Or.inr h.2
          · exact Or.inl h.1
        exact three_distinct_input_readers_impossible
          c hrDeg h0lt hqLt h1lt
          (by omega) (by omega) (by omega)
          hreadX0 hqRead hreadR1
      omega
    · have hz0 : z = 0 := by omega
      subst z
      rw [hwz] at h1shapeW
      obtain ⟨sw0, hsw0⟩ :=
        orientedOperands_of_natural_pair (c.getD 0 GATE_DEFAULT)
          (Wire.inp i) (Wire.inp r) h0pairIR
      obtain ⟨sw1, hsw1⟩ :=
        orientedOperands_of_natural_pair (c.getD 1 GATE_DEFAULT)
          (Wire.gate 0) (Wire.inp j) h1shapeW.symm
      exact ⟨sw0, sw1, Or.inr ⟨hsw0, hsw1⟩⟩

  · have hreadCarrier : gateReads c 1 (Wire.gate z) := by
      have h := Pj.carrier_operand
      simpa only [gateReads, hcarrierGate] using h
    have hz1 : z < 1 := lt_of_gateReads_gate c hwf h1lt hreadCarrier
    have hz0 : z = 0 := by omega
    subst z
    have hread01 : gateReads c 1 (Wire.gate 0) := hreadCarrier
    have hdep0 : SynDepends c j (Wire.gate 0) := by
      have hdep := CircuitTwoBadBridge.PrivateXorPath.synDepends Pj.carrier_path
      simpa [hcarrierGate] using hdep
    obtain ⟨z, hzle, hreadJz⟩ :=
      synDepends_gate_has_input_reader c hwf hdep0 rfl h0lt
    have hz0' : z = 0 := by omega
    subst z
    have hreadJ0 : gateReads c 0 (Wire.inp j) := hreadJz
    have h0pairIJ :=
      exact_pair_from_two_reads (c.getD 0 GATE_DEFAULT) hij h0read hreadJ0

    obtain ⟨w, hwsrc, hwne, h1shapeW⟩ :=
      gate1_other_source c hcan.1.1 hred h1lt hread01
    rcases source4Before_input_or_gate_shapeA hwsrc with
      ⟨x, hx, hwx⟩ | ⟨z, hz, hwz⟩
    · have hxi' : x ≠ i := by
        intro hxi'
        subst x
        have hreadI1 : gateReads c 1 (Wire.inp i) := by
          rw [hwx] at h1shapeW
          rcases h1shapeW with h | h
          · exact Or.inr h.2
          · exact Or.inl h.1
        exact three_distinct_input_readers_impossible
          c hiDeg h0lt hmLt h1lt
          (by omega) (by omega) (by omega)
          h0read hmRead hreadI1
      have hxj' : x ≠ j := by
        intro hxj'
        subst x
        have hreadJ1 : gateReads c 1 (Wire.inp j) := by
          rw [hwx] at h1shapeW
          rcases h1shapeW with h | h
          · exact Or.inr h.2
          · exact Or.inl h.1
        have heq := inp_reader_unique_of_outDeg_one
          c j 0 1 hdj h0lt h1lt hreadJ0 hreadJ1
        omega
      have hxk' : x ≠ k := by
        intro hxk'
        subst x
        have hreadK1 : gateReads c 1 (Wire.inp k) := by
          rw [hwx] at h1shapeW
          rcases h1shapeW with h | h
          · exact Or.inr h.2
          · exact Or.inl h.1
        have heq := inp_reader_unique_of_outDeg_one
          c k 1 n hdk h1lt hnLt hreadK1 hnRead
        omega
      have hxr : x = r := by omega
      subst x
      rw [hwx] at h1shapeW
      obtain ⟨sw0, hsw0⟩ :=
        orientedOperands_of_natural_pair (c.getD 0 GATE_DEFAULT)
          (Wire.inp i) (Wire.inp j) h0pairIJ
      obtain ⟨sw1, hsw1⟩ :=
        orientedOperands_of_natural_pair (c.getD 1 GATE_DEFAULT)
          (Wire.gate 0) (Wire.inp r) h1shapeW
      exact ⟨sw0, sw1, Or.inl ⟨hsw0, hsw1⟩⟩
    · have hz0'' : z = 0 := by omega
      subst z
      exact False.elim (hwne hwz)

private theorem no_gate_read_of_input_gate_shape
    (c : Circuit) {p a g z : Nat}
    (hgz : z ≠ g)
    (hshape :
      ((c.getD p GATE_DEFAULT).lhs = Wire.inp a ∧
        (c.getD p GATE_DEFAULT).rhs = Wire.gate g) ∨
      ((c.getD p GATE_DEFAULT).rhs = Wire.inp a ∧
        (c.getD p GATE_DEFAULT).lhs = Wire.gate g)) :
    ¬ gateReads c p (Wire.gate z) := by
  intro hread
  rcases hshape with h | h
  · rcases hread with hzL | hzR
    · rw [h.1] at hzL
      cases hzL
    · have hw : Wire.gate z = Wire.gate g := hzR.symm.trans h.2
      have : z = g := by injection hw
      exact hgz this
  · rcases hread with hzL | hzR
    · have hw : Wire.gate z = Wire.gate g := hzL.symm.trans h.2
      have : z = g := by injection hw
      exact hgz this
    · rw [h.1] at hzR
      cases hzR

private theorem two_gate_reads_exact
    (c : Circuit) {p m n : Nat}
    (hmn : m ≠ n)
    (hm : gateReads c p (Wire.gate m))
    (hn : gateReads c p (Wire.gate n)) :
    ((c.getD p GATE_DEFAULT).lhs = Wire.gate m ∧
      (c.getD p GATE_DEFAULT).rhs = Wire.gate n) ∨
    ((c.getD p GATE_DEFAULT).lhs = Wire.gate n ∧
      (c.getD p GATE_DEFAULT).rhs = Wire.gate m) := by
  rcases hm with hmL | hmR
  · rcases hn with hnL | hnR
    · have hw : Wire.gate m = Wire.gate n := hmL.symm.trans hnL
      have hidx : m = n := by injection hw
      exact False.elim (hmn hidx)
    · exact Or.inl ⟨hmL, hnR⟩
  · rcases hn with hnL | hnR
    · exact Or.inr ⟨hnL, hmR⟩
    · have hw : Wire.gate m = Wire.gate n := hmR.symm.trans hnR
      have hidx : m = n := by injection hw
      exact False.elim (hmn hidx)

private theorem three_distinct_gate_reads_impossible
    (c : Circuit) {p a b d : Nat}
    (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (ha : gateReads c p (Wire.gate a))
    (hb : gateReads c p (Wire.gate b))
    (hd : gateReads c p (Wire.gate d)) :
    False := by
  rcases two_gate_reads_exact c hab ha hb with h | h
  · change (c.getD p GATE_DEFAULT).lhs = Wire.gate d ∨
        (c.getD p GATE_DEFAULT).rhs = Wire.gate d at hd
    rw [h.1, h.2] at hd
    rcases hd with hd | hd
    · exact hda (by injection hd.symm)
    · exact hdb (by injection hd.symm)
  · change (c.getD p GATE_DEFAULT).lhs = Wire.gate d ∨
        (c.getD p GATE_DEFAULT).rhs = Wire.gate d at hd
    rw [h.1, h.2] at hd
    rcases hd with hd | hd
    · exact hdb (by injection hd.symm)
    · exact hda (by injection hd.symm)

private theorem false_blocked_run_value
    (c : Circuit) (hwf : WFFrom 0 c)
    {i m : Nat} {a b cc : Bool}
    (hm : m < c.length)
    (hfn : (c.getD m GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hside :
      (((c.getD m GATE_DEFAULT).lhs = Wire.inp i ∧ false = a) ∨
       ((c.getD m GATE_DEFAULT).rhs = Wire.inp i ∧ false = b)))
    (x : Nat → Bool) (hxi : x i = false) :
    (runCircuitAux x [] c).getD m false = cc := by
  have hlocal := runCircuitAux_getD_local x [] c hwf hm
  dsimp only at hlocal
  rw [hfn] at hlocal
  rcases hside with h | h
  · rw [h.1] at hlocal
    simp only [computedWireFrom, List.nil_append, getWire, hxi] at hlocal
    calc
      (runCircuitAux x [] c).getD m false =
          evalGate (.andLike a b cc) false
            (computedWireFrom x [] c (c.getD m GATE_DEFAULT).rhs) := hlocal
      _ = cc := by
        rw [← h.2]
        exact andLike_blocked_left false b cc _
  · rw [h.1] at hlocal
    simp only [computedWireFrom, List.nil_append, getWire, hxi] at hlocal
    calc
      (runCircuitAux x [] c).getD m false =
          evalGate (.andLike a b cc)
            (computedWireFrom x [] c (c.getD m GATE_DEFAULT).lhs) false := hlocal
      _ = cc := by
        rw [← h.2]
        exact andLike_blocked_right a false cc _

private theorem xor_tree_normalize
    (x y s b : Bool) :
    evalGate (.xorLike b)
        (evalGate (.xorLike s) false x) y =
      xor (xor x y) (xor s b) := by
  simp only [evalGate]
  calc
    xor (xor (xor (xor false x) s) y) b =
        xor (xor (xor x s) y) b := by simp
    _ = xor (xor x (xor s y)) b := by
      rw [L4R3TrueBlockedOutput.xor_assoc_bool x s y]
    _ = xor (xor x (xor y s)) b := by
      rw [Bool.xor_comm s y]
    _ = xor (xor (xor x y) s) b := by
      rw [← L4R3TrueBlockedOutput.xor_assoc_bool]
    _ = xor (xor x y) (xor s b) := by
      rw [L4R3TrueBlockedOutput.xor_assoc_bool]

private theorem xor_tree_run_value
    (c : Circuit) (hwf : WFFrom 0 c)
    {i a bidx : Nat} {s b sw0 sw1 : Bool}
    (h0lt : 0 < c.length) (h1lt : 1 < c.length)
    (h0fn : (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike s)
    (h1fn : (c.getD 1 GATE_DEFAULT).fn = GateFn.xorLike b)
    (h0shape : OrientedOperands (c.getD 0 GATE_DEFAULT) sw0
      (Wire.inp i) (Wire.inp a))
    (h1shape : OrientedOperands (c.getD 1 GATE_DEFAULT) sw1
      (Wire.gate 0) (Wire.inp bidx))
    (x : Nat → Bool) (hxi : x i = false) :
    (runCircuitAux x [] c).getD 1 false =
      xor (xor (x a) (x bidx)) (xor s b) := by
  have h0 := runCircuitAux_getD_oriented
    x c hwf h0lt (.xorLike s) sw0 (Wire.inp i) (Wire.inp a)
    h0fn h0shape
  rw [orientedEval_xor] at h0
  have h0' :
      (runCircuitAux x [] c).getD 0 false =
        evalGate (.xorLike s) false (x a) := by
    simpa [computedWireFrom, getWire, hxi] using h0
  have h1 := runCircuitAux_getD_oriented
    x c hwf h1lt (.xorLike b) sw1 (Wire.gate 0) (Wire.inp bidx)
    h1fn h1shape
  rw [orientedEval_xor] at h1
  calc
    (runCircuitAux x [] c).getD 1 false =
        evalGate (.xorLike b)
          (computedWireFrom x [] c (Wire.gate 0))
          (x bidx) := by
      simpa [computedWireFrom, getWire] using h1
    _ = evalGate (.xorLike b)
          (evalGate (.xorLike s) false (x a)) (x bidx) := by
      simp only [computedWireFrom, List.nil_append, getWire]
      rw [h0']
    _ = xor (xor (x a) (x bidx)) (xor s b) :=
      xor_tree_normalize (x a) (x bidx) s b

private def shapeAInput
    (i j k r : Nat) (jv kv rv : Bool) : Nat → Bool :=
  fun z =>
    if z = i then false
    else if z = j then jv
    else if z = k then kv
    else if z = r then rv
    else false

private def bitCountShapeA (b : Bool) : Nat := if b then 1 else 0

private theorem popcountBelow4_eq_named_shapeA
    (x : Nat → Bool)
    {i r j k : Nat}
    (hi : i < 4) (hr : r < 4) (hj : j < 4) (hk : k < 4)
    (hir : i ≠ r) (hij : i ≠ j) (hik : i ≠ k)
    (hrj : r ≠ j) (hrk : r ≠ k) (hjk : j ≠ k) :
    popcountBelow 4 x =
      bitCountShapeA (x i) + bitCountShapeA (x r) +
      bitCountShapeA (x j) + bitCountShapeA (x k) := by
  have hcases (z : Nat) (hz : z < 4) :
      z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
  have hpop :
      popcountBelow 4 x =
        bitCountShapeA (x 0) + bitCountShapeA (x 1) +
        bitCountShapeA (x 2) + bitCountShapeA (x 3) := by
    calc
      popcountBelow 4 x = popcountBelow 3 x + (if x 3 then 1 else 0) := by
        simpa only [show 4 = 3 + 1 from rfl] using popcountBelow_succ 3 x
      _ = popcountBelow 2 x + (if x 2 then 1 else 0) +
            (if x 3 then 1 else 0) := by
        rw [show 3 = 2 + 1 from rfl, popcountBelow_succ]
      _ = popcountBelow 1 x + (if x 1 then 1 else 0) +
            (if x 2 then 1 else 0) + (if x 3 then 1 else 0) := by
        rw [show 2 = 1 + 1 from rfl, popcountBelow_succ]
      _ = bitCountShapeA (x 0) + bitCountShapeA (x 1) +
            bitCountShapeA (x 2) + bitCountShapeA (x 3) := by
        rw [show 1 = 0 + 1 from rfl, popcountBelow_succ]
        simp [popcountBelow, bitCountShapeA]
  rcases hcases i hi with rfl | rfl | rfl | rfl <;>
  rcases hcases r hr with rfl | rfl | rfl | rfl <;>
  rcases hcases j hj with rfl | rfl | rfl | rfl <;>
  rcases hcases k hk with rfl | rfl | rfl | rfl <;>
  all_goals
    first
    | omega
    | (simp_all [bitCountShapeA, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] <;> omega)

private theorem shapeAInput_mod40
    {i j k r : Nat}
    (hi : i < 4) (hj : j < 4) (hk : k < 4) (hr : r < 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hri : r ≠ i) (hrj : r ≠ j) (hrk : r ≠ k)
    (jv kv rv : Bool) :
    MOD 3 0 4 (shapeAInput i j k r jv kv rv) =
      L4R4BranchCofactorCore.mod40Reduced jv kv rv := by
  let x := shapeAInput i j k r jv kv rv
  have hxi : x i = false := by simp [x, shapeAInput]
  have hxj : x j = jv := by simp [x, shapeAInput, hij.symm]
  have hxk : x k = kv := by
    simp [x, shapeAInput, hik.symm, hjk.symm]
  have hxr : x r = rv := by
    simp [x, shapeAInput, hri, hrj, hrk]
  have hpop := popcountBelow4_eq_named_shapeA x
    hi hr hj hk hri.symm hij hik hrj hrk hjk
  have hpop' :
      popcountBelow 4 x =
        L4R4BranchCofactorCore.bitVal jv +
        L4R4BranchCofactorCore.bitVal kv +
        L4R4BranchCofactorCore.bitVal rv := by
    rw [hpop]
    simp [x, hxi, hxj, hxk, hxr,
      bitCountShapeA, L4R4BranchCofactorCore.bitVal,
      Nat.add_comm, Nat.add_left_comm]
  unfold MOD L4R4BranchCofactorCore.mod40Reduced
  rw [hpop']

/-- Concrete Shape A (`g=q`, `v=u`) is impossible. -/
theorem canonical40_shapeA_branch_impossible
    (c : Circuit) (hcan : Canonical40 c) (_hno : NoInputAND c)
    (_hp3 : 3 ≤ p c)
    (F : ShapeAFullFrontierCert c)
    (hgq : F.g = F.q)
    (hvu : F.v = F.u) :
    False := by
  have hu1 : F.u = 1 := F.hgQIndex hgq

  -- Rewrite only the branch-local copies, preserving the original certificate.
  have hNshapeQ :
      ((c.getD F.n GATE_DEFAULT).lhs = Wire.inp F.k ∧
        (c.getD F.n GATE_DEFAULT).rhs = Wire.gate F.q) ∨
      ((c.getD F.n GATE_DEFAULT).rhs = Wire.inp F.k ∧
        (c.getD F.n GATE_DEFAULT).lhs = Wire.gate F.q) := by
    simpa [hgq] using F.hNshape
  have hQshape1 :
      ((c.getD F.q GATE_DEFAULT).lhs = Wire.inp F.r ∧
        (c.getD F.q GATE_DEFAULT).rhs = Wire.gate 1) ∨
      ((c.getD F.q GATE_DEFAULT).rhs = Wire.inp F.r ∧
        (c.getD F.q GATE_DEFAULT).lhs = Wire.gate 1) := by
    simpa [hvu, hu1] using F.hQshape

  have h1m : 1 < F.m := by
    have hum := F.hum
    omega
  have h1q : 1 < F.q := by
    have hug := F.hug
    omega
  have hqn : F.q < F.n := by simpa [hgq] using F.hgn

  have hMdirect := F.hblock.isDirect
  have hMparts := hMdirect
  rcases hMparts with ⟨_hmLt0, _am0, _bm0, _cm0, _hMfn0, hMreadI⟩
  have hNparts := F.hNdirect
  rcases hNparts with ⟨_hnLt0, _an0, _bn0, _cn0, _hNfn0, hNreadK⟩
  have hQparts := F.hQdirect
  rcases hQparts with ⟨_hqLt0, _aq0, _bq0, _cq0, _hQfn0, hQreadR⟩

  obtain ⟨sw0, sw1, htree⟩ :=
    shapeA_xor_tree_orientations
      c hcan F.hi F.hj F.hk F.hr
      F.hij F.hik F.hjk F.hri F.hrj F.hrk
      F.h0read
      F.hblock.1 h1m hMreadI
      F.hnLt (by omega) hNreadK
      F.hQdirect.1 h1q hQreadR
      F.hiDeg F.hrDeg F.hdj F.hdk
      (Classical.choice (show Nonempty (PrivateXorInto c F.j 1) by
        simpa [hu1] using F.hprivateJ))

  have h0lt : 0 < c.length := by rw [hcan.1.2.2]; omega
  have h1lt : 1 < c.length := by rw [hcan.1.2.2]; omega

  -- The three distinct ANDs occupy the three internal slots 2,3,4.
  have hmInternal : F.m + 1 < c.length :=
    canonical40_direct_and_not_output c hcan F.hi hMdirect
  have hnInternal : F.n + 1 < c.length :=
    canonical40_direct_and_not_output c hcan F.hk F.hNdirect
  have hqInternal := F.hqInternal
  have hqm := F.hqm
  have hqnNe := F.hqn
  have hmn := F.hmn
  have hmt := F.hmt
  rw [hcan.1.2.2] at hmInternal hnInternal hqInternal

  have hqNoM : ¬ gateReads c F.q (Wire.gate F.m) :=
    no_gate_read_of_input_gate_shape c (by omega) hQshape1
  have hnNoM : ¬ gateReads c F.n (Wire.gate F.m) :=
    no_gate_read_of_input_gate_shape c hqm.symm hNshapeQ
  have htNeQ : F.t ≠ F.q := by
    intro h
    apply hqNoM
    simpa only [h, ReadsGateAt, gateReads] using F.hreadM
  have htNeN : F.t ≠ F.n := by
    intro h
    apply hnNoM
    simpa only [h, ReadsGateAt, gateReads] using F.hreadM
  have htLt := F.ht
  have ht5 : F.t = 5 := by
    rw [hcan.1.2.2] at htLt
    omega
  have hreadOutM : gateReads c 5 (Wire.gate F.m) := by
    simpa only [ht5, ReadsGateAt, gateReads] using F.hreadM

  -- n is non-branching. Its unique reader cannot be m, because m reads only
  -- input i and gate 1; the slot arithmetic then forces that reader to be 5.
  have hnNe1 : F.n ≠ 1 := by omega
  have hnDeg : gateOutDeg c F.n = 1 :=
    F.hotherGateDeg F.n
      (by simpa [hcan.1.2.2] using hnInternal)
      (by simpa [hu1] using hnNe1)
  have hreadLen : (readersOfWire c (Wire.gate F.n)).length = 1 := by
    rw [readers_gate_length_eq_outDeg, hnDeg]
  obtain ⟨z, hzReaders⟩ :=
    exists_eq_singleton_of_length_one (readersOfWire c (Wire.gate F.n)) hreadLen
  have hzMem : z ∈ readersOfWire c (Wire.gate F.n) := by
    rw [hzReaders]
    simp
  have hzLt : z < c.length := reader_mem_lt_length c hzMem
  have hnz : F.n < z := gate_reader_gt c hcan.1.1 hzMem
  have hzData :
      z < c.length ∧ refsWireB (c.getD z GATE_DEFAULT) (Wire.gate F.n) = true := by
    simpa [readersOfWire] using hzMem
  have hreadNByZ : gateReads c z (Wire.gate F.n) := by
    simpa [gateReads, refsWireB] using hzData.2
  have hMshape1 :
      ((c.getD F.m GATE_DEFAULT).lhs = Wire.inp F.i ∧
        (c.getD F.m GATE_DEFAULT).rhs = Wire.gate 1) ∨
      ((c.getD F.m GATE_DEFAULT).rhs = Wire.inp F.i ∧
        (c.getD F.m GATE_DEFAULT).lhs = Wire.gate 1) := by
    simpa [hu1] using F.hmShape
  have hmNoN : ¬ gateReads c F.m (Wire.gate F.n) :=
    no_gate_read_of_input_gate_shape c (by omega) hMshape1
  have hzNeM : z ≠ F.m := by
    intro h
    apply hmNoN
    simpa [h] using hreadNByZ
  have hz5 : z = 5 := by
    rw [hcan.1.2.2] at hzLt
    omega
  have hreadOutN : gateReads c 5 (Wire.gate F.n) := by
    simpa [hz5] using hreadNByZ

  have hOutPair :=
    two_gate_reads_exact c F.hmn hreadOutM hreadOutN
  obtain ⟨swOut, hOutOrient⟩ :=
    orientedOperands_of_natural_pair (c.getD 5 GATE_DEFAULT)
      (Wire.gate F.m) (Wire.gate F.n) hOutPair

  -- Preserve the actual operand orders of q and n.
  obtain ⟨swQ, hQOrient⟩ :=
    orientedOperands_of_pair (c.getD F.q GATE_DEFAULT)
      (Wire.inp F.r) (Wire.gate 1) hQshape1
  obtain ⟨swN, hNOrient⟩ :=
    orientedOperands_of_pair (c.getD F.n GATE_DEFAULT)
      (Wire.inp F.k) (Wire.gate F.q) hNshapeQ

  rcases F.hQdirect with ⟨hqLt, aq, bq, cq, hQfn, _hQread⟩
  rcases F.hNdirect with ⟨hnLt, an, bn, cn, hNfn, _hNread⟩
  rcases F.hblock with ⟨hmLt, am, bm, cm, hMfn, hMside⟩

  let P : Bool → Bool → Bool :=
    fun rv uv => orientedEval (.andLike aq bq cq) swQ rv uv
  let N : Bool → Bool → Bool :=
    fun kv pv => orientedEval (.andLike an bn cn) swN kv pv
  let H : Bool → Bool :=
    fun nv => orientedEval (c.getD 5 GATE_DEFAULT).fn swOut cm nv
  let sbias : Bool := xor F.s F.b

  have hP : ∃ a b cc : Bool,
      ∀ rv uv : Bool,
        P rv uv = evalGate (.andLike a b cc) rv uv := by
    dsimp [P]
    exact oriented_andLike_is_andLike swQ aq bq cq
  have hN : ∃ a b cc : Bool,
      ∀ kv pv : Bool,
        N kv pv = evalGate (.andLike a b cc) kv pv := by
    dsimp [N]
    exact oriented_andLike_is_andLike swN an bn cn

  have hcomp : ∀ jv kv rv : Bool,
      H (N kv (P rv (xor (xor jv rv) sbias))) =
        L4R4BranchCofactorCore.mod40Reduced jv kv rv := by
    intro jv kv rv
    let x := shapeAInput F.i F.j F.k F.r jv kv rv
    have hxi : x F.i = false := by simp [x, shapeAInput]
    have hxj : x F.j = jv := by
      simp [x, shapeAInput, F.hij.symm]
    have hxk : x F.k = kv := by
      simp [x, shapeAInput, F.hik.symm, F.hjk.symm]
    have hxr : x F.r = rv := by
      simp [x, shapeAInput, F.hri, F.hrj, F.hrk]

    have hUval :
        (runCircuitAux x [] c).getD 1 false =
          xor (xor jv rv) sbias := by
      rcases htree with htreeJR | htreeRJ
      · have h := xor_tree_run_value
          c hcan.1.1 h0lt h1lt F.h0fn
          (by simpa [hu1] using F.hUfn)
          htreeJR.1 htreeJR.2 x hxi
        simpa [hxj, hxr, sbias] using h
      · have h := xor_tree_run_value
          c hcan.1.1 h0lt h1lt F.h0fn
          (by simpa [hu1] using F.hUfn)
          htreeRJ.1 htreeRJ.2 x hxi
        have hnorm :
            xor (xor rv jv) sbias = xor (xor jv rv) sbias := by
          rw [Bool.xor_comm rv jv]
        simpa [hxj, hxr, sbias, hnorm] using h

    have hQval0 := runCircuitAux_getD_oriented
      x c hcan.1.1 hqLt (.andLike aq bq cq) swQ
      (Wire.inp F.r) (Wire.gate 1) hQfn hQOrient
    have hQval :
      (runCircuitAux x [] c).getD F.q false =
        P rv (xor (xor jv rv) sbias) := by
      simpa only [P, computedWireFrom, List.nil_append, getWire,
        hxr, hUval] using hQval0

    have hNval0 := runCircuitAux_getD_oriented
      x c hcan.1.1 hnLt (.andLike an bn cn) swN
      (Wire.inp F.k) (Wire.gate F.q) hNfn hNOrient
    have hNval :
      (runCircuitAux x [] c).getD F.n false =
        N kv (P rv (xor (xor jv rv) sbias)) := by
      simpa only [N, computedWireFrom, List.nil_append, getWire,
        hxk, hQval] using hNval0

    have hMval :
        (runCircuitAux x [] c).getD F.m false = cm :=
      false_blocked_run_value c hcan.1.1 hmLt hMfn hMside x hxi

    have h5lt : 5 < c.length := by
      rw [hcan.1.2.2]
      omega
    have hOutLocal := runCircuitAux_getD_oriented
      x c hcan.1.1 h5lt (c.getD 5 GATE_DEFAULT).fn swOut
      (Wire.gate F.m) (Wire.gate F.n) rfl hOutOrient
    have hOut5 :
        circuitOutput c x = (runCircuitAux x [] c).getD 5 false := by
      have h := output_eq_getD_last c x (by rw [hcan.1.2.2]; omega)
      simpa [hcan.1.2.2] using h
    have hOut :
        circuitOutput c x =
          H (N kv (P rv (xor (xor jv rv) sbias))) := by
      calc
        circuitOutput c x = (runCircuitAux x [] c).getD 5 false := hOut5
        _ = orientedEval (c.getD 5 GATE_DEFAULT).fn swOut
              (computedWireFrom x [] c (Wire.gate F.m))
              (computedWireFrom x [] c (Wire.gate F.n)) := hOutLocal
        _ = H (N kv (P rv (xor (xor jv rv) sbias))) := by
          simp only [H, computedWireFrom, List.nil_append, getWire,
            hMval, hNval]

    have hpop := popcountBelow4_eq_named_shapeA x
      F.hi F.hr F.hj F.hk F.hri.symm F.hij F.hik F.hrj F.hrk F.hjk
    have hpop' :
        popcountBelow 4 x =
          L4R4BranchCofactorCore.bitVal jv +
          L4R4BranchCofactorCore.bitVal kv +
          L4R4BranchCofactorCore.bitVal rv := by
      rw [hpop]
      simp [x, shapeAInput, hxj, hxk, hxr,
        bitCountShapeA, L4R4BranchCofactorCore.bitVal,
        Nat.add_comm, Nat.add_left_comm]

    have hmod :
        MOD 3 0 4 x =
          L4R4BranchCofactorCore.mod40Reduced jv kv rv := by
      unfold MOD L4R4BranchCofactorCore.mod40Reduced
      rw [hpop']

    calc
      H (N kv (P rv (xor (xor jv rv) sbias))) =
          circuitOutput c x := hOut.symm
      _ = MOD 3 0 4 x := hcan.1.2.1 x
      _ = L4R4BranchCofactorCore.mod40Reduced jv kv rv := hmod

  exact L4R4BranchCofactorCore.shapeA_mod40_impossible
    sbias P N H hP hN hcomp

/-- The actual `g=q, v=m` frontier branch realizes Shape B and contradicts MOD. -/
theorem canonical40_shapeB_branch_impossible
    (c : Circuit) (hcan : Canonical40 c) (_hno : NoInputAND c)
    (_hp3 : 3 ≤ p c)
    (F : ShapeAFullFrontierCert c)
    (hgq : F.g = F.q)
    (hvm : F.v = F.m) :
    False := by
  have hu1 : F.u = 1 := F.hgQIndex hgq
  have hNshapeQ :
      ((c.getD F.n GATE_DEFAULT).lhs = Wire.inp F.k ∧
        (c.getD F.n GATE_DEFAULT).rhs = Wire.gate F.q) ∨
      ((c.getD F.n GATE_DEFAULT).rhs = Wire.inp F.k ∧
        (c.getD F.n GATE_DEFAULT).lhs = Wire.gate F.q) := by
    simpa [hgq] using F.hNshape
  have hQshapeM :
      ((c.getD F.q GATE_DEFAULT).lhs = Wire.inp F.r ∧
        (c.getD F.q GATE_DEFAULT).rhs = Wire.gate F.m) ∨
      ((c.getD F.q GATE_DEFAULT).rhs = Wire.inp F.r ∧
        (c.getD F.q GATE_DEFAULT).lhs = Wire.gate F.m) := by
    simpa [hvm] using F.hQshape
  have hqReadM : ReadsGateAt c F.q F.m := by
    rcases hQshapeM with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  have htq : F.t = F.q :=
    (F.huniqM F.q F.hQdirect.1 hqReadM).symm
  have hmq : F.m < F.q := by
    have hmt := F.hmt
    omega
  have hqn : F.q < F.n := by
    have hgn := F.hgn
    omega
  have hnInternal : F.n + 1 < c.length :=
    canonical40_direct_and_not_output c hcan F.hk F.hNdirect
  have hlen : c.length = 6 := hcan.1.2.2
  have hm2 : F.m = 2 := by
    have hum := F.hum
    omega
  have hq3 : F.q = 3 := by omega
  have hn4 : F.n = 4 := by omega
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hqNoU : ¬ gateReads c F.q (Wire.gate F.u) :=
    no_gate_read_of_input_gate_shape c (by omega) hQshapeM
  have hnNoU : ¬ gateReads c F.n (Wire.gate F.u) :=
    no_gate_read_of_input_gate_shape c (by omega) hNshapeQ
  have heNeQ : F.e ≠ F.q := by
    intro heq
    apply hqNoU
    simpa [heq] using F.heReadsU
  have heNeN : F.e ≠ F.n := by
    intro heq
    apply hnNoU
    simpa [heq] using F.heReadsU
  have hue : F.u < F.e :=
    lt_of_gateReads_gate c hwf F.heLt F.heReadsU
  have he5 : F.e = 5 := by
    have heLt := F.heLt
    have heNeM := F.heNeM
    omega
  have hOutReadU : gateReads c 5 (Wire.gate F.u) := by
    simpa [he5] using F.heReadsU
  have hnLive : 0 < gateOutDeg c F.n := by
    have hred : GraphReduced 4 c :=
      graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
    exact hred.gates_live F.n hnInternal
  obtain ⟨z, hzLt, hzRead⟩ :=
    L4SixGateActualSlack.exists_gate_consumer_of_outDeg_pos c hnLive
  have hnz : F.n < z :=
    lt_of_gateReads_gate c hwf hzLt hzRead
  have hz5 : z = 5 := by omega
  have hOutReadN : gateReads c 5 (Wire.gate F.n) := by
    simpa only [hz5, gateReads] using hzRead
  have hOutPair :=
    two_gate_reads_exact c (by omega : F.u ≠ F.n) hOutReadU hOutReadN
  obtain ⟨swOut, hOutOrient⟩ :=
    orientedOperands_of_natural_pair (c.getD 5 GATE_DEFAULT)
      (Wire.gate F.u) (Wire.gate F.n) hOutPair
  obtain ⟨swQ, hQOrient⟩ :=
    orientedOperands_of_pair (c.getD F.q GATE_DEFAULT)
      (Wire.inp F.r) (Wire.gate F.m) hQshapeM
  obtain ⟨swN, hNOrient⟩ :=
    orientedOperands_of_pair (c.getD F.n GATE_DEFAULT)
      (Wire.inp F.k) (Wire.gate F.q) hNshapeQ
  rcases F.hQdirect with ⟨hqLt, aq, bq, cq, hQfn, hQreadR⟩
  rcases F.hNdirect with ⟨hnLt, an, bn, cn, hNfn, hNreadK⟩
  rcases F.hblock with ⟨hmLt, am, bm, cm, hMfn, hMside⟩
  have h1m : 1 < F.m := by omega
  have h1q : 1 < F.q := by omega
  have hMreadI : gateReads c F.m (Wire.inp F.i) := by
    rcases hMside with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hNreadK : gateReads c F.n (Wire.inp F.k) := by
    exact hNreadK
  have hQreadR' : gateReads c F.q (Wire.inp F.r) := by
    exact hQreadR
  have h0read : gateReads c 0 (Wire.inp F.i) := F.h0read
  obtain ⟨sw0, sw1, htree⟩ :=
    shapeA_xor_tree_orientations
      c hcan F.hi F.hj F.hk F.hr
      F.hij F.hik F.hjk F.hri F.hrj F.hrk
      h0read hmLt h1m hMreadI
      hnLt (by omega) hNreadK
      hqLt h1q hQreadR'
      F.hiDeg F.hrDeg F.hdj F.hdk
      (Classical.choice (show Nonempty (PrivateXorInto c F.j 1) by
        simpa [hu1] using F.hprivateJ))
  have h0lt : 0 < c.length := by omega
  have h1lt : 1 < c.length := by omega
  let P : Bool → Bool :=
    fun rv => orientedEval (.andLike aq bq cq) swQ rv cm
  let N : Bool → Bool → Bool :=
    fun kv pv => orientedEval (.andLike an bn cn) swN kv pv
  let Q : Bool → Bool → Bool :=
    fun uv nv => orientedEval (c.getD 5 GATE_DEFAULT).fn swOut uv nv
  let sbias : Bool := xor F.s F.b
  have hcomp : ∀ jv kv rv : Bool,
      Q (xor (xor jv rv) sbias) (N kv (P rv)) =
        L4R4BranchCofactorCore.mod40Reduced jv kv rv := by
    intro jv kv rv
    let x := shapeAInput F.i F.j F.k F.r jv kv rv
    have hxi : x F.i = false := by simp [x, shapeAInput]
    have hxj : x F.j = jv := by simp [x, shapeAInput, F.hij.symm]
    have hxk : x F.k = kv := by
      simp [x, shapeAInput, F.hik.symm, F.hjk.symm]
    have hxr : x F.r = rv := by
      simp [x, shapeAInput, F.hri, F.hrj, F.hrk]
    have hUval :
        (runCircuitAux x [] c).getD F.u false =
          xor (xor jv rv) sbias := by
      rcases htree with htreeJR | htreeRJ
      · have h := xor_tree_run_value
          c hcan.1.1 h0lt h1lt F.h0fn
          (by simpa [hu1] using F.hUfn)
          htreeJR.1 htreeJR.2 x hxi
        simpa [hu1, hxj, hxr, sbias] using h
      · have h := xor_tree_run_value
          c hcan.1.1 h0lt h1lt F.h0fn
          (by simpa [hu1] using F.hUfn)
          htreeRJ.1 htreeRJ.2 x hxi
        simpa [hu1, hxj, hxr, sbias, Bool.xor_comm rv jv] using h
    have hMval :
        (runCircuitAux x [] c).getD F.m false = cm :=
      false_blocked_run_value c hcan.1.1 hmLt hMfn hMside x hxi
    have hQval0 := runCircuitAux_getD_oriented
      x c hcan.1.1 hqLt (.andLike aq bq cq) swQ
      (Wire.inp F.r) (Wire.gate F.m) hQfn hQOrient
    have hQval :
        (runCircuitAux x [] c).getD F.q false = P rv := by
      simpa only [P, computedWireFrom, List.nil_append, getWire,
        hxr, hMval] using hQval0
    have hNval0 := runCircuitAux_getD_oriented
      x c hcan.1.1 hnLt (.andLike an bn cn) swN
      (Wire.inp F.k) (Wire.gate F.q) hNfn hNOrient
    have hNval :
        (runCircuitAux x [] c).getD F.n false = N kv (P rv) := by
      simpa only [N, computedWireFrom, List.nil_append, getWire,
        hxk, hQval] using hNval0
    have h5lt : 5 < c.length := by omega
    have hOutLocal := runCircuitAux_getD_oriented
      x c hcan.1.1 h5lt (c.getD 5 GATE_DEFAULT).fn swOut
      (Wire.gate F.u) (Wire.gate F.n) rfl hOutOrient
    have hOut5 :
        circuitOutput c x = (runCircuitAux x [] c).getD 5 false := by
      have h := output_eq_getD_last c x (by omega)
      simpa [hlen] using h
    have hOut :
        circuitOutput c x = Q (xor (xor jv rv) sbias) (N kv (P rv)) := by
      calc
        circuitOutput c x = (runCircuitAux x [] c).getD 5 false := hOut5
        _ = orientedEval (c.getD 5 GATE_DEFAULT).fn swOut
              (computedWireFrom x [] c (Wire.gate F.u))
              (computedWireFrom x [] c (Wire.gate F.n)) := hOutLocal
        _ = Q (xor (xor jv rv) sbias) (N kv (P rv)) := by
          simp only [Q, computedWireFrom, List.nil_append, getWire,
            hUval, hNval]
    calc
      Q (xor (xor jv rv) sbias) (N kv (P rv)) =
          circuitOutput c x := hOut.symm
      _ = MOD 3 0 4 x := hcan.1.2.1 x
      _ = L4R4BranchCofactorCore.mod40Reduced jv kv rv :=
        shapeAInput_mod40 F.hi F.hj F.hk F.hr
          F.hij F.hik F.hjk F.hri F.hrj F.hrk jv kv rv
  obtain ⟨aN, bN, cN, hN⟩ :=
    oriented_andLike_is_andLike swN an bn cn
  have hblock : ∀ p : Bool,
      p ≠ !bN → N false p = N true p := by
    intro p hp
    simp only [N, hN false p, hN true p]
    cases aN <;> cases bN <;> cases cN <;> cases p <;>
      simp [evalGate] at hp ⊢
  have h00 : Q sbias (N false (P false)) = true := by
    simpa [L4R4BranchCofactorCore.mod40Reduced,
      L4R4BranchCofactorCore.bitVal] using hcomp false false false
  have h00T : Q sbias (N true (P false)) = false := by
    simpa [L4R4BranchCofactorCore.mod40Reduced,
      L4R4BranchCofactorCore.bitVal] using hcomp false true false
  have h11 : Q sbias (N false (P true)) = false := by
    simpa [L4R4BranchCofactorCore.mod40Reduced,
      L4R4BranchCofactorCore.bitVal] using hcomp true false true
  have h11T : Q sbias (N true (P true)) = true := by
    simpa [L4R4BranchCofactorCore.mod40Reduced,
      L4R4BranchCofactorCore.bitVal] using hcomp true true true
  have h00flip : Q sbias (N false (P false)) ≠
      Q sbias (N true (P false)) := by
    intro heq
    have hbad : (true : Bool) = false := by
      calc
        true = Q sbias (N false (P false)) := h00.symm
        _ = Q sbias (N true (P false)) := heq
        _ = false := h00T
    cases hbad
  have h11flip : Q sbias (N false (P true)) ≠
      Q sbias (N true (P true)) := by
    intro heq
    have hbad : (false : Bool) = true := by
      calc
        false = Q sbias (N false (P true)) := h11.symm
        _ = Q sbias (N true (P true)) := heq
        _ = true := h11T
    cases hbad
  exact L4R4BranchCofactorCore.shapeB_cofactor_contradiction
    P N Q sbias (!bN) hblock h00flip h11flip h00 h11

/-- Blocking the direct `r` input excludes the `g=m, v=u` branch. -/
theorem canonical40_gm_vu_branch_impossible
    (c : Circuit) (hcan : Canonical40 c) (_hno : NoInputAND c)
    (_hp3 : 3 ≤ p c)
    (F : ShapeAFullFrontierCert c)
    (hgm : F.g = F.m)
    (hvu : F.v = F.u) :
    False := by
  have hu1 : F.u = 1 := by
    rcases F.hgMIndex hgm with hu | hex
    · exact hu
    · have hvq := F.hvq
      omega
  have hNshapeM :
      ((c.getD F.n GATE_DEFAULT).lhs = Wire.inp F.k ∧
        (c.getD F.n GATE_DEFAULT).rhs = Wire.gate F.m) ∨
      ((c.getD F.n GATE_DEFAULT).rhs = Wire.inp F.k ∧
        (c.getD F.n GATE_DEFAULT).lhs = Wire.gate F.m) := by
    simpa [hgm] using F.hNshape
  have hQshapeU :
      ((c.getD F.q GATE_DEFAULT).lhs = Wire.inp F.r ∧
        (c.getD F.q GATE_DEFAULT).rhs = Wire.gate F.u) ∨
      ((c.getD F.q GATE_DEFAULT).rhs = Wire.inp F.r ∧
        (c.getD F.q GATE_DEFAULT).lhs = Wire.gate F.u) := by
    simpa [hvu] using F.hQshape
  have hlen : c.length = 6 := hcan.1.2.2
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hmInternal : F.m + 1 < c.length := by
    have hgn := F.hgn
    have hnLt := F.hNdirect.1
    omega
  have hnInternal : F.n + 1 < c.length :=
    canonical40_direct_and_not_output c hcan F.hk F.hNdirect
  have h1m : 1 < F.m := by
    have hum := F.hum
    omega
  have h1q : 1 < F.q := by
    have hvq := F.hvq
    omega
  have hqNoM : ¬ gateReads c F.m (Wire.gate F.q) :=
    no_gate_read_of_input_gate_shape c (by omega) F.hmShape
  have hqNoN : ¬ gateReads c F.n (Wire.gate F.q) :=
    no_gate_read_of_input_gate_shape c F.hqm hNshapeM
  have hnNoQ : ¬ gateReads c F.q (Wire.gate F.n) :=
    no_gate_read_of_input_gate_shape c (by
      have hum := F.hum
      have hgn := F.hgn
      omega) hQshapeU
  have hred : GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have hqLive : 0 < gateOutDeg c F.q :=
    hred.gates_live F.q F.hqInternal
  obtain ⟨zq, hzqLt, hzqRead⟩ :=
    L4SixGateActualSlack.exists_gate_consumer_of_outDeg_pos c hqLive
  have hqzq : F.q < zq :=
    lt_of_gateReads_gate c hwf hzqLt hzqRead
  have hzqNeM : zq ≠ F.m := by
    intro heq
    apply hqNoM
    simpa [heq, gateReads] using hzqRead
  have hzqNeN : zq ≠ F.n := by
    intro heq
    apply hqNoN
    simpa [heq, gateReads] using hzqRead
  have hzq5 : zq = 5 := by
    have hmn := F.hmn
    have hqm := F.hqm
    have hqn := F.hqn
    have hum := F.hum
    have hgn := F.hgn
    have hqInt := F.hqInternal
    have hlen := hlen
    omega
  have hOutReadQ : gateReads c 5 (Wire.gate F.q) := by
    simpa only [hzq5, gateReads] using hzqRead
  have hnLive : 0 < gateOutDeg c F.n :=
    hred.gates_live F.n hnInternal
  obtain ⟨zn, hznLt, hznRead⟩ :=
    L4SixGateActualSlack.exists_gate_consumer_of_outDeg_pos c hnLive
  have hnzn : F.n < zn :=
    lt_of_gateReads_gate c hwf hznLt hznRead
  have hznNeQ : zn ≠ F.q := by
    intro heq
    apply hnNoQ
    simpa [heq, gateReads] using hznRead
  have hzn5 : zn = 5 := by
    have hlen := hlen
    have hgmLt := F.hgn
    have hqm := F.hqm
    have hmn := F.hmn
    have hqInt := F.hqInternal
    have hmInt := hmInternal
    have hvq := F.hvq
    have hqn := F.hqn
    omega
  have hOutReadN : gateReads c 5 (Wire.gate F.n) := by
    simpa only [hzn5, gateReads] using hznRead
  have hOutPair :=
    two_gate_reads_exact c F.hqn hOutReadQ hOutReadN
  obtain ⟨swOut, hOutOrient⟩ :=
    orientedOperands_of_natural_pair (c.getD 5 GATE_DEFAULT)
      (Wire.gate F.q) (Wire.gate F.n) hOutPair
  obtain ⟨swQ, hQOrient⟩ :=
    orientedOperands_of_pair (c.getD F.q GATE_DEFAULT)
      (Wire.inp F.r) (Wire.gate F.u) hQshapeU
  obtain ⟨swN, hNOrient⟩ :=
    orientedOperands_of_pair (c.getD F.n GATE_DEFAULT)
      (Wire.inp F.k) (Wire.gate F.m) hNshapeM
  rcases F.hQdirect with ⟨hqLt, aq, bq, cq, hQfn, hQreadR⟩
  rcases F.hNdirect with ⟨hnLt, an, bn, cn, hNfn, hNreadK⟩
  rcases F.hblock with ⟨hmLt, am, bm, cm, hMfn, hMside⟩
  have hMreadI : gateReads c F.m (Wire.inp F.i) := by
    rcases hMside with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hNreadK : gateReads c F.n (Wire.inp F.k) := hNreadK
  have hQreadR' : gateReads c F.q (Wire.inp F.r) := hQreadR
  have h1n : 1 < F.n := by
    have hgn := F.hgn
    omega
  obtain ⟨sw0, sw1, htree⟩ :=
    shapeA_xor_tree_orientations
      c hcan F.hi F.hj F.hk F.hr
      F.hij F.hik F.hjk F.hri F.hrj F.hrk
      F.h0read hmLt h1m hMreadI
      hnLt h1n hNreadK
      hqLt h1q hQreadR'
      F.hiDeg F.hrDeg F.hdj F.hdk
      (Classical.choice (show Nonempty (PrivateXorInto c F.j 1) by
        simpa [hu1] using F.hprivateJ))
  have h0lt : 0 < c.length := by omega
  have h1lt : 1 < c.length := by omega
  let sbias : Bool := xor F.s F.b
  let U : Bool → Bool → Bool :=
    fun jv rv => xor (xor jv rv) sbias
  let P : Bool → Bool → Bool :=
    fun rv uv => orientedEval (.andLike aq bq cq) swQ rv uv
  let N : Bool → Bool :=
    fun kv => orientedEval (.andLike an bn cn) swN kv cm
  let Q : Bool → Bool → Bool :=
    fun pv nv => orientedEval (c.getD 5 GATE_DEFAULT).fn swOut pv nv
  have hcomp : ∀ jv kv rv : Bool,
      Q (P rv (U jv rv)) (N kv) =
        L4R4BranchCofactorCore.mod40Reduced jv kv rv := by
    intro jv kv rv
    let x := shapeAInput F.i F.j F.k F.r jv kv rv
    have hxi : x F.i = false := by simp [x, shapeAInput]
    have hxj : x F.j = jv := by simp [x, shapeAInput, F.hij.symm]
    have hxk : x F.k = kv := by
      simp [x, shapeAInput, F.hik.symm, F.hjk.symm]
    have hxr : x F.r = rv := by
      simp [x, shapeAInput, F.hri, F.hrj, F.hrk]
    have hUval :
        (runCircuitAux x [] c).getD F.u false = U jv rv := by
      rcases htree with htreeJR | htreeRJ
      · have h := xor_tree_run_value
          c hcan.1.1 h0lt h1lt F.h0fn
          (by simpa [hu1] using F.hUfn)
          htreeJR.1 htreeJR.2 x hxi
        simpa [hu1, hxj, hxr, U, sbias] using h
      · have h := xor_tree_run_value
          c hcan.1.1 h0lt h1lt F.h0fn
          (by simpa [hu1] using F.hUfn)
          htreeRJ.1 htreeRJ.2 x hxi
        simpa [hu1, hxj, hxr, U, sbias, Bool.xor_comm rv jv] using h
    have hMval :
        (runCircuitAux x [] c).getD F.m false = cm :=
      false_blocked_run_value c hcan.1.1 hmLt hMfn hMside x hxi
    have hPval0 := runCircuitAux_getD_oriented
      x c hcan.1.1 hqLt (.andLike aq bq cq) swQ
      (Wire.inp F.r) (Wire.gate F.u) hQfn hQOrient
    have hPval :
        (runCircuitAux x [] c).getD F.q false = P rv (U jv rv) := by
      simpa only [P, computedWireFrom, List.nil_append, getWire,
        hxr, hUval] using hPval0
    have hNval0 := runCircuitAux_getD_oriented
      x c hcan.1.1 hnLt (.andLike an bn cn) swN
      (Wire.inp F.k) (Wire.gate F.m) hNfn hNOrient
    have hNval :
        (runCircuitAux x [] c).getD F.n false = N kv := by
      simpa only [N, computedWireFrom, List.nil_append, getWire,
        hxk, hMval] using hNval0
    have h5lt : 5 < c.length := by omega
    have hOutLocal := runCircuitAux_getD_oriented
      x c hcan.1.1 h5lt (c.getD 5 GATE_DEFAULT).fn swOut
      (Wire.gate F.q) (Wire.gate F.n) rfl hOutOrient
    have hOut5 :
        circuitOutput c x = (runCircuitAux x [] c).getD 5 false := by
      have h := output_eq_getD_last c x (by omega)
      simpa [hlen] using h
    have hOut :
        circuitOutput c x = Q (P rv (U jv rv)) (N kv) := by
      calc
        circuitOutput c x = (runCircuitAux x [] c).getD 5 false := hOut5
        _ = orientedEval (c.getD 5 GATE_DEFAULT).fn swOut
              (computedWireFrom x [] c (Wire.gate F.q))
              (computedWireFrom x [] c (Wire.gate F.n)) := hOutLocal
        _ = Q (P rv (U jv rv)) (N kv) := by
          simp only [Q, computedWireFrom, List.nil_append, getWire,
            hPval, hNval]
    calc
      Q (P rv (U jv rv)) (N kv) = circuitOutput c x := hOut.symm
      _ = MOD 3 0 4 x := hcan.1.2.1 x
      _ = L4R4BranchCofactorCore.mod40Reduced jv kv rv :=
        shapeAInput_mod40 F.hi F.hj F.hk F.hr
          F.hij F.hik F.hjk F.hri F.hrj F.hrk jv kv rv
  obtain ⟨aP, bP, cP, hP⟩ :=
    oriented_andLike_is_andLike swQ aq bq cq
  have hblock : ∀ z : Bool, P aP z = P aP false := by
    intro z
    rw [show P aP z = evalGate (.andLike aP bP cP) aP z from hP aP z,
        show P aP false = evalGate (.andLike aP bP cP) aP false from hP aP false]
    cases aP <;> simp [evalGate]
  have hEvenTarget :
      L4R4BranchCofactorCore.mod40Reduced aP false aP ≠
      L4R4BranchCofactorCore.mod40Reduced aP true aP := by
    cases aP <;> simp [L4R4BranchCofactorCore.mod40Reduced,
      L4R4BranchCofactorCore.bitVal]
  have hOddTarget :
      L4R4BranchCofactorCore.mod40Reduced (!aP) false aP =
      L4R4BranchCofactorCore.mod40Reduced (!aP) true aP := by
    cases aP <;> simp [L4R4BranchCofactorCore.mod40Reduced,
      L4R4BranchCofactorCore.bitVal]
  have hEven :
      Q (P aP (U aP aP)) (N false) ≠
      Q (P aP (U aP aP)) (N true) := by
    rw [hcomp aP false aP, hcomp aP true aP]
    exact hEvenTarget
  have hOdd :
      Q (P aP (U (!aP) aP)) (N false) =
      Q (P aP (U (!aP) aP)) (N true) := by
    rw [hcomp (!aP) false aP, hcomp (!aP) true aP]
    exact hOddTarget
  exact L4R4ResidualCofactorObstructions.blocked_r_before_output_impossible
    P U N Q aP hblock hEven hOdd

/-- When `q` reads `n`, blocking the direct `r` input removes the required
    output dependence on `k`. -/
theorem canonical40_gm_vn_branch_impossible
    (c : Circuit) (hcan : Canonical40 c) (_hno : NoInputAND c)
    (_hp3 : 3 ≤ p c)
    (F : ShapeAFullFrontierCert c)
    (hgm : F.g = F.m)
    (hvn : F.v = F.n) :
    False := by
  have hu1 : F.u = 1 := by
    rcases F.hgMIndex hgm with hu | hex
    · exact hu
    · have hvq := F.hvq
      omega
  have hNshapeM :
      ((c.getD F.n GATE_DEFAULT).lhs = Wire.inp F.k ∧
        (c.getD F.n GATE_DEFAULT).rhs = Wire.gate F.m) ∨
      ((c.getD F.n GATE_DEFAULT).rhs = Wire.inp F.k ∧
        (c.getD F.n GATE_DEFAULT).lhs = Wire.gate F.m) := by
    simpa [hgm] using F.hNshape
  have hQshapeN :
      ((c.getD F.q GATE_DEFAULT).lhs = Wire.inp F.r ∧
        (c.getD F.q GATE_DEFAULT).rhs = Wire.gate F.n) ∨
      ((c.getD F.q GATE_DEFAULT).rhs = Wire.inp F.r ∧
        (c.getD F.q GATE_DEFAULT).lhs = Wire.gate F.n) := by
    simpa [hvn] using F.hQshape
  have hlen : c.length = 6 := hcan.1.2.2
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have h1m : 1 < F.m := by
    have hum := F.hum
    omega
  have h1n : 1 < F.n := by
    have hgn := F.hgn
    omega
  have h1q : 1 < F.q := by
    have hvq := F.hvq
    omega
  have hq4 : F.q = 4 := by
    have hgn := F.hgn
    have hum := F.hum
    have hvq := F.hvq
    have hqInt := F.hqInternal
    omega
  have heGtU : F.u < F.e :=
    lt_of_gateReads_gate c hwf F.heLt F.heReadsU
  have heNeN : F.e ≠ F.n := by
    intro heq
    have hnot : ¬ gateReads c F.n (Wire.gate F.u) :=
      no_gate_read_of_input_gate_shape c (by
        have hum := F.hum
        omega) hNshapeM
    apply hnot
    simpa [heq] using F.heReadsU
  have heNeQ : F.e ≠ F.q := by
    intro heq
    have hnot : ¬ gateReads c F.q (Wire.gate F.u) :=
      no_gate_read_of_input_gate_shape c (by
        have hgn := F.hgn
        have hum := F.hum
        omega) hQshapeN
    apply hnot
    simpa [heq] using F.heReadsU
  have he5 : F.e = 5 := by
    have heLt := F.heLt
    have hgn := F.hgn
    have hum := F.hum
    have hvq := F.hvq
    have heNeM := F.heNeM
    omega
  have hOutReadU : gateReads c 5 (Wire.gate F.u) := by
    simpa [he5] using F.heReadsU
  have hred : GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have hqLive : 0 < gateOutDeg c F.q :=
    hred.gates_live F.q F.hqInternal
  obtain ⟨zq, hzqLt, hzqRead⟩ :=
    L4SixGateActualSlack.exists_gate_consumer_of_outDeg_pos c hqLive
  have hqzq : F.q < zq :=
    lt_of_gateReads_gate c hwf hzqLt hzqRead
  have hzq5 : zq = 5 := by omega
  have hOutReadQ : gateReads c 5 (Wire.gate F.q) := by
    simpa only [hzq5, gateReads] using hzqRead
  have hOutPair :=
    two_gate_reads_exact c (by
      have hvq := F.hvq
      omega : F.u ≠ F.q) hOutReadU hOutReadQ
  obtain ⟨swOut, hOutOrient⟩ :=
    orientedOperands_of_natural_pair (c.getD 5 GATE_DEFAULT)
      (Wire.gate F.u) (Wire.gate F.q) hOutPair
  obtain ⟨swQ, hQOrient⟩ :=
    orientedOperands_of_pair (c.getD F.q GATE_DEFAULT)
      (Wire.inp F.r) (Wire.gate F.n) hQshapeN
  obtain ⟨swN, hNOrient⟩ :=
    orientedOperands_of_pair (c.getD F.n GATE_DEFAULT)
      (Wire.inp F.k) (Wire.gate F.m) hNshapeM
  rcases F.hQdirect with ⟨hqLt, aq, bq, cq, hQfn, hQreadR⟩
  rcases F.hNdirect with ⟨hnLt, an, bn, cn, hNfn, hNreadK⟩
  rcases F.hblock with ⟨hmLt, am, bm, cm, hMfn, hMside⟩
  have hMreadI : gateReads c F.m (Wire.inp F.i) := by
    rcases hMside with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  obtain ⟨sw0, sw1, htree⟩ :=
    shapeA_xor_tree_orientations
      c hcan F.hi F.hj F.hk F.hr
      F.hij F.hik F.hjk F.hri F.hrj F.hrk
      F.h0read hmLt h1m hMreadI
      hnLt h1n hNreadK
      hqLt h1q hQreadR
      F.hiDeg F.hrDeg F.hdj F.hdk
      (Classical.choice (show Nonempty (PrivateXorInto c F.j 1) by
        simpa [hu1] using F.hprivateJ))
  have h0lt : 0 < c.length := by omega
  have h1lt : 1 < c.length := by omega
  let sbias : Bool := xor F.s F.b
  let U : Bool → Bool → Bool :=
    fun jv rv => xor (xor jv rv) sbias
  let P : Bool → Bool → Bool :=
    fun rv nv => orientedEval (.andLike aq bq cq) swQ rv nv
  let N : Bool → Bool :=
    fun kv => orientedEval (.andLike an bn cn) swN kv cm
  let Q : Bool → Bool → Bool :=
    fun uv pv => orientedEval (c.getD 5 GATE_DEFAULT).fn swOut uv pv
  have hcomp : ∀ jv kv rv : Bool,
      Q (U jv rv) (P rv (N kv)) =
        L4R4BranchCofactorCore.mod40Reduced jv kv rv := by
    intro jv kv rv
    let x := shapeAInput F.i F.j F.k F.r jv kv rv
    have hxi : x F.i = false := by simp [x, shapeAInput]
    have hxj : x F.j = jv := by simp [x, shapeAInput, F.hij.symm]
    have hxk : x F.k = kv := by
      simp [x, shapeAInput, F.hik.symm, F.hjk.symm]
    have hxr : x F.r = rv := by
      simp [x, shapeAInput, F.hri, F.hrj, F.hrk]
    have hUval :
        (runCircuitAux x [] c).getD F.u false = U jv rv := by
      rcases htree with htreeJR | htreeRJ
      · have h := xor_tree_run_value
          c hcan.1.1 h0lt h1lt F.h0fn
          (by simpa [hu1] using F.hUfn)
          htreeJR.1 htreeJR.2 x hxi
        simpa [hu1, hxj, hxr, U, sbias] using h
      · have h := xor_tree_run_value
          c hcan.1.1 h0lt h1lt F.h0fn
          (by simpa [hu1] using F.hUfn)
          htreeRJ.1 htreeRJ.2 x hxi
        simpa [hu1, hxj, hxr, U, sbias, Bool.xor_comm rv jv] using h
    have hMval :
        (runCircuitAux x [] c).getD F.m false = cm :=
      false_blocked_run_value c hcan.1.1 hmLt hMfn hMside x hxi
    have hNval0 := runCircuitAux_getD_oriented
      x c hcan.1.1 hnLt (.andLike an bn cn) swN
      (Wire.inp F.k) (Wire.gate F.m) hNfn hNOrient
    have hNval :
        (runCircuitAux x [] c).getD F.n false = N kv := by
      simpa only [N, computedWireFrom, List.nil_append, getWire,
        hxk, hMval] using hNval0
    have hPval0 := runCircuitAux_getD_oriented
      x c hcan.1.1 hqLt (.andLike aq bq cq) swQ
      (Wire.inp F.r) (Wire.gate F.n) hQfn hQOrient
    have hPval :
        (runCircuitAux x [] c).getD F.q false = P rv (N kv) := by
      simpa only [P, computedWireFrom, List.nil_append, getWire,
        hxr, hNval] using hPval0
    have h5lt : 5 < c.length := by omega
    have hOutLocal := runCircuitAux_getD_oriented
      x c hcan.1.1 h5lt (c.getD 5 GATE_DEFAULT).fn swOut
      (Wire.gate F.u) (Wire.gate F.q) rfl hOutOrient
    have hOut5 :
        circuitOutput c x = (runCircuitAux x [] c).getD 5 false := by
      have h := output_eq_getD_last c x (by omega)
      simpa [hlen] using h
    have hOut :
        circuitOutput c x = Q (U jv rv) (P rv (N kv)) := by
      calc
        circuitOutput c x = (runCircuitAux x [] c).getD 5 false := hOut5
        _ = orientedEval (c.getD 5 GATE_DEFAULT).fn swOut
              (computedWireFrom x [] c (Wire.gate F.u))
              (computedWireFrom x [] c (Wire.gate F.q)) := hOutLocal
        _ = Q (U jv rv) (P rv (N kv)) := by
          simp only [Q, computedWireFrom, List.nil_append, getWire,
            hUval, hPval]
    calc
      Q (U jv rv) (P rv (N kv)) = circuitOutput c x := hOut.symm
      _ = MOD 3 0 4 x := hcan.1.2.1 x
      _ = L4R4BranchCofactorCore.mod40Reduced jv kv rv :=
        shapeAInput_mod40 F.hi F.hj F.hk F.hr
          F.hij F.hik F.hjk F.hri F.hrj F.hrk jv kv rv
  obtain ⟨aP, bP, cP, hP⟩ :=
    oriented_andLike_is_andLike swQ aq bq cq
  have hblock : ∀ z : Bool, P aP z = P aP false := by
    intro z
    rw [show P aP z = evalGate (.andLike aP bP cP) aP z from hP aP z,
        show P aP false = evalGate (.andLike aP bP cP) aP false from hP aP false]
    cases aP <;> simp [evalGate]
  have hEvenTarget :
      L4R4BranchCofactorCore.mod40Reduced aP false aP ≠
      L4R4BranchCofactorCore.mod40Reduced aP true aP := by
    cases aP <;> simp [L4R4BranchCofactorCore.mod40Reduced,
      L4R4BranchCofactorCore.bitVal]
  have hEven :
      Q (U aP aP) (P aP (N false)) ≠
      Q (U aP aP) (P aP (N true)) := by
    rw [hcomp aP false aP, hcomp aP true aP]
    exact hEvenTarget
  exact L4R4ResidualCofactorObstructions.blocked_r_after_N_impossible
    P U N Q aP hblock hEven

/-- In the `g=q, v=0` slot profile, the output would need three live inputs. -/
theorem canonical40_gq_v0_branch_impossible
    (c : Circuit) (hcan : Canonical40 c)
    (F : ShapeAFullFrontierCert c)
    (hgq : F.g = F.q) (hv0 : F.v = 0) :
    False := by
  have hu1 : F.u = 1 := F.hgQIndex hgq
  have hlen : c.length = 6 := hcan.1.2.2
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hNshapeQ :
      ((c.getD F.n GATE_DEFAULT).lhs = Wire.inp F.k ∧
        (c.getD F.n GATE_DEFAULT).rhs = Wire.gate F.q) ∨
      ((c.getD F.n GATE_DEFAULT).rhs = Wire.inp F.k ∧
        (c.getD F.n GATE_DEFAULT).lhs = Wire.gate F.q) := by
    simpa [hgq] using F.hNshape
  have hQshape0 :
      ((c.getD F.q GATE_DEFAULT).lhs = Wire.inp F.r ∧
        (c.getD F.q GATE_DEFAULT).rhs = Wire.gate 0) ∨
      ((c.getD F.q GATE_DEFAULT).rhs = Wire.inp F.r ∧
        (c.getD F.q GATE_DEFAULT).lhs = Wire.gate 0) := by
    simpa [hv0] using F.hQshape
  have h1m : 1 < F.m := by
    have hum := F.hum
    omega
  have h1q : 1 < F.q := by
    have hug := F.hug
    omega
  have h1n : 1 < F.n := by
    have hgn := F.hgn
    omega
  have hqNoM : ¬ gateReads c F.q (Wire.gate F.m) :=
    no_gate_read_of_input_gate_shape c (by omega) hQshape0
  have hnNoM : ¬ gateReads c F.n (Wire.gate F.m) :=
    no_gate_read_of_input_gate_shape c F.hqm.symm hNshapeQ
  have htNeQ : F.t ≠ F.q := by
    intro heq
    apply hqNoM
    simpa only [heq, ReadsGateAt, gateReads] using F.hreadM
  have htNeN : F.t ≠ F.n := by
    intro heq
    apply hnNoM
    simpa only [heq, ReadsGateAt, gateReads] using F.hreadM
  have hnInternal : F.n + 1 < c.length :=
    canonical40_direct_and_not_output c hcan F.hk F.hNdirect
  have hmInternal : F.m + 1 < c.length :=
    canonical40_direct_and_not_output c hcan F.hi F.hblock.isDirect
  have ht5 : F.t = 5 := by
    have hmt := F.hmt
    have ht := F.ht
    have hmn := F.hmn
    have hqm := F.hqm
    have hqn := F.hqn
    have hug := F.hug
    have hgn := F.hgn
    have hqInt := F.hqInternal
    have hnInt := hnInternal
    have hmInt := hmInternal
    omega
  have hOutM : gateReads c 5 (Wire.gate F.m) := by
    simpa only [ht5, ReadsGateAt, gateReads] using F.hreadM
  have heNeQ : F.e ≠ F.q := by
    intro heq
    have hnot : ¬ gateReads c F.q (Wire.gate F.u) :=
      no_gate_read_of_input_gate_shape c (by omega) hQshape0
    apply hnot
    simpa [heq] using F.heReadsU
  have heNeN : F.e ≠ F.n := by
    intro heq
    have hnot : ¬ gateReads c F.n (Wire.gate F.u) :=
      no_gate_read_of_input_gate_shape c (by
        have hug := F.hug
        omega) hNshapeQ
    apply hnot
    simpa [heq] using F.heReadsU
  have heGtU : F.u < F.e :=
    lt_of_gateReads_gate c hwf F.heLt F.heReadsU
  have he5 : F.e = 5 := by
    have heLt := F.heLt
    have heNeM := F.heNeM
    have hmn := F.hmn
    have hqm := F.hqm
    have hqn := F.hqn
    have hug := F.hug
    have hgn := F.hgn
    have hqInt := F.hqInternal
    have hnInt := hnInternal
    have hmInt := hmInternal
    omega
  have hOutU : gateReads c 5 (Wire.gate F.u) := by
    simpa [he5] using F.heReadsU
  have hred : GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have hnLive : 0 < gateOutDeg c F.n :=
    hred.gates_live F.n hnInternal
  obtain ⟨z, hzLt, hzRead⟩ :=
    L4SixGateActualSlack.exists_gate_consumer_of_outDeg_pos c hnLive
  have hnz : F.n < z :=
    lt_of_gateReads_gate c hwf hzLt hzRead
  have hzNeM : z ≠ F.m := by
    intro heq
    have hnot : ¬ gateReads c F.m (Wire.gate F.n) :=
      no_gate_read_of_input_gate_shape c (by
        have hgn := F.hgn
        have hum := F.hum
        omega) F.hmShape
    apply hnot
    simpa only [heq, gateReads] using hzRead
  have hz5 : z = 5 := by
    have hug := F.hug
    have hgn := F.hgn
    have hmn := F.hmn
    have hqm := F.hqm
    have hqn := F.hqn
    have hqInt := F.hqInternal
    have hmInt := hmInternal
    omega
  have hOutN : gateReads c 5 (Wire.gate F.n) := by
    simpa only [hz5, gateReads] using hzRead
  exact three_distinct_gate_reads_impossible c
    (by have hum := F.hum; omega : F.u ≠ F.m)
    (by have hgn := F.hgn; omega : F.n ≠ F.u)
    F.hmn.symm hOutU hOutM hOutN

/-- In the `g=m, u=1, v=0` profile, the output has three distinct sources. -/
theorem canonical40_gm_u1_v0_branch_impossible
    (c : Circuit) (hcan : Canonical40 c)
    (F : ShapeAFullFrontierCert c)
    (hgm : F.g = F.m) (hu1 : F.u = 1) (hv0 : F.v = 0) :
    False := by
  have hlen : c.length = 6 := hcan.1.2.2
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hNshapeM :
      ((c.getD F.n GATE_DEFAULT).lhs = Wire.inp F.k ∧
        (c.getD F.n GATE_DEFAULT).rhs = Wire.gate F.m) ∨
      ((c.getD F.n GATE_DEFAULT).rhs = Wire.inp F.k ∧
        (c.getD F.n GATE_DEFAULT).lhs = Wire.gate F.m) := by
    simpa [hgm] using F.hNshape
  have hQshape0 :
      ((c.getD F.q GATE_DEFAULT).lhs = Wire.inp F.r ∧
        (c.getD F.q GATE_DEFAULT).rhs = Wire.gate 0) ∨
      ((c.getD F.q GATE_DEFAULT).rhs = Wire.inp F.r ∧
        (c.getD F.q GATE_DEFAULT).lhs = Wire.gate 0) := by
    simpa [hv0] using F.hQshape
  have hmInternal : F.m + 1 < c.length := by
    have hgn := F.hgn
    have hnLt := F.hNdirect.1
    omega
  have hnInternal : F.n + 1 < c.length :=
    canonical40_direct_and_not_output c hcan F.hk F.hNdirect
  have hqInternal := F.hqInternal
  have hqNeU : F.q ≠ F.u := by
    intro heq
    rcases F.hQdirect with ⟨_, aq, bq, cq, hQfn, _⟩
    rw [heq, F.hUfn] at hQfn
    cases hQfn
  have h1m : 1 < F.m := by
    have hum := F.hum
    omega
  have h1n : 1 < F.n := by
    have hgn := F.hgn
    omega
  have h1q : 1 < F.q := by
    have hvq := F.hvq
    omega
  have heGtU : F.u < F.e :=
    lt_of_gateReads_gate c hwf F.heLt F.heReadsU
  have heNeN : F.e ≠ F.n := by
    intro heq
    have hnot : ¬ gateReads c F.n (Wire.gate F.u) :=
      no_gate_read_of_input_gate_shape c (by
        have hum := F.hum
        omega) hNshapeM
    apply hnot
    simpa [heq] using F.heReadsU
  have heNeQ : F.e ≠ F.q := by
    intro heq
    have hnot : ¬ gateReads c F.q (Wire.gate F.u) :=
      no_gate_read_of_input_gate_shape c (by omega) hQshape0
    apply hnot
    simpa [heq] using F.heReadsU
  have he5 : F.e = 5 := by
    have heLt := F.heLt
    have heNeM := F.heNeM
    have hmn := F.hmn
    have hqm := F.hqm
    have hqn := F.hqn
    have hgn := F.hgn
    have hum := F.hum
    omega
  have hOutU : gateReads c 5 (Wire.gate F.u) := by
    simpa [he5] using F.heReadsU
  have hred : GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have hnLive : 0 < gateOutDeg c F.n :=
    hred.gates_live F.n hnInternal
  obtain ⟨zn, hznLt, hznRead⟩ :=
    L4SixGateActualSlack.exists_gate_consumer_of_outDeg_pos c hnLive
  have hnzn : F.n < zn :=
    lt_of_gateReads_gate c hwf hznLt hznRead
  have hznNeQ : zn ≠ F.q := by
    intro heq
    have hnot : ¬ gateReads c F.q (Wire.gate F.n) :=
      no_gate_read_of_input_gate_shape c (by omega) hQshape0
    apply hnot
    simpa only [heq, gateReads] using hznRead
  have hzn5 : zn = 5 := by
    have hmn := F.hmn
    have hqm := F.hqm
    have hqn := F.hqn
    have hgn := F.hgn
    have hum := F.hum
    omega
  have hOutN : gateReads c 5 (Wire.gate F.n) := by
    simpa only [hzn5, gateReads] using hznRead
  have hqLive : 0 < gateOutDeg c F.q :=
    hred.gates_live F.q hqInternal
  obtain ⟨zq, hzqLt, hzqRead⟩ :=
    L4SixGateActualSlack.exists_gate_consumer_of_outDeg_pos c hqLive
  have hqzq : F.q < zq :=
    lt_of_gateReads_gate c hwf hzqLt hzqRead
  have hzqNeM : zq ≠ F.m := by
    intro heq
    have hnot : ¬ gateReads c F.m (Wire.gate F.q) :=
      no_gate_read_of_input_gate_shape c (by omega) F.hmShape
    apply hnot
    simpa only [heq, gateReads] using hzqRead
  have hzqNeN : zq ≠ F.n := by
    intro heq
    have hnot : ¬ gateReads c F.n (Wire.gate F.q) :=
      no_gate_read_of_input_gate_shape c F.hqm hNshapeM
    apply hnot
    simpa only [heq, gateReads] using hzqRead
  have hzq5 : zq = 5 := by
    have hmn := F.hmn
    have hqm := F.hqm
    have hqn := F.hqn
    have hgn := F.hgn
    have hum := F.hum
    omega
  have hOutQ : gateReads c 5 (Wire.gate F.q) := by
    simpa only [hzq5, gateReads] using hzqRead
  exact three_distinct_gate_reads_impossible c
    (by have hgn := F.hgn; omega : F.u ≠ F.n)
    (by have hvq := F.hvq; omega : F.q ≠ F.u)
    F.hqn hOutU hOutN hOutQ

/-- The unique consumer of `m` cannot be both `n` and `q`. -/
theorem canonical40_gm_vm_branch_impossible
    (c : Circuit) (F : ShapeAFullFrontierCert c)
    (hgm : F.g = F.m) (hvm : F.v = F.m) :
    False := by
  have hNshapeM :
      ((c.getD F.n GATE_DEFAULT).lhs = Wire.inp F.k ∧
        (c.getD F.n GATE_DEFAULT).rhs = Wire.gate F.m) ∨
      ((c.getD F.n GATE_DEFAULT).rhs = Wire.inp F.k ∧
        (c.getD F.n GATE_DEFAULT).lhs = Wire.gate F.m) := by
    simpa [hgm] using F.hNshape
  have hQshapeM :
      ((c.getD F.q GATE_DEFAULT).lhs = Wire.inp F.r ∧
        (c.getD F.q GATE_DEFAULT).rhs = Wire.gate F.m) ∨
      ((c.getD F.q GATE_DEFAULT).rhs = Wire.inp F.r ∧
        (c.getD F.q GATE_DEFAULT).lhs = Wire.gate F.m) := by
    simpa [hvm] using F.hQshape
  have hreadN : ReadsGateAt c F.n F.m := by
    rcases hNshapeM with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  have hreadQ : ReadsGateAt c F.q F.m := by
    rcases hQshapeM with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  have htN : F.n = F.t := F.huniqM F.n F.hnLt hreadN
  have htQ : F.q = F.t := F.huniqM F.q F.hQdirect.1 hreadQ
  exact F.hqn (htQ.trans htN.symm)

theorem canonical40_gm_exceptional_v0_branch_impossible
    (c : Circuit) (hcan : Canonical40 c)
    (F : ShapeAFullFrontierCert c)
    (hgm : F.g = F.m)
    (hu2 : F.u = 2)
    (hq1 : F.q = 1)
    (hm3 : F.m = 3)
    (hn4 : F.n = 4)
    (hv0 : F.v = 0) :
    False := by
  have hlen6 : c.length = 6 := hcan.1.2.2
  have h0lt : 0 < c.length := by rw [hlen6]; omega
  have h1lt : 1 < c.length := by rw [hlen6]; omega
  have h2lt : 2 < c.length := by rw [hlen6]; omega
  have h3lt : 3 < c.length := by rw [hlen6]; omega
  have h4lt : 4 < c.length := by rw [hlen6]; omega
  have h5lt : 5 < c.length := by rw [hlen6]; omega
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hred : GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1

  have hNshape3 :
      ((c.getD 4 GATE_DEFAULT).lhs = Wire.inp F.k ∧
        (c.getD 4 GATE_DEFAULT).rhs = Wire.gate 3) ∨
      ((c.getD 4 GATE_DEFAULT).rhs = Wire.inp F.k ∧
        (c.getD 4 GATE_DEFAULT).lhs = Wire.gate 3) := by
    simpa [hn4, hgm, hm3] using F.hNshape
  have hQshape0 :
      ((c.getD 1 GATE_DEFAULT).lhs = Wire.inp F.r ∧
        (c.getD 1 GATE_DEFAULT).rhs = Wire.gate 0) ∨
      ((c.getD 1 GATE_DEFAULT).rhs = Wire.inp F.r ∧
        (c.getD 1 GATE_DEFAULT).lhs = Wire.gate 0) := by
    simpa [hq1, hv0] using F.hQshape
  have hMshape2 :
      ((c.getD 3 GATE_DEFAULT).lhs = Wire.inp F.i ∧
        (c.getD 3 GATE_DEFAULT).rhs = Wire.gate 2) ∨
      ((c.getD 3 GATE_DEFAULT).rhs = Wire.inp F.i ∧
        (c.getD 3 GATE_DEFAULT).lhs = Wire.gate 2) := by
    simpa [hm3, hu2] using F.hmShape

  have hreadR1 : gateReads c 1 (Wire.inp F.r) := by
    rcases hQshape0 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hread01 : gateReads c 1 (Wire.gate 0) := by
    rcases hQshape0 with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  have hreadK4 : gateReads c 4 (Wire.inp F.k) := by
    rcases hNshape3 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1

  obtain ⟨z, hz, hzi, h0shapeZ⟩ :=
    gate0_other_primary c hcan.1.1 hred h0lt F.h0read
  have hreadZ0 : gateReads c 0 (Wire.inp z) := by
    rcases h0shapeZ with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1

  have hzNeK : z ≠ F.k := by
    intro hzk
    subst z
    have heq := inp_reader_unique_of_outDeg_one
      c F.k 0 4 F.hdk h0lt h4lt hreadZ0 hreadK4
    omega

  have Pj : PrivateXorInto c F.j F.u := Classical.choice F.hprivateJ
  have hgate0Deg : gateOutDeg c 0 = 1 :=
    F.hotherGateDeg 0 (by rw [hlen6]; omega) (by omega)

  have hQpartsEarly := F.hQdirect
  rcases hQpartsEarly with
    ⟨_hqLtE, aqE, bqE, cqE, hQfnRawE, _hQreadE⟩
  have hQfn1E :
      (c.getD 1 GATE_DEFAULT).fn = GateFn.andLike aqE bqE cqE := by
    simpa [hq1] using hQfnRawE

  have hcarrierJ : Pj.carrier = Wire.inp F.j := by
    have Ppath := Pj.carrier_path
    have Pread := Pj.carrier_operand
    generalize hcarrier : Pj.carrier = carrier at Ppath Pread
    cases Ppath with
    | input =>
        rfl
    | @gate_l w bit hfn hprivate hsub =>
        have hreadW2 : gateReads c 2 (Wire.gate w) := by
          simpa [gateReads, hu2] using Pread
        have hw2 : w < 2 :=
          lt_of_gateReads_gate c hwf h2lt hreadW2
        have hwCases : w = 0 ∨ w = 1 := by omega
        rcases hwCases with hw0 | hw1
        · subst w
          have heq := gate_reader_unique_of_outDeg_one
            c 0 1 2 hgate0Deg h1lt h2lt hread01 hreadW2
          omega
        · subst w
          rw [hQfn1E] at hfn
          cases hfn
    | @gate_r w bit hfn hprivate hsub =>
        have hreadW2 : gateReads c 2 (Wire.gate w) := by
          simpa [gateReads, hu2] using Pread
        have hw2 : w < 2 :=
          lt_of_gateReads_gate c hwf h2lt hreadW2
        have hwCases : w = 0 ∨ w = 1 := by omega
        rcases hwCases with hw0 | hw1
        · subst w
          have heq := gate_reader_unique_of_outDeg_one
            c 0 1 2 hgate0Deg h1lt h2lt hread01 hreadW2
          omega
        · subst w
          rw [hQfn1E] at hfn
          cases hfn

  have hreadJ2 : gateReads c 2 (Wire.inp F.j) := by
    have h := Pj.carrier_operand
    rw [hcarrierJ] at h
    simpa [gateReads, hu2] using h

  have hzNeJ : z ≠ F.j := by
    intro hzj
    subst z
    have heq := inp_reader_unique_of_outDeg_one
      c F.j 0 2 F.hdj h0lt h2lt hreadZ0 hreadJ2
    omega

  have hzR : z = F.r := by
    have hi := F.hi
    have hj := F.hj
    have hk := F.hk
    have hr := F.hr
    have hij := F.hij
    have hik := F.hik
    have hjk := F.hjk
    have hri := F.hri
    have hrj := F.hrj
    have hrk := F.hrk
    omega
  subst z
  have h0pairIR := h0shapeZ

  obtain ⟨h2Lsrc, h2Rsrc, h2ne⟩ :=
    graphReduced4_sources_valid_distinct c hcan.1.1 hred h2lt
  have h2shapeWExists :
      ∃ w : Wire, Source4Before 2 w ∧
        w ≠ Wire.inp F.j ∧
        (((c.getD 2 GATE_DEFAULT).lhs = Wire.inp F.j ∧
          (c.getD 2 GATE_DEFAULT).rhs = w) ∨
         ((c.getD 2 GATE_DEFAULT).rhs = Wire.inp F.j ∧
          (c.getD 2 GATE_DEFAULT).lhs = w)) := by
    rcases hreadJ2 with hL | hR
    · exact ⟨(c.getD 2 GATE_DEFAULT).rhs, h2Rsrc,
        (by intro h; exact h2ne (hL.trans h.symm)),
        Or.inl ⟨hL, rfl⟩⟩
    · exact ⟨(c.getD 2 GATE_DEFAULT).lhs, h2Lsrc,
        (by intro h; exact h2ne (h.trans hR.symm)),
        Or.inr ⟨hR, rfl⟩⟩
  obtain ⟨w, hwsrc, hwne, h2shapeW⟩ := h2shapeWExists

  have hMpartsR3 := F.hblock.isDirect
  rcases hMpartsR3 with ⟨_hmDLtR3, _amR3, _bmR3, _cmR3, _hMfnR3, hMreadIR3⟩
  have hMreadI3 : gateReads c 3 (Wire.inp F.i) := by
    simpa [hm3, gateReads] using hMreadIR3
  have h0readI : gateReads c 0 (Wire.inp F.i) := by
    simpa only [gateReads] using F.h0read

  have h2otherGate1 : w = Wire.gate 1 := by
    rcases source4Before_input_or_gate_shapeA hwsrc with
      ⟨x, hx, hwx⟩ | ⟨gidx, hgidx, hwg⟩
    · have hxi : x ≠ F.i := by
        intro hxi; subst x
        have hreadI2 : gateReads c 2 (Wire.inp F.i) := by
          rw [hwx] at h2shapeW
          rcases h2shapeW with h | h
          · exact Or.inr h.2
          · exact Or.inl h.2
        exact three_distinct_input_readers_impossible
          c F.hiDeg h0lt h3lt h2lt
          (by omega) (by omega) (by omega)
          h0readI hMreadI3 hreadI2
      have hxj : x ≠ F.j := by
        intro hxj; subst x
        exact hwne hwx
      have hxk : x ≠ F.k := by
        intro hxk; subst x
        have hreadK2 : gateReads c 2 (Wire.inp F.k) := by
          rw [hwx] at h2shapeW
          rcases h2shapeW with h | h
          · exact Or.inr h.2
          · exact Or.inl h.2
        have heq := inp_reader_unique_of_outDeg_one
          c F.k 2 4 F.hdk h2lt h4lt hreadK2 hreadK4
        omega
      have hxr : x ≠ F.r := by
        intro hxr; subst x
        have hreadR2 : gateReads c 2 (Wire.inp F.r) := by
          rw [hwx] at h2shapeW
          rcases h2shapeW with h | h
          · exact Or.inr h.2
          · exact Or.inl h.2
        exact three_distinct_input_readers_impossible
          c F.hrDeg h0lt h1lt h2lt
          (by omega) (by omega) (by omega)
          hreadZ0 hreadR1 hreadR2
      have hi := F.hi
      have hj := F.hj
      have hk := F.hk
      have hr := F.hr
      have hij := F.hij
      have hik := F.hik
      have hjk := F.hjk
      have hri := F.hri
      have hrj := F.hrj
      have hrk := F.hrk
      omega
    · have hgCases : gidx = 0 ∨ gidx = 1 := by omega
      rcases hgCases with hg0 | hg1
      · subst gidx
        have hread02 : gateReads c 2 (Wire.gate 0) := by
          rw [hwg] at h2shapeW
          rcases h2shapeW with h | h
          · exact Or.inr h.2
          · exact Or.inl h.2
        have heq := gate_reader_unique_of_outDeg_one
          c 0 1 2 hgate0Deg h1lt h2lt hread01 hread02
        omega
      · subst gidx
        exact hwg

  rw [h2otherGate1] at h2shapeW
  have h2pairJ1 := h2shapeW

  obtain ⟨sw0, h0Orient⟩ :=
    orientedOperands_of_natural_pair (c.getD 0 GATE_DEFAULT)
      (Wire.inp F.i) (Wire.inp F.r) h0pairIR
  obtain ⟨sw1, h1Orient⟩ :=
    orientedOperands_of_pair (c.getD 1 GATE_DEFAULT)
      (Wire.inp F.r) (Wire.gate 0) hQshape0
  obtain ⟨sw2, h2Orient⟩ :=
    orientedOperands_of_pair (c.getD 2 GATE_DEFAULT)
      (Wire.inp F.j) (Wire.gate 1) h2pairJ1
  obtain ⟨sw4, h4Orient⟩ :=
    orientedOperands_of_pair (c.getD 4 GATE_DEFAULT)
      (Wire.inp F.k) (Wire.gate 3) hNshape3

  have hreadM4 : ReadsGateAt c 4 3 := by
    rcases hNshape3 with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  have ht4 : F.t = 4 := by
    exact (F.huniqM 4 h4lt (by simpa [hm3] using hreadM4)).symm

  have hUdeg2 : gateOutDeg c 2 = 2 := by simpa [hu2] using F.hUdeg
  have hreadU3 : gateReads c 3 (Wire.gate 2) := by
    rcases hMshape2 with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  have heGt2 : 2 < F.e := by
    have := lt_of_gateReads_gate c hwf F.heLt F.heReadsU
    simpa [hu2] using this
  have heNe3 : F.e ≠ 3 := by simpa [hm3] using F.heNeM
  have heNe4 : F.e ≠ 4 := by
    intro h
    have hread := F.heReadsU
    rw [h] at hread
    have hnot : ¬ gateReads c 4 (Wire.gate 2) :=
      no_gate_read_of_input_gate_shape c (p := 4) (a := F.k)
        (g := 3) (z := 2) (by omega) hNshape3
    apply hnot
    simpa only [gateReads, hu2] using hread
  have he5 : F.e = 5 := by
    have heLt := F.heLt
    rw [hlen6] at heLt
    omega
  have hreadOutU : gateReads c 5 (Wire.gate 2) := by
    simpa [he5, hu2] using F.heReadsU

  have hnDeg : gateOutDeg c 4 = 1 := by
    have := F.hotherGateDeg 4 (by rw [hlen6]; omega) (by omega)
    simpa [hn4] using this
  obtain ⟨zn, hznLt, hreadZn, _⟩ :=
    exists_unique_gate_consumer_of_outDeg_one c hnDeg
  have hnz : 4 < zn := lt_of_gateReads_gate c hwf hznLt hreadZn
  have hzn5 : zn = 5 := by rw [hlen6] at hznLt; omega
  have hreadOutN : gateReads c 5 (Wire.gate 4) := by
    simpa only [hzn5, gateReads] using hreadZn

  have hOutPair := two_gate_reads_exact c (by omega) hreadOutU hreadOutN
  obtain ⟨swOut, hOutOrient⟩ :=
    orientedOperands_of_natural_pair (c.getD 5 GATE_DEFAULT)
      (Wire.gate 2) (Wire.gate 4) hOutPair

  rcases F.hQdirect with ⟨_hqLt, aq, bq, cq, hQfnRaw, _⟩
  have hQfn1 : (c.getD 1 GATE_DEFAULT).fn = GateFn.andLike aq bq cq := by
    simpa [hq1] using hQfnRaw
  rcases F.hNdirect with ⟨_hnLt, an, bn, cn, hNfnRaw, _⟩
  have hNfn4 : (c.getD 4 GATE_DEFAULT).fn = GateFn.andLike an bn cn := by
    simpa [hn4] using hNfnRaw
  rcases F.hblock with ⟨_hmLt, am, bm, cm, hMfnRaw, hMsideRaw⟩
  have hMfn3 : (c.getD 3 GATE_DEFAULT).fn = GateFn.andLike am bm cm := by
    simpa [hm3] using hMfnRaw
  have hMside3 :
      (((c.getD 3 GATE_DEFAULT).lhs = Wire.inp F.i ∧ false = am) ∨
       ((c.getD 3 GATE_DEFAULT).rhs = Wire.inp F.i ∧ false = bm)) := by
    simpa [hm3] using hMsideRaw
  have hUfn2 : (c.getD 2 GATE_DEFAULT).fn = GateFn.xorLike F.b := by
    simpa [hu2] using F.hUfn

  let R : Bool → Bool :=
    fun rv => orientedEval (.andLike aq bq cq) sw1 rv
      (evalGate (.xorLike F.s) false rv)
  let N : Bool → Bool :=
    fun kv => orientedEval (.andLike an bn cn) sw4 kv cm
  let Q : Bool → Bool → Bool :=
    fun uv nv => orientedEval (c.getD 5 GATE_DEFAULT).fn swOut uv nv

  have hcomp : ∀ jv kv rv : Bool,
      Q (xor (xor jv (R rv)) F.b) (N kv) =
        L4R4BranchCofactorCore.mod40Reduced jv kv rv := by
    intro jv kv rv
    let x := shapeAInput F.i F.j F.k F.r jv kv rv
    have hxi : x F.i = false := by simp [x, shapeAInput]
    have hxj : x F.j = jv := by simp [x, shapeAInput, F.hij.symm]
    have hxk : x F.k = kv := by simp [x, shapeAInput, F.hik.symm, F.hjk.symm]
    have hxr : x F.r = rv := by simp [x, shapeAInput, F.hri, F.hrj, F.hrk]

    have h0val0 := runCircuitAux_getD_oriented x c hcan.1.1 h0lt
      (.xorLike F.s) sw0 (Wire.inp F.i) (Wire.inp F.r) F.h0fn h0Orient
    rw [orientedEval_xor] at h0val0
    have h0val : (runCircuitAux x [] c).getD 0 false =
        evalGate (.xorLike F.s) false rv := by
      simpa [computedWireFrom, getWire, hxi, hxr] using h0val0

    have h1val0 := runCircuitAux_getD_oriented x c hcan.1.1 h1lt
      (.andLike aq bq cq) sw1 (Wire.inp F.r) (Wire.gate 0)
      hQfn1 h1Orient
    have h1val : (runCircuitAux x [] c).getD 1 false = R rv := by
      simpa only [R, computedWireFrom, List.nil_append, getWire,
        hxr, h0val] using h1val0

    have h2val0 := runCircuitAux_getD_oriented x c hcan.1.1 h2lt
      (.xorLike F.b) sw2 (Wire.inp F.j) (Wire.gate 1)
      hUfn2 h2Orient
    rw [orientedEval_xor] at h2val0
    have h2val : (runCircuitAux x [] c).getD 2 false =
        xor (xor jv (R rv)) F.b := by
      simpa only [computedWireFrom, List.nil_append, getWire,
        hxj, h1val, evalGate] using h2val0

    have h3val : (runCircuitAux x [] c).getD 3 false = cm := by
      exact false_blocked_run_value c hcan.1.1 h3lt hMfn3 hMside3 x hxi

    have h4val0 := runCircuitAux_getD_oriented x c hcan.1.1 h4lt
      (.andLike an bn cn) sw4 (Wire.inp F.k) (Wire.gate 3)
      hNfn4 h4Orient
    have h4val : (runCircuitAux x [] c).getD 4 false = N kv := by
      simpa only [N, computedWireFrom, List.nil_append, getWire,
        hxk, h3val] using h4val0

    have hOutLocal := runCircuitAux_getD_oriented x c hcan.1.1 h5lt
      (c.getD 5 GATE_DEFAULT).fn swOut (Wire.gate 2) (Wire.gate 4)
      rfl hOutOrient
    have hOut5 : circuitOutput c x = (runCircuitAux x [] c).getD 5 false := by
      have h := output_eq_getD_last c x (by rw [hlen6]; omega)
      simpa [hlen6] using h
    have hOut : circuitOutput c x =
        Q (xor (xor jv (R rv)) F.b) (N kv) := by
      calc
        circuitOutput c x = (runCircuitAux x [] c).getD 5 false := hOut5
        _ = orientedEval (c.getD 5 GATE_DEFAULT).fn swOut
              (computedWireFrom x [] c (Wire.gate 2))
              (computedWireFrom x [] c (Wire.gate 4)) := hOutLocal
        _ = Q (xor (xor jv (R rv)) F.b) (N kv) := by
          simp only [Q, computedWireFrom, List.nil_append, getWire,
            h2val, h4val]
    calc
      Q (xor (xor jv (R rv)) F.b) (N kv) = circuitOutput c x := hOut.symm
      _ = L4R4BranchCofactorCore.mod40Reduced jv kv rv := by
        calc
          circuitOutput c x = MOD 3 0 4 x := hcan.1.2.1 x
          _ = L4R4BranchCofactorCore.mod40Reduced jv kv rv :=
            shapeAInput_mod40
              F.hi F.hj F.hk F.hr
              F.hij F.hik F.hjk F.hri F.hrj F.hrk
              jv kv rv

  have h00 : Q (xor (xor false (R false)) F.b) (N false) = true := by
    simpa [L4R4BranchCofactorCore.mod40Reduced,
      L4R4BranchCofactorCore.bitVal] using hcomp false false false
  have h00T : Q (xor (xor false (R false)) F.b) (N true) = false := by
    simpa [L4R4BranchCofactorCore.mod40Reduced,
      L4R4BranchCofactorCore.bitVal] using hcomp false true false
  have h00flip :
      Q (xor (xor false (R false)) F.b) (N false) ≠
        Q (xor (xor false (R false)) F.b) (N true) := by
    intro h
    have : (true : Bool) = false := h00.symm.trans (h.trans h00T)
    cases this

  have h11 : Q (xor (xor true (R true)) F.b) (N false) = false := by
    simpa [L4R4BranchCofactorCore.mod40Reduced,
      L4R4BranchCofactorCore.bitVal] using hcomp true false true
  have h11T : Q (xor (xor true (R true)) F.b) (N true) = true := by
    simpa [L4R4BranchCofactorCore.mod40Reduced,
      L4R4BranchCofactorCore.bitVal] using hcomp true true true
  have h11flip :
      Q (xor (xor true (R true)) F.b) (N false) ≠
        Q (xor (xor true (R true)) F.b) (N true) := by
    intro h
    have : (false : Bool) = true := h11.symm.trans (h.trans h11T)
    cases this

  have h01F : Q (xor (xor false (R true)) F.b) (N false) = false := by
    simpa [L4R4BranchCofactorCore.mod40Reduced,
      L4R4BranchCofactorCore.bitVal] using hcomp false false true
  have h01T : Q (xor (xor false (R true)) F.b) (N true) = false := by
    simpa [L4R4BranchCofactorCore.mod40Reduced,
      L4R4BranchCofactorCore.bitVal] using hcomp false true true
  have h01flat :
      Q (xor (xor false (R true)) F.b) (N false) =
        Q (xor (xor false (R true)) F.b) (N true) :=
    h01F.trans h01T.symm

  let fnOut : GateFn :=
    if swOut then
      swappedGateFn (c.getD 5 GATE_DEFAULT).fn
    else
      (c.getD 5 GATE_DEFAULT).fn
  let u00 : Bool := xor (xor false (R false)) F.b
  let u11 : Bool := xor (xor true (R true)) F.b
  let u01 : Bool := xor (xor false (R true)) F.b
  let n0 : Bool := N false
  let n1 : Bool := N true

  have hQnorm : ∀ uv nv : Bool,
      Q uv nv = evalGate fnOut uv nv := by
    intro uv nv
    dsimp [Q, fnOut]
    exact orientedEval_as_evalGate
      (c.getD 5 GATE_DEFAULT).fn swOut uv nv

  have h00' : evalGate fnOut u00 n0 = true := by
    rw [← hQnorm u00 n0]
    simpa [u00, n0] using h00

  have h00flip' :
      evalGate fnOut u00 n0 ≠
        evalGate fnOut u00 n1 := by
    intro heq
    apply h00flip
    calc
      Q (xor (xor false (R false)) F.b) (N false) =
          evalGate fnOut u00 n0 := by
            exact hQnorm _ _
      _ = evalGate fnOut u00 n1 := heq
      _ = Q (xor (xor false (R false)) F.b) (N true) := by
            exact (hQnorm _ _).symm

  have h11' : evalGate fnOut u11 n0 = false := by
    rw [← hQnorm u11 n0]
    simpa [u11, n0] using h11

  have h11flip' :
      evalGate fnOut u11 n0 ≠
        evalGate fnOut u11 n1 := by
    intro heq
    apply h11flip
    calc
      Q (xor (xor true (R true)) F.b) (N false) =
          evalGate fnOut u11 n0 := by
            exact hQnorm _ _
      _ = evalGate fnOut u11 n1 := heq
      _ = Q (xor (xor true (R true)) F.b) (N true) := by
            exact (hQnorm _ _).symm

  have h01flat' :
      evalGate fnOut u01 n0 =
        evalGate fnOut u01 n1 := by
    calc
      evalGate fnOut u01 n0 =
          Q (xor (xor false (R true)) F.b) (N false) := by
            exact (hQnorm _ _).symm
      _ = Q (xor (xor false (R true)) F.b) (N true) := h01flat
      _ = evalGate fnOut u01 n1 := by
            exact hQnorm _ _

  exact
    L4R4ResidualCofactorObstructions.separated_source_cofactor_impossible
      fnOut u00 u11 u01 n0 n1
      h00' h00flip' h11' h11flip' h01flat'

/-- All cases of the complete frontier reduce the capstone to its exceptional
    slot profile. -/
theorem canonical40_noInputAND_p_le_two_of_exceptional
    (c : Circuit) (hcan : Canonical40 c)
    (hex : ∀ (F : ShapeAFullFrontierCert c),
      F.g = F.m → F.u = 2 → F.q = 1 → F.m = 3 → F.n = 4 → F.v = 0 → False) :
    NoInputAND_p_le_two c := by
  change NoInputAND c → p c ≤ 2
  intro hno
  apply Classical.byContradiction
  intro hpNot
  have hp3 : 3 ≤ p c := by omega
  let F : ShapeAFullFrontierCert c :=
    Classical.choice (canonical40_shapeA_full_frontier_cert c hcan hno hp3)
  rcases F.hgIsMOrQ with hgm | hgq
  · rcases F.hvCase with hv0 | hvu | hvm | hvn
    · rcases F.hgMIndex hgm with hu1 | hidx
      · exact canonical40_gm_u1_v0_branch_impossible c hcan F hgm hu1 hv0
      · rcases hidx with ⟨hu2, hq1, hm3, hn4⟩
        exact hex F hgm hu2 hq1 hm3 hn4 hv0
    · exact canonical40_gm_vu_branch_impossible c hcan hno hp3 F hgm hvu
    · exact canonical40_gm_vm_branch_impossible c F hgm hvm
    · exact canonical40_gm_vn_branch_impossible c hcan hno hp3 F hgm hvn
  · rcases F.hvCase with hv0 | hvu | hvm | hvn
    · exact canonical40_gq_v0_branch_impossible c hcan F hgq hv0
    · exact canonical40_shapeA_branch_impossible c hcan hno hp3 F hgq hvu
    · exact canonical40_shapeB_branch_impossible c hcan hno hp3 F hgq hvm
    · have hgn := F.hgn
      have hvq := F.hvq
      omega

theorem canonical40_noInputAND_p_le_two
    (c : Circuit) (hcan : Canonical40 c) :
    NoInputAND_p_le_two c := by
  have hex : ∀ (F : ShapeAFullFrontierCert c),
      F.g = F.m → F.u = 2 → F.q = 1 → F.m = 3 → F.n = 4 → F.v = 0 → False := by
    intro F hgm hu2 hq1 hm3 hn4 hv0
    exact canonical40_gm_exceptional_v0_branch_impossible
      c hcan F hgm hu2 hq1 hm3 hn4 hv0
  exact canonical40_noInputAND_p_le_two_of_exceptional c hcan hex

end L4Parity
