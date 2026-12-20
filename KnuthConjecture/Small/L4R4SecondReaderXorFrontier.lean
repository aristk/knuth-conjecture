import KnuthConjecture.Small.L4R4SecondReaderAND

set_option autoImplicit false
namespace L4R4SecondReaderAND
open L4Canonical
open L4Parity
open L4ActualGraphCounts
open L4R1Counting
open L4R4TwoLeafFirstRootEscape
open L4R9PortLower

/-- The direct leaf other than the degree-two escaping input has degree one.
The particular root and the particular input witnesses are preserved. -/
theorem positive_root_xor_second_reader_other_leaf_degree_one
    (c : Circuit) (hcan : Canonical40 c)
    {root i j u : Nat} {bias : Bool}
    (hroot : root + 1 < c.length)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = Wire.inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = Wire.inp j)
    (huLeaf : u = i ∨ u = j)
    (huDeg : inpOutDeg c u = 2) :
    (u = i ∧ inpOutDeg c j = 1) ∨
    (u = j ∧ inpOutDeg c i = 1) := by
  have hnotBoth :=
    certified_two_leaf_root_not_both_escaping
      c hcan root bias i j hroot hrootFn hrootDeg
      hi hj hij hrootL hrootR
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  rcases huLeaf with hui | huj
  · left
    refine ⟨hui, ?_⟩
    have hi2 : inpOutDeg c i = 2 := by simpa [hui] using huDeg
    have hjpos : 0 < inpOutDeg c j := hred.inputs_live j hj
    have hjle : inpOutDeg c j ≤ 2 :=
      L4SixGateActualSlack.canonical40_inputOutDeg_le_two c hcan hj
    have hjne : inpOutDeg c j ≠ 2 := by
      intro hj2
      exact hnotBoth ⟨hi2, hj2⟩
    omega
  · right
    refine ⟨huj, ?_⟩
    have hj2 : inpOutDeg c j = 2 := by simpa [huj] using huDeg
    have hipos : 0 < inpOutDeg c i := hred.inputs_live i hi
    have hile : inpOutDeg c i ≤ 2 :=
      L4SixGateActualSlack.canonical40_inputOutDeg_le_two c hcan hi
    have hine : inpOutDeg c i ≠ 2 := by
      intro hi2
      exact hnotBoth ⟨hi2, hj2⟩
    omega

/-- Arithmetic only: among four inputs, when exactly three have degree one,
any input other than a given degree-two input has degree one.  The finite
case split is over the two INPUT INDICES, not circuit gates or wirings. -/
private theorem xor_second_other_input_degree_one_of_d1_three
    (c : Circuit) (hd1 : d1 c = 3)
    {u v : Nat} (hu : u < 4) (hdu : inpOutDeg c u = 2)
    (hv : v < 4) (hvu : v ≠ u) :
    inpOutDeg c v = 1 := by
  have huCases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  have hvCases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases huCases with rfl | rfl | rfl | rfl <;>
    rcases hvCases with rfl | rfl | rfl | rfl <;>
    simp_all [L4R1Complete.d1_flag_formula]
  all_goals
    by_cases h0 : inpOutDeg c 0 = 1
    all_goals by_cases h1 : inpOutDeg c 1 = 1
    all_goals by_cases h2 : inpOutDeg c 2 = 1
    all_goals by_cases h3 : inpOutDeg c 3 = 1
    all_goals simp_all

/-- If the circuit has a second branching XOR, the retained escaping input's
actual XOR second reader is necessarily GATE ZERO.  If that reader is not
zero, the retained root is the unique branching XOR. -/
theorem positive_root_xor_second_reader_zero_or_BX_one
    (c : Circuit) (hcan : Canonical40 c)
    {root i j u s : Nat} {bias sBias : Bool}
    (hroot : root + 1 < c.length)
    (hrootPos : 0 < root)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (_hfirst : ∀ k : Nat, ∀ a : Bool, k < root →
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
      gateOutDeg c k = 1)
    (_hij : i ≠ j)
    (_hi : i < 4) (_hj : j < 4)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = Wire.inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = Wire.inp j)
    (_hu : u < 4)
    (huLeaf : u = i ∨ u = j)
    (huDeg : inpOutDeg c u = 2)
    (hs : s < c.length)
    (hsNeRoot : s ≠ root)
    (hsReadsU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u)
    (_hsFn : (c.getD s GATE_DEFAULT).fn = GateFn.xorLike sBias) :
    s = 0 ∨ BX c = 1 := by
  have hrootC : root < c.length := by omega
  have hrootReadsU :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp u := by
    rcases huLeaf with hui | huj
    · left
      simpa [hui] using hrootL
    · right
      simpa [huj] using hrootR
  have hrootMem : root ∈ bxPositions c := by
    have hfn' :
        ((c[root]?).getD GATE_DEFAULT).fn = GateFn.xorLike bias := by
      simpa only [List.getD_eq_getElem?_getD] using hrootFn
    unfold bxPositions
    apply List.mem_filter.2
    refine ⟨List.mem_range.2 hrootC, ?_⟩
    simp [L4Parity.isXorGateB, hfn', hrootDeg]
  have hBXpos : 1 ≤ BX c := by
    have hlenPos : 0 < (bxPositions c).length :=
      List.length_pos_of_mem hrootMem
    rw [bxPositions_length] at hlenPos
    omega
  have hBXle : BX c ≤ 2 :=
    L4R4TwoInputGate.canonical40_BX_le_two c hcan
  by_cases hBX1 : BX c = 1
  · exact Or.inr hBX1
  · have hBX2 : BX c = 2 := by omega
    left
    apply Classical.byContradiction
    intro hsNeZero
    have hrootNeZero : root ≠ 0 := by omega
    have hred : GraphReduced 4 c :=
      L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
        0 (by omega) c hcan.1
    obtain ⟨i0, j0, hi0, hj0, hij0, h0L, h0R⟩ :=
      L4R4TwoInputGate.gate_zero_reads_two_inputs
        c hcan.1.1 hred (by omega)
    have h0notU :
        ¬ ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp u ∨
           (c.getD 0 GATE_DEFAULT).rhs = Wire.inp u) := by
      intro h0ReadsU
      have hreaders :=
        degree_two_readers_exhausted
          c u root s 0 huDeg hrootC
          (R1Star.refsInpB_true_of_reads _ _ hrootReadsU)
          hs hsNeRoot.symm
          (R1Star.refsInpB_true_of_reads _ _ hsReadsU)
          (by omega)
          (R1Star.refsInpB_true_of_reads _ _ h0ReadsU)
      rcases hreaders with h0r | h0s
      · exact hrootNeZero h0r.symm
      · exact hsNeZero h0s.symm
    have hi0neU : i0 ≠ u := by
      intro hiu
      apply h0notU
      exact Or.inl (by simpa [hiu] using h0L)
    have hj0neU : j0 ≠ u := by
      intro hju
      apply h0notU
      exact Or.inr (by simpa [hju] using h0R)
    have hd1Eq :=
      L4R4ThreeLeafDegreeOneBound.canonical40_d1_eq_BX_add_one
        c hcan
    have hd1 : d1 c = 3 := by omega
    have hi0Deg : inpOutDeg c i0 = 1 :=
      xor_second_other_input_degree_one_of_d1_three
        c hd1 (by omega) huDeg hi0 hi0neU
    have hj0Deg : inpOutDeg c j0 = 1 :=
      xor_second_other_input_degree_one_of_d1_three
        c hd1 (by omega) huDeg hj0 hj0neU
    have hmin : L4GraphReducedMinimal.LengthMinimalFor
        (MOD 3 0 4) c :=
      L4SixGateActualSlack.lengthMinimalFor_of_sixGateMOD3_4
        0 (by omega) c hcan.1
    exact False.elim
      (L4R4TwoInputGate.two_input_gate_degree_one_impossible
        c hmin 0 i0 j0 (by omega) hi0 hj0 hij0
        (Or.inl h0L) (Or.inr h0R) hi0Deg hj0Deg)

/-- The preceding dichotomy and the original hfirst also certify the actual
out-degree of s in the gate-zero branch. -/
theorem positive_root_xor_second_reader_frontier
    (c : Circuit) (hcan : Canonical40 c)
    {root i j u s : Nat} {bias sBias : Bool}
    (hroot : root + 1 < c.length)
    (hrootPos : 0 < root)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hfirst : ∀ k : Nat, ∀ a : Bool, k < root →
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
      gateOutDeg c k = 1)
    (hij : i ≠ j)
    (hi : i < 4) (hj : j < 4)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = Wire.inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = Wire.inp j)
    (hu : u < 4)
    (huLeaf : u = i ∨ u = j)
    (huDeg : inpOutDeg c u = 2)
    (hs : s < c.length)
    (hsNeRoot : s ≠ root)
    (hsReadsU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u)
    (hsFn : (c.getD s GATE_DEFAULT).fn = GateFn.xorLike sBias) :
    (s = 0 ∧ gateOutDeg c s = 1) ∨
    (BX c = 1 ∧ d1 c = 2) := by
  have hsplit :=
    positive_root_xor_second_reader_zero_or_BX_one
      c hcan hroot hrootPos hrootFn hrootDeg hfirst
      hij hi hj hrootL hrootR hu huLeaf huDeg
      hs hsNeRoot hsReadsU hsFn
  rcases hsplit with hsZero | hBXOne
  · left
    refine ⟨hsZero, ?_⟩
    exact hfirst s sBias (by omega) hsFn
  · right
    refine ⟨hBXOne, ?_⟩
    have heq :=
      L4R4ThreeLeafDegreeOneBound.canonical40_d1_eq_BX_add_one
        c hcan
    omega

theorem three_raw_inputs_exhausted_by_two_gates
    (c : Circuit) {u v w root s : Nat}
    (huDegree : inpOutDeg c u = 2)
    (hvDegree : inpOutDeg c v = 1)
    (hwDegree : inpOutDeg c w = 1)
    (hroot : root < c.length) (hs : s < c.length)
    (hrootNeS : root ≠ s)
    (hrootReadU :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp u)
    (hsReadU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u)
    (hsReadV :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp v ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp v)
    (hrootReadW :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp w ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp w) :
    ∀ q : Nat, q < c.length → q ≠ root → q ≠ s →
      ¬ (((c.getD q GATE_DEFAULT).lhs = Wire.inp u ∨
           (c.getD q GATE_DEFAULT).rhs = Wire.inp u) ∨
         ((c.getD q GATE_DEFAULT).lhs = Wire.inp v ∨
           (c.getD q GATE_DEFAULT).rhs = Wire.inp v) ∨
         ((c.getD q GATE_DEFAULT).lhs = Wire.inp w ∨
           (c.getD q GATE_DEFAULT).rhs = Wire.inp w)) := by
  have hru := R1Star.refsInpB_true_of_reads _ _ hrootReadU
  have hsu := R1Star.refsInpB_true_of_reads _ _ hsReadU
  intro q hq hqNeRoot hqNeS hread
  rcases hread with hreadU | hreadV | hreadW
  · have hqu := R1Star.refsInpB_true_of_reads _ _ hreadU
    have hthird := degree_two_readers_exhausted
      c u root s q huDegree hroot hru hs hrootNeS hsu hq hqu
    rcases hthird with hqr | hqs
    · exact hqNeRoot hqr
    · exact hqNeS hqs
  · have hsq : s = q :=
      R1Star.inp_reader_unique_of_outDeg_one
        c v s q hvDegree hs hq hsReadV hreadV
    exact hqNeS hsq.symm
  · have hrq : root = q :=
      R1Star.inp_reader_unique_of_outDeg_one
        c w root q hwDegree hroot hq hrootReadW hreadW
    exact hqNeRoot hrq.symm

/-- In the `BX = 2` branch the only gates reading three distinct raw inputs
are the retained root and its actual second reader, gate zero. -/
theorem positive_root_xor_second_reader_BX_two_raw_input_cut
    (c : Circuit) (hcan : Canonical40 c)
    {root i j u s : Nat} {bias sBias : Bool}
    (hroot : root + 1 < c.length)
    (hrootPos : 0 < root)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hfirst : ∀ k : Nat, ∀ a : Bool, k < root →
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
      gateOutDeg c k = 1)
    (hij : i ≠ j)
    (hi : i < 4) (hj : j < 4)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = Wire.inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = Wire.inp j)
    (hu : u < 4) (huLeaf : u = i ∨ u = j)
    (huDeg : inpOutDeg c u = 2)
    (hs : s < c.length) (hsNeRoot : s ≠ root)
    (hsReadsU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u)
    (hsFn : (c.getD s GATE_DEFAULT).fn = GateFn.xorLike sBias)
    (hBX2 : BX c = 2) :
    ∃ v w : Nat,
      v < 4 ∧ w < 4 ∧ v ≠ u ∧ w ≠ u ∧ v ≠ w ∧
      inpOutDeg c v = 1 ∧ inpOutDeg c w = 1 ∧
      (((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∧
        (c.getD s GATE_DEFAULT).rhs = Wire.inp v) ∨
       ((c.getD s GATE_DEFAULT).lhs = Wire.inp v ∧
        (c.getD s GATE_DEFAULT).rhs = Wire.inp u)) ∧
      (((c.getD root GATE_DEFAULT).lhs = Wire.inp u ∧
        (c.getD root GATE_DEFAULT).rhs = Wire.inp w) ∨
       ((c.getD root GATE_DEFAULT).lhs = Wire.inp w ∧
        (c.getD root GATE_DEFAULT).rhs = Wire.inp u)) ∧
      (∀ q : Nat, q < c.length → q ≠ root → q ≠ s →
        ¬ (((c.getD q GATE_DEFAULT).lhs = Wire.inp u ∨
             (c.getD q GATE_DEFAULT).rhs = Wire.inp u) ∨
           ((c.getD q GATE_DEFAULT).lhs = Wire.inp v ∨
             (c.getD q GATE_DEFAULT).rhs = Wire.inp v) ∨
           ((c.getD q GATE_DEFAULT).lhs = Wire.inp w ∨
             (c.getD q GATE_DEFAULT).rhs = Wire.inp w))) := by
  have hsplit := positive_root_xor_second_reader_frontier
    c hcan hroot hrootPos hrootFn hrootDeg hfirst
    hij hi hj hrootL hrootR hu huLeaf huDeg hs hsNeRoot hsReadsU hsFn
  have hsZero : s = 0 := by
    rcases hsplit with hzero | hone
    · exact hzero.1
    · omega
  have hsDegree : gateOutDeg c s = 1 := by
    rw [hsZero]
    exact hfirst 0 sBias (by omega) (by simpa [hsZero] using hsFn)
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨i0, j0, hi0, hj0, hij0, h0L, h0R⟩ :=
    L4R4TwoInputGate.gate_zero_reads_two_inputs
      c hcan.1.1 hred (by omega)
  have hread0 :
      (c.getD 0 GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD 0 GATE_DEFAULT).rhs = Wire.inp u := by
    simpa [hsZero] using hsReadsU
  obtain ⟨v, hv, hvNeU, h0Shape, hvRead0⟩ :
      ∃ v : Nat, v < 4 ∧ v ≠ u ∧
        (((c.getD 0 GATE_DEFAULT).lhs = Wire.inp u ∧
          (c.getD 0 GATE_DEFAULT).rhs = Wire.inp v) ∨
         ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp v ∧
          (c.getD 0 GATE_DEFAULT).rhs = Wire.inp u)) ∧
        ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp v ∨
         (c.getD 0 GATE_DEFAULT).rhs = Wire.inp v) := by
    rcases hread0 with hreadL | hreadR
    · have hi0Eq : i0 = u := Wire.inp.inj (h0L.symm.trans hreadL)
      refine ⟨j0, hj0, ?_, Or.inl ⟨?_, h0R⟩, Or.inr h0R⟩
      · intro hju
        exact hij0 (hi0Eq.trans hju.symm)
      · rw [hi0Eq] at h0L
        exact h0L
    · have hj0Eq : j0 = u := Wire.inp.inj (h0R.symm.trans hreadR)
      refine ⟨i0, hi0, ?_, Or.inr ⟨h0L, ?_⟩, Or.inl h0L⟩
      · intro hiu
        exact hij0 (hiu.trans hj0Eq.symm)
      · rw [hj0Eq] at h0R
        exact h0R
  have hsShape :
      (((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∧
        (c.getD s GATE_DEFAULT).rhs = Wire.inp v) ∨
       ((c.getD s GATE_DEFAULT).lhs = Wire.inp v ∧
        (c.getD s GATE_DEFAULT).rhs = Wire.inp u)) := by
    simpa [hsZero] using h0Shape
  have hsReadV :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp v ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp v := by
    simpa [hsZero] using hvRead0
  have hd1Eq :=
    L4R4ThreeLeafDegreeOneBound.canonical40_d1_eq_BX_add_one c hcan
  have hd1 : d1 c = 3 := by omega
  have hvDegree : inpOutDeg c v = 1 :=
    xor_second_other_input_degree_one_of_d1_three
      c hd1 hu huDeg hv hvNeU
  have hvNeI : v ≠ i := by
    intro hvi
    have hrootReadV :
        (c.getD root GATE_DEFAULT).lhs = Wire.inp v ∨
        (c.getD root GATE_DEFAULT).rhs = Wire.inp v :=
      Or.inl (by rw [hvi]; exact hrootL)
    have hzeroRoot : (0 : Nat) = root :=
      R1Star.inp_reader_unique_of_outDeg_one
        c v 0 root hvDegree (by omega) (by omega) hvRead0 hrootReadV
    omega
  have hvNeJ : v ≠ j := by
    intro hvj
    have hrootReadV :
        (c.getD root GATE_DEFAULT).lhs = Wire.inp v ∨
        (c.getD root GATE_DEFAULT).rhs = Wire.inp v :=
      Or.inr (by rw [hvj]; exact hrootR)
    have hzeroRoot : (0 : Nat) = root :=
      R1Star.inp_reader_unique_of_outDeg_one
        c v 0 root hvDegree (by omega) (by omega) hvRead0 hrootReadV
    omega
  have hprofile :=
    positive_root_xor_second_reader_other_leaf_degree_one
      c hcan hroot hrootFn hrootDeg hi hj hij hrootL hrootR huLeaf huDeg
  rcases hprofile with ⟨hui, hjDegree⟩ | ⟨huj, hiDegree⟩
  · have hwNeU : j ≠ u := by
      intro hju
      exact hij (hui.symm.trans hju.symm)
    have hrootReadU :
        (c.getD root GATE_DEFAULT).lhs = Wire.inp u ∨
        (c.getD root GATE_DEFAULT).rhs = Wire.inp u :=
      Or.inl (by rw [hui]; exact hrootL)
    have hcut := three_raw_inputs_exhausted_by_two_gates
      c huDeg hvDegree hjDegree (by omega) hs hsNeRoot.symm hrootReadU
      (by simpa [hsZero] using hsReadsU)
      hsReadV (Or.inr hrootR)
    refine ⟨v, j, hv, hj, hvNeU, hwNeU, ?_, hvDegree, hjDegree,
      ?_, ?_, hcut⟩
    · exact hvNeJ
    · simpa [hsZero] using hsShape
    · exact Or.inl ⟨by rw [hui]; exact hrootL, hrootR⟩
  · have hwNeU : i ≠ u := by
      intro hiu
      exact hij (hiu.trans huj)
    have hrootReadU :
        (c.getD root GATE_DEFAULT).lhs = Wire.inp u ∨
        (c.getD root GATE_DEFAULT).rhs = Wire.inp u :=
      Or.inr (by rw [huj]; exact hrootR)
    have hcut := three_raw_inputs_exhausted_by_two_gates
      c huDeg hvDegree hiDegree (by omega) hs hsNeRoot.symm hrootReadU
      (by simpa [hsZero] using hsReadsU)
      hsReadV (Or.inl hrootL)
    refine ⟨v, i, hv, hi, hvNeU, hwNeU, ?_, hvDegree, hiDegree,
      ?_, ?_, hcut⟩
    · exact hvNeI
    · simpa [hsZero] using hsShape
    · exact Or.inr ⟨hrootL, by rw [huj]; exact hrootR⟩

private def xorTripleFlip (x : Nat → Bool) (u v w : Nat) : Nat → Bool :=
  fun k => if k = u ∨ k = v ∨ k = w then !(x k) else x k

private theorem xorTripleFlip_at
    (x : Nat → Bool) (u v w k : Nat)
    (hk : k = u ∨ k = v ∨ k = w) :
    xorTripleFlip x u v w k = !(x k) := by
  simp [xorTripleFlip, hk]

private theorem xorTripleFlip_off
    (x : Nat → Bool) (u v w k : Nat)
    (hu : k ≠ u) (hv : k ≠ v) (hw : k ≠ w) :
    xorTripleFlip x u v w k = x k := by
  simp [xorTripleFlip, hu, hv, hw]

private theorem getWire_xorTripleFlip_eq_of_no_raw
    (x : Nat → Bool) (prior : List Bool) (u v w : Nat) (z : Wire)
    (hu : z ≠ Wire.inp u) (hv : z ≠ Wire.inp v)
    (hw : z ≠ Wire.inp w) :
    getWire x prior z = getWire (xorTripleFlip x u v w) prior z := by
  cases z with
  | inp k =>
      have hku : k ≠ u := by
        intro h
        exact hu (by simp [h])
      have hkv : k ≠ v := by
        intro h
        exact hv (by simp [h])
      have hkw : k ≠ w := by
        intro h
        exact hw (by simp [h])
      simp [getWire, xorTripleFlip_off x u v w k hku hkv hkw]
  | gate k => rfl
  | const b => rfl

theorem xorLike_both_operands_complement (a x y : Bool) :
    evalGate (.xorLike a) (!x) (!y) = evalGate (.xorLike a) x y := by
  cases a <;> cases x <;> cases y <;> rfl

private theorem xorLike_two_named_flips
    (bias : Bool) (x y : Nat → Bool) (u w : Nat)
    (hu : y u = !(x u)) (hw : y w = !(x w)) :
    evalGate (.xorLike bias) (x u) (x w) =
      evalGate (.xorLike bias) (y u) (y w) := by
  rw [hu, hw]
  exact (xorLike_both_operands_complement bias (x u) (x w)).symm

/-- If only two specified XOR gates read three raw coordinates, flipping
those coordinates together preserves the circuit output. -/
theorem xor_two_raw_gates_triple_flip_output_invariant
    (c : Circuit) (x : Nat → Bool)
    {root s u v w : Nat} {rootBias sBias : Bool}
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike rootBias)
    (hsFn : (c.getD s GATE_DEFAULT).fn = .xorLike sBias)
    (hrootShape :
      ((c.getD root GATE_DEFAULT).lhs = .inp u ∧
       (c.getD root GATE_DEFAULT).rhs = .inp w) ∨
      ((c.getD root GATE_DEFAULT).lhs = .inp w ∧
       (c.getD root GATE_DEFAULT).rhs = .inp u))
    (hsShape :
      ((c.getD s GATE_DEFAULT).lhs = .inp u ∧
       (c.getD s GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD s GATE_DEFAULT).lhs = .inp v ∧
       (c.getD s GATE_DEFAULT).rhs = .inp u))
    (hcut : ∀ q : Nat, q < c.length → q ≠ root → q ≠ s →
      ¬ (((c.getD q GATE_DEFAULT).lhs = .inp u ∨
           (c.getD q GATE_DEFAULT).rhs = .inp u) ∨
         ((c.getD q GATE_DEFAULT).lhs = .inp v ∨
           (c.getD q GATE_DEFAULT).rhs = .inp v) ∨
         ((c.getD q GATE_DEFAULT).lhs = .inp w ∨
           (c.getD q GATE_DEFAULT).rhs = .inp w))) :
    circuitOutput c x = circuitOutput c (xorTripleFlip x u v w) := by
  let y := xorTripleFlip x u v w
  have huFlip : y u = !(x u) := xorTripleFlip_at x u v w u (Or.inl rfl)
  have hvFlip : y v = !(x v) := xorTripleFlip_at x u v w v (Or.inr (Or.inl rfl))
  have hwFlip : y w = !(x w) := xorTripleFlip_at x u v w w (Or.inr (Or.inr rfl))
  have hgate :
      ∀ gd : GateDef, gd ∈ c → ∀ prior : List Bool,
        evalGate gd.fn (getWire x prior gd.lhs)
          (getWire x prior gd.rhs) =
        evalGate gd.fn (getWire y prior gd.lhs)
          (getWire y prior gd.rhs) := by
    intro gd hmem prior
    obtain ⟨q, hq, hget⟩ := List.mem_iff_getElem.mp hmem
    have hqDef : c.getD q GATE_DEFAULT = gd := by
      rw [getD_eq_get c q hq]
      exact hget
    by_cases hqr : q = root
    · subst q
      rcases hrootShape with hshape | hshape
      · calc
          evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) =
              evalGate (.xorLike rootBias) (x u) (x w) := by
                rw [← hqDef, hrootFn, hshape.1, hshape.2]
                rfl
          _ = evalGate (.xorLike rootBias) (y u) (y w) :=
            xorLike_two_named_flips rootBias x y u w huFlip hwFlip
          _ = evalGate gd.fn (getWire y prior gd.lhs) (getWire y prior gd.rhs) := by
                rw [← hqDef, hrootFn, hshape.1, hshape.2]
                rfl
      · calc
          evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) =
              evalGate (.xorLike rootBias) (x w) (x u) := by
                rw [← hqDef, hrootFn, hshape.1, hshape.2]
                rfl
          _ = evalGate (.xorLike rootBias) (y w) (y u) :=
            xorLike_two_named_flips rootBias x y w u hwFlip huFlip
          _ = evalGate gd.fn (getWire y prior gd.lhs) (getWire y prior gd.rhs) := by
                rw [← hqDef, hrootFn, hshape.1, hshape.2]
                rfl
    · by_cases hqs : q = s
      · subst q
        rcases hsShape with hshape | hshape
        · calc
            evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) =
                evalGate (.xorLike sBias) (x u) (x v) := by
                  rw [← hqDef, hsFn, hshape.1, hshape.2]
                  rfl
            _ = evalGate (.xorLike sBias) (y u) (y v) :=
              xorLike_two_named_flips sBias x y u v huFlip hvFlip
            _ = evalGate gd.fn (getWire y prior gd.lhs) (getWire y prior gd.rhs) := by
                  rw [← hqDef, hsFn, hshape.1, hshape.2]
                  rfl
        · calc
            evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) =
                evalGate (.xorLike sBias) (x v) (x u) := by
                  rw [← hqDef, hsFn, hshape.1, hshape.2]
                  rfl
            _ = evalGate (.xorLike sBias) (y v) (y u) :=
              xorLike_two_named_flips sBias x y v u hvFlip huFlip
            _ = evalGate gd.fn (getWire y prior gd.lhs) (getWire y prior gd.rhs) := by
                  rw [← hqDef, hsFn, hshape.1, hshape.2]
                  rfl
      · have hqCut := hcut q hq hqr hqs
        have hcutDef :
            ¬ ((gd.lhs = .inp u ∨ gd.rhs = .inp u) ∨
               ((gd.lhs = .inp v ∨ gd.rhs = .inp v) ∨
                (gd.lhs = .inp w ∨ gd.rhs = .inp w))) := by
          intro hbad
          apply hqCut
          simpa only [← hqDef] using hbad
        have hL : getWire x prior gd.lhs = getWire y prior gd.lhs :=
          getWire_xorTripleFlip_eq_of_no_raw x prior u v w gd.lhs
            (by intro h; exact hcutDef (Or.inl (Or.inl h)))
            (by intro h; exact hcutDef (Or.inr (Or.inl (Or.inl h))))
            (by intro h; exact hcutDef (Or.inr (Or.inr (Or.inl h))))
        have hR : getWire x prior gd.rhs = getWire y prior gd.rhs :=
          getWire_xorTripleFlip_eq_of_no_raw x prior u v w gd.rhs
            (by intro h; exact hcutDef (Or.inl (Or.inr h)))
            (by intro h; exact hcutDef (Or.inr (Or.inl (Or.inr h))))
            (by intro h; exact hcutDef (Or.inr (Or.inr (Or.inr h))))
        rw [hL, hR]
  exact circuitOutput_eq_of_gatewise c x y hgate

private def xorCutWitnessX (u v : Nat) : Nat → Bool :=
  fun k => if k = u ∨ k = v then false else true

private theorem xorCutWitness_flip_eq
    {u v w : Nat} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    xorTripleFlip (xorCutWitnessX u v) u v w =
      (fun k => if k = w then false else true) := by
  funext k
  by_cases hku : k = u
  · subst k
    simp [xorTripleFlip, xorCutWitnessX, huw]
  · by_cases hkv : k = v
    · subst k
      simp [xorTripleFlip, xorCutWitnessX, huv.symm, hvw]
    · by_cases hkw : k = w
      · subst k
        simp [xorTripleFlip, xorCutWitnessX, huw.symm, hvw.symm]
      · simp [xorTripleFlip, xorCutWitnessX, hku, hkv, hkw]

private theorem xorCutWitness_two_ones
    {u v : Nat} (hu : u < 4) (hv : v < 4) (huv : u ≠ v) :
    popcountBelow 4 (xorCutWitnessX u v) = 2 := by
  have huCases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  have hvCases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  have hpop := L4R9PortLower.popcountBelow4 (xorCutWitnessX u v)
  rw [hpop]
  rcases huCases with rfl | rfl | rfl | rfl <;>
    rcases hvCases with rfl | rfl | rfl | rfl <;>
    simp_all [xorCutWitnessX]

private theorem xorCutWitness_three_ones
    {w : Nat} (hw : w < 4) :
    popcountBelow 4 (fun k => if k = w then false else true) = 3 := by
  have hwCases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  have hpop := L4R9PortLower.popcountBelow4 (fun k => if k = w then false else true)
  rw [hpop]
  rcases hwCases with rfl | rfl | rfl | rfl <;> simp

/-- The explicit triple-flip witness has input weights two and three. -/
theorem MOD40_not_invariant_under_three_distinct_flips
    {u v w : Nat}
    (hu : u < 4) (hv : v < 4) (hw : w < 4)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ x : Nat → Bool,
      MOD 3 0 4 x ≠ MOD 3 0 4 (xorTripleFlip x u v w) := by
  let x := xorCutWitnessX u v
  refine ⟨x, ?_⟩
  have hx : popcountBelow 4 x = 2 := xorCutWitness_two_ones hu hv huv
  have hy : popcountBelow 4 (xorTripleFlip x u v w) = 3 := by
    rw [xorCutWitness_flip_eq huv huw hvw]
    exact xorCutWitness_three_ones hw
  have hxmod : MOD 3 0 4 x = false := by simp [MOD, hx]
  have hymod : MOD 3 0 4 (xorTripleFlip x u v w) = true := by
    simp [MOD, hy]
  intro heq
  have hfalse : (false : Bool) = true := by
    calc
      false = MOD 3 0 4 x := hxmod.symm
      _ = MOD 3 0 4 (xorTripleFlip x u v w) := heq
      _ = true := hymod
  cases hfalse

/-- A two-XOR raw-input cut contradicts the full `MOD 3 0 4` semantics. -/
theorem MOD40_two_raw_xor_gate_cut_impossible
    (c : Circuit)
    (hcomp : ∀ x : Nat → Bool, circuitOutput c x = MOD 3 0 4 x)
    {root s u v w : Nat} {rootBias sBias : Bool}
    (hu : u < 4) (hv : v < 4) (hw : w < 4)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = .xorLike rootBias)
    (hsFn : (c.getD s GATE_DEFAULT).fn = .xorLike sBias)
    (hrootShape :
      ((c.getD root GATE_DEFAULT).lhs = .inp u ∧
       (c.getD root GATE_DEFAULT).rhs = .inp w) ∨
      ((c.getD root GATE_DEFAULT).lhs = .inp w ∧
       (c.getD root GATE_DEFAULT).rhs = .inp u))
    (hsShape :
      ((c.getD s GATE_DEFAULT).lhs = .inp u ∧
       (c.getD s GATE_DEFAULT).rhs = .inp v) ∨
      ((c.getD s GATE_DEFAULT).lhs = .inp v ∧
       (c.getD s GATE_DEFAULT).rhs = .inp u))
    (hcut : ∀ q : Nat, q < c.length → q ≠ root → q ≠ s →
      ¬ (((c.getD q GATE_DEFAULT).lhs = .inp u ∨
           (c.getD q GATE_DEFAULT).rhs = .inp u) ∨
         ((c.getD q GATE_DEFAULT).lhs = .inp v ∨
           (c.getD q GATE_DEFAULT).rhs = .inp v) ∨
         ((c.getD q GATE_DEFAULT).lhs = .inp w ∨
           (c.getD q GATE_DEFAULT).rhs = .inp w))) : False := by
  obtain ⟨x, hdiff⟩ :=
    MOD40_not_invariant_under_three_distinct_flips hu hv hw huv huw hvw
  apply hdiff
  calc
    MOD 3 0 4 x = circuitOutput c x := (hcomp x).symm
    _ = circuitOutput c (xorTripleFlip x u v w) :=
      xor_two_raw_gates_triple_flip_output_invariant
        c x hrootFn hsFn hrootShape hsShape hcut
    _ = MOD 3 0 4 (xorTripleFlip x u v w) := hcomp _

/-- The retained positive-index root's second XOR reader cannot be gate zero
when `BX=2`: the raw-input cut and triple-flip witness contradict MOD. -/
theorem positive_root_xor_second_reader_BX_two_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {root i j u s : Nat} {bias sBias : Bool}
    (hroot : root + 1 < c.length)
    (hrootPos : 0 < root)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hfirst : ∀ k : Nat, ∀ a : Bool, k < root →
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a → gateOutDeg c k = 1)
    (hij : i ≠ j) (hi : i < 4) (hj : j < 4)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = Wire.inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = Wire.inp j)
    (hu : u < 4) (huLeaf : u = i ∨ u = j)
    (huDeg : inpOutDeg c u = 2)
    (hs : s < c.length) (hsNeRoot : s ≠ root)
    (hsReadsU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u)
    (hsFn : (c.getD s GATE_DEFAULT).fn = GateFn.xorLike sBias)
    (hBX2 : BX c = 2) : False := by
  obtain ⟨v, w, hv, hw, hvNeU, hwNeU, hvw, hvDeg, hwDeg,
    hsShape, hrootShape, hcut⟩ :=
      positive_root_xor_second_reader_BX_two_raw_input_cut
        c hcan hroot hrootPos hrootFn hrootDeg hfirst hij hi hj
        hrootL hrootR hu huLeaf huDeg hs hsNeRoot hsReadsU hsFn hBX2
  exact MOD40_two_raw_xor_gate_cut_impossible
    c hcan.1.2.1 hu hv hw hvNeU.symm hwNeU.symm hvw
    hrootFn hsFn hrootShape hsShape hcut

/-- The actual positive-index XOR root and its second reader are the two
branching XOR positions, so `BX=2` is impossible and `d1=BX+1` fixes both. -/
theorem positive_root_xor_second_reader_forces_BX_one
    (c : Circuit) (hcan : Canonical40 c)
    {root i j u s : Nat} {bias sBias : Bool}
    (hroot : root + 1 < c.length)
    (hrootPos : 0 < root)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hfirst : ∀ k : Nat, ∀ a : Bool, k < root →
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a → gateOutDeg c k = 1)
    (hij : i ≠ j) (hi : i < 4) (hj : j < 4)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = Wire.inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = Wire.inp j)
    (hu : u < 4) (huLeaf : u = i ∨ u = j)
    (huDeg : inpOutDeg c u = 2)
    (hs : s < c.length) (hsNeRoot : s ≠ root)
    (hsReadsU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u)
    (hsFn : (c.getD s GATE_DEFAULT).fn = GateFn.xorLike sBias) :
    BX c = 1 ∧ d1 c = 2 := by
  have hrootC : root < c.length := by omega
  have hrootMem : root ∈ bxPositions c := by
    have hfn' :
        ((c[root]?).getD GATE_DEFAULT).fn = GateFn.xorLike bias := by
      simpa only [List.getD_eq_getElem?_getD] using hrootFn
    unfold bxPositions
    apply List.mem_filter.2
    refine ⟨List.mem_range.2 hrootC, ?_⟩
    simp [L4Parity.isXorGateB, hfn', hrootDeg]
  have hpos : 1 ≤ BX c := by
    have hlenPos : 0 < (bxPositions c).length :=
      List.length_pos_of_mem hrootMem
    rw [bxPositions_length] at hlenPos
    omega
  have hle : BX c ≤ 2 :=
    L4R4TwoInputGate.canonical40_BX_le_two c hcan
  have hne : BX c ≠ 2 := by
    intro h2
    exact positive_root_xor_second_reader_BX_two_impossible
      c hcan hroot hrootPos hrootFn hrootDeg hfirst
      hij hi hj hrootL hrootR hu huLeaf huDeg
      hs hsNeRoot hsReadsU hsFn h2
  have hBX : BX c = 1 := by omega
  have hd1Eq := L4R4ThreeLeafDegreeOneBound.canonical40_d1_eq_BX_add_one c hcan
  exact ⟨hBX, by omega⟩

private theorem other_degree_one_input_is_bad_outside_tree
    (c : Circuit) (hcan : Canonical40 c)
    (T : L4R4PrimaryTree.SelectedPrimaryParityTree c)
    {w : Nat} (hwMem : w ∈ T.leaves)
    (hwDegree : inpOutDeg c w = 1) (hBX : BX c = 1) :
    ∃ k : Nat,
      k < 4 ∧ k ≠ w ∧ inpOutDeg c k = 1 ∧
      k ∉ T.leaves ∧ Nonempty (R1Star.BadWitness c k) := by
  have hd1 : d1 c = 2 := by
    have heq := L4R4ThreeLeafDegreeOneBound.canonical40_d1_eq_BX_add_one c hcan
    omega
  obtain ⟨a, b, ha, hb, hab, hda, hdb⟩ :=
    L4R4TwoLeafFirstRootEscape.d1_eq_two_has_two_inputs c hd1
  by_cases haw : a = w
  · have hbw : b ≠ w := by
      intro h
      exact hab (haw.trans h.symm)
    have hbad := L4R4ThreeLeafDegreeOneBound.canonical40_BX_one_other_degree_one_is_bad
      c hcan T hwMem (by intro h; exact hbw h.symm) hb hwDegree hdb hBX
    exact ⟨b, hb, hbw, hdb, hbad.1, hbad.2⟩
  · have hbad := L4R4ThreeLeafDegreeOneBound.canonical40_BX_one_other_degree_one_is_bad
      c hcan T hwMem (by intro h; exact haw h.symm) ha hwDegree hda hBX
    exact ⟨a, ha, haw, hda, hbad.1, hbad.2⟩

/-- When `BX=1`, a degree-one input outside the retained two-leaf root has
an R1 bad witness. The original root and input indices are retained. -/
theorem positive_root_xor_second_reader_BX_one_has_named_outside_bad_input
    (c : Circuit) (hcan : Canonical40 c)
    {root i j u s : Nat} {bias sBias : Bool}
    (hroot : root + 1 < c.length)
    (hrootPos : 0 < root)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hfirst : ∀ k : Nat, ∀ a : Bool, k < root →
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a → gateOutDeg c k = 1)
    (hij : i ≠ j) (hi : i < 4) (hj : j < 4)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = Wire.inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = Wire.inp j)
    (hu : u < 4) (huLeaf : u = i ∨ u = j)
    (huDeg : inpOutDeg c u = 2)
    (hs : s < c.length) (hsNeRoot : s ≠ root)
    (hsReadsU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u)
    (hsFn : (c.getD s GATE_DEFAULT).fn = GateFn.xorLike sBias) :
    BX c = 1 ∧ d1 c = 2 ∧
    ∃ k : Nat, k < 4 ∧ k ≠ i ∧ k ≠ j ∧ k ≠ u ∧
      inpOutDeg c k = 1 ∧ Nonempty (R1Star.BadWitness c k) := by
  obtain ⟨hBX, hd1⟩ := positive_root_xor_second_reader_forces_BX_one
    c hcan hroot hrootPos hrootFn hrootDeg hfirst hij hi hj
    hrootL hrootR hu huLeaf huDeg hs hsNeRoot hsReadsU hsFn
  let T : L4R4PrimaryTree.SelectedPrimaryParityTree c :=
    { root := root
      leaves := [i, j]
      tree := by
        have hL : L4R4PrimaryTree.PrimaryParityBranch c
            (c.getD root GATE_DEFAULT).lhs [i] := by
          rw [hrootL]
          exact L4R4PrimaryTree.PrimaryParityBranch.leaf i hi
        have hR : L4R4PrimaryTree.PrimaryParityBranch c
            (c.getD root GATE_DEFAULT).rhs [j] := by
          rw [hrootR]
          exact L4R4PrimaryTree.PrimaryParityBranch.leaf j hj
        simpa using
          (L4R4PrimaryTree.PrimaryParityTree.root root (by omega)
            bias hrootFn (by omega) hL hR) }
  have hprofile := positive_root_xor_second_reader_other_leaf_degree_one
    c hcan hroot hrootFn hrootDeg hi hj hij hrootL hrootR huLeaf huDeg
  have hbad : ∃ k : Nat,
      k < 4 ∧ k ∉ T.leaves ∧ inpOutDeg c k = 1 ∧
      Nonempty (R1Star.BadWitness c k) := by
    rcases hprofile with ⟨_, hjDeg⟩ | ⟨_, hiDeg⟩
    · obtain ⟨k, hk, _hkj, hkDeg, hkOutside, hkBad⟩ :=
        other_degree_one_input_is_bad_outside_tree
          c hcan T (by simp [T]) hjDeg hBX
      exact ⟨k, hk, hkOutside, hkDeg, hkBad⟩
    · obtain ⟨k, hk, _hki, hkDeg, hkOutside, hkBad⟩ :=
        other_degree_one_input_is_bad_outside_tree
          c hcan T (by simp [T]) hiDeg hBX
      exact ⟨k, hk, hkOutside, hkDeg, hkBad⟩
  obtain ⟨k, hk, hkOutside, hkDeg, hkBad⟩ := hbad
  have hki : k ≠ i := by
    intro h
    apply hkOutside
    simp [T, h]
  have hkj : k ≠ j := by
    intro h
    apply hkOutside
    simp [T, h]
  have hku : k ≠ u := by
    rcases huLeaf with hui | huj
    · intro h
      exact hki (h.trans hui)
    · intro h
      exact hkj (h.trans huj)
  exact ⟨hBX, hd1, k, hk, hki, hkj, hku, hkDeg, hkBad⟩

/-- Four-input pigeonhole, with no gate/wiring classification: when three
pairwise distinct primary indices are already named, two *distinct* indices
outside the first two must include the third. -/
private theorem fin4_two_outside_include_third
    {u w k a b : Nat}
    (hu : u < 4) (hw : w < 4) (hk : k < 4)
    (ha : a < 4) (hb : b < 4)
    (huw : u ≠ w) (huk : u ≠ k) (hwk : w ≠ k)
    (hab : a ≠ b)
    (hau : a ≠ u) (haw : a ≠ w)
    (hbu : b ≠ u) (hbw : b ≠ w) :
    a = k ∨ b = k := by
  apply Classical.byContradiction
  intro hn
  have hak : a ≠ k := by
    intro hak
    exact hn (Or.inl hak)
  have hbk : b ≠ k := by
    intro hbk
    exact hn (Or.inr hbk)
  omega

/-- Given the *actual* two readers `root,s` of `u` and the degree-one
other root leaf `w`, if `s` is not gate zero then gate zero's two raw inputs
are precisely the external named input `k` and the remaining fourth input.
This does NOT assert that `s = 0`, and does not classify any later consumer. -/
theorem positive_root_xor_second_reader_nonzero_gate0_reads_named_external
    (c : Circuit) (hcan : Canonical40 c)
    {root u w s k : Nat}
    (hroot : root + 1 < c.length)
    (hrootPos : 0 < root)
    (hs : s < c.length) (hsNeRoot : s ≠ root)
    (hsNeZero : s ≠ 0)
    (hu : u < 4) (hw : w < 4) (hk : k < 4)
    (huw : u ≠ w) (huk : u ≠ k) (hwk : w ≠ k)
    (huDeg : inpOutDeg c u = 2)
    (hwDeg : inpOutDeg c w = 1)
    (hrootReadU :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp u)
    (hrootReadW :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp w ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp w)
    (hsReadU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u) :
    ∃ v : Nat,
      v < 4 ∧ v ≠ u ∧ v ≠ w ∧ v ≠ k ∧
      (((c.getD 0 GATE_DEFAULT).lhs = Wire.inp k ∧
        (c.getD 0 GATE_DEFAULT).rhs = Wire.inp v) ∨
       ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp v ∧
        (c.getD 0 GATE_DEFAULT).rhs = Wire.inp k)) := by
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨a, b, ha, hb, hab, h0L, h0R⟩ :=
    L4R4TwoInputGate.gate_zero_reads_two_inputs
      c hcan.1.1 hred (by omega)
  have hzeroNotU :
      ¬ ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp u ∨
         (c.getD 0 GATE_DEFAULT).rhs = Wire.inp u) := by
    intro h0ReadU
    have hr :=
      degree_two_readers_exhausted
        c u root s 0 huDeg (by omega)
        (R1Star.refsInpB_true_of_reads _ _ hrootReadU)
        hs hsNeRoot.symm
        (R1Star.refsInpB_true_of_reads _ _ hsReadU)
        (by omega)
        (R1Star.refsInpB_true_of_reads _ _ h0ReadU)
    rcases hr with h0root | h0s
    · omega
    · exact hsNeZero h0s.symm
  have hzeroNotW :
      ¬ ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp w ∨
         (c.getD 0 GATE_DEFAULT).rhs = Wire.inp w) := by
    intro h0ReadW
    have hzeroRoot : (0 : Nat) = root :=
      R1Star.inp_reader_unique_of_outDeg_one
        c w 0 root hwDeg (by omega) (by omega)
        h0ReadW hrootReadW
    omega
  have hau : a ≠ u := by
    intro h
    exact hzeroNotU (Or.inl (by simpa [h] using h0L))
  have hbu : b ≠ u := by
    intro h
    exact hzeroNotU (Or.inr (by simpa [h] using h0R))
  have haw : a ≠ w := by
    intro h
    exact hzeroNotW (Or.inl (by simpa [h] using h0L))
  have hbw : b ≠ w := by
    intro h
    exact hzeroNotW (Or.inr (by simpa [h] using h0R))
  have hak : a = k ∨ b = k :=
    fin4_two_outside_include_third
      hu hw hk ha hb huw huk hwk hab hau haw hbu hbw
  rcases hak with haK | hbK
  · have hbNeK : b ≠ k := by
      intro hbk
      exact hab (haK.trans hbk.symm)
    refine ⟨b, hb, hbu, hbw, hbNeK, Or.inl ⟨?_, h0R⟩⟩
    simpa [haK] using h0L
  · have haNeK : a ≠ k := by
      intro hak'
      exact hab (hak'.trans hbK.symm)
    refine ⟨a, ha, hau, haw, haNeK, Or.inr ⟨h0L, ?_⟩⟩
    simpa [hbK] using h0R

/-- Specialize the gate-zero result to the *named* external degree-one bad
input obtained from the retained two-leaf root. This is a disjunction: it
does not silently infer that the actual second reader is gate zero. -/
theorem positive_root_xor_second_reader_BX_one_gate0_bad_input_dichotomy
    (c : Circuit) (hcan : Canonical40 c)
    {root i j u s : Nat} {bias sBias : Bool}
    (hroot : root + 1 < c.length)
    (hrootPos : 0 < root)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hfirst : ∀ k : Nat, ∀ a : Bool, k < root →
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
      gateOutDeg c k = 1)
    (hij : i ≠ j)
    (hi : i < 4) (hj : j < 4)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = Wire.inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = Wire.inp j)
    (hu : u < 4) (huLeaf : u = i ∨ u = j)
    (huDeg : inpOutDeg c u = 2)
    (hs : s < c.length) (hsNeRoot : s ≠ root)
    (hsReadsU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u)
    (hsFn : (c.getD s GATE_DEFAULT).fn = GateFn.xorLike sBias) :
    (s = 0 ∧ gateOutDeg c s = 1) ∨
    (∃ k v : Nat, s ≠ 0 ∧
      k < 4 ∧ k ≠ i ∧ k ≠ j ∧ k ≠ u ∧
      inpOutDeg c k = 1 ∧
      Nonempty (R1Star.BadWitness c k) ∧
      v < 4 ∧ v ≠ i ∧ v ≠ j ∧ v ≠ k ∧
      (((c.getD 0 GATE_DEFAULT).lhs = Wire.inp k ∧
        (c.getD 0 GATE_DEFAULT).rhs = Wire.inp v) ∨
       ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp v ∧
        (c.getD 0 GATE_DEFAULT).rhs = Wire.inp k))) := by
  by_cases hsZero : s = 0
  · exact Or.inl ⟨hsZero, hfirst s sBias (by omega) hsFn⟩
  right
  obtain ⟨_hBX, _hd1, k, hk, hki, hkj, hku, hkDeg, hkBad⟩ :=
    positive_root_xor_second_reader_BX_one_has_named_outside_bad_input
      c hcan hroot hrootPos hrootFn hrootDeg hfirst
      hij hi hj hrootL hrootR hu huLeaf huDeg
      hs hsNeRoot hsReadsU hsFn
  have hrootReadsU :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp u := by
    rcases huLeaf with hui | huj
    · exact Or.inl (by simpa [hui] using hrootL)
    · exact Or.inr (by simpa [huj] using hrootR)
  have huk : u ≠ k := by
    intro h
    exact hku h.symm
  have hprofile :=
    positive_root_xor_second_reader_other_leaf_degree_one
      c hcan hroot hrootFn hrootDeg hi hj hij
      hrootL hrootR huLeaf huDeg
  rcases hprofile with ⟨hui, hjDeg⟩ | ⟨huj, hiDeg⟩
  · have hujNe : u ≠ j := by
      intro h
      exact hij (hui.symm.trans h)
    have hjk : j ≠ k := by
      intro h
      exact hkj h.symm
    obtain ⟨v, hv, hvu, hvj, hvk, h0Shape⟩ :=
      positive_root_xor_second_reader_nonzero_gate0_reads_named_external
        c hcan hroot hrootPos hs hsNeRoot hsZero
        hu hj hk hujNe huk hjk huDeg hjDeg
        hrootReadsU (Or.inr hrootR) hsReadsU
    have hvi : v ≠ i := by
      intro h
      exact hvu (h.trans hui.symm)
    exact ⟨k, v, hsZero, hk, hki, hkj, hku, hkDeg, hkBad,
      hv, hvi, hvj, hvk, h0Shape⟩
  · have huiNe : u ≠ i := by
      intro h
      exact hij (h.symm.trans huj)
    have hik : i ≠ k := by
      intro h
      exact hki h.symm
    obtain ⟨v, hv, hvu, hvi, hvk, h0Shape⟩ :=
      positive_root_xor_second_reader_nonzero_gate0_reads_named_external
        c hcan hroot hrootPos hs hsNeRoot hsZero
        hu hi hk huiNe huk hik huDeg hiDeg
        hrootReadsU (Or.inl hrootL) hsReadsU
    have hvj : v ≠ j := by
      intro h
      exact hvu (h.trans huj.symm)
    exact ⟨k, v, hsZero, hk, hki, hkj, hku, hkDeg, hkBad,
      hv, hvi, hvj, hvk, h0Shape⟩

/-- On a cofactor where the three inputs other than `k` are all equal, a
`BadWitness` blocker cannot take its recorded blocking value.  Otherwise the
blocker guard would make the circuit output insensitive to `k`, while MOD40
changes under that flip on both uniform cofactors. -/
theorem bad_witness_blocker_avoids_uniform_cofactors
    (c : Circuit) (hcan : Canonical40 c)
    {k : Nat} (hk : k < 4)
    (B : R1Star.BadWitness c k) (t : Bool) :
    R1Star.computedWire c
        (L4R4ThreeLeafMixedProgress.oneAgainst4 k false t)
        B.blocker ≠ B.blockValue := by
  intro hblock
  let x := L4R4ThreeLeafMixedProgress.oneAgainst4 k false t
  let y : Nat → Bool := fun q => if q = k then !x q else x q
  have hy : y = L4R4ThreeLeafMixedProgress.oneAgainst4 k true t := by
    funext q
    by_cases hq : q = k
    · subst q
      simp [y, x, L4R4ThreeLeafMixedProgress.oneAgainst4]
    · simp [y, x, L4R4ThreeLeafMixedProgress.oneAgainst4, hq]
  have hagree : ∀ q : Nat, q ≠ k → x q = y q := by
    intro q hq
    simp [y, hq]
  have hwf : WF c := by
    simpa [WF] using hcan.1.1
  have hblockY : R1Star.computedWire c y B.blocker = B.blockValue := by
    calc
      R1Star.computedWire c y B.blocker =
          R1Star.computedWire c x B.blocker :=
        (CircuitTwoBadBridge.computedWire_blocker_independent
          c hwf B x y hagree).symm
      _ = B.blockValue := hblock
  have hout : circuitOutput c x = circuitOutput c y :=
    CircuitTwoBadBridge.blocker_guards_output
      c hwf B x y hagree hblock hblockY
  have hmod :
      MOD 3 0 4 x = MOD 3 0 4 y := by
    calc
      MOD 3 0 4 x = circuitOutput c x := (hcan.1.2.1 x).symm
      _ = circuitOutput c y := hout
      _ = MOD 3 0 4 y := hcan.1.2.1 y
  rw [hy] at hmod
  exact
    L4R4ThreeLeafMixedProgress.MOD40_oneAgainst_flip
      k hk t hmod

/-- A bad-witness blocker cannot take its blocking value on any cofactor
where flipping its degree-one input changes MOD40. -/
theorem bad_witness_blocker_avoids_MOD_sensitive_flip
    (c : Circuit) (hcan : Canonical40 c)
    {k : Nat} (_hk : k < 4)
    (B : R1Star.BadWitness c k)
    (x y : Nat → Bool)
    (hagree : ∀ q : Nat, q ≠ k → x q = y q)
    (hblock : R1Star.computedWire c x B.blocker = B.blockValue)
    (hmod : MOD 3 0 4 x ≠ MOD 3 0 4 y) :
    R1Star.computedWire c x B.blocker ≠ B.blockValue := by
  intro heq
  have hwf : WF c := by simpa [WF] using hcan.1.1
  have hblockY : R1Star.computedWire c y B.blocker = B.blockValue := by
    calc
      R1Star.computedWire c y B.blocker =
          R1Star.computedWire c x B.blocker :=
        (CircuitTwoBadBridge.computedWire_blocker_independent
          c hwf B x y hagree).symm
      _ = B.blockValue := hblock
  have hout := CircuitTwoBadBridge.blocker_guards_output
    c hwf B x y hagree hblock hblockY
  exact hmod (by
    calc
      MOD 3 0 4 x = circuitOutput c x := (hcan.1.2.1 x).symm
      _ = circuitOutput c y := hout
      _ = MOD 3 0 4 y := hcan.1.2.1 y)

/-- In a canonical MOD40 circuit, the blocker in a degree-one bad witness
must be an earlier gate.  Primary inputs are ruled out by the uniform
cofactor lemma; constants are ruled out by `blocker_attains`. -/
theorem bad_witness_blocker_is_earlier_gate
    (c : Circuit) (hcan : Canonical40 c)
    {k : Nat} (hk : k < 4)
    (B : R1Star.BadWitness c k) :
    ∃ g : Nat,
      B.blocker = Wire.gate g ∧
      g < B.first ∧
      ¬ R1Star.SynDepends c k (Wire.gate g) := by
  cases hwire : B.blocker with
  | gate g =>
      have hwf : WF c := by
        simpa [WF] using hcan.1.1
      have hlocal :=
        L4R3ReplaceGateAt.WFFrom_getD_local
          0 c hwf B.first B.first_lt
      have hgateRef : wireRefOk B.first (Wire.gate g) := by
        rcases B.blocker_operand with h | h
        · have hright := hlocal.2
          rw [h.2, hwire] at hright
          simpa [Nat.zero_add] using hright
        · have hleft := hlocal.1
          rw [h.2, hwire] at hleft
          simpa [Nat.zero_add] using hleft
      have hg : g < B.first := by
        simpa [wireRefOk] using hgateRef
      have hnotdep : ¬ R1Star.SynDepends c k (Wire.gate g) := by
        intro hdep
        apply B.blocker_no_self
        rw [hwire]
        exact hdep
      exact ⟨g, rfl, hg, hnotdep⟩
  | inp j =>
      by_cases hjk : j = k
      · subst j
        exfalso
        apply B.blocker_no_self
        rw [hwire]
        exact R1Star.SynDepends.inp
      · have hblock :
            R1Star.computedWire c
                (L4R4ThreeLeafMixedProgress.oneAgainst4
                  k false B.blockValue)
                B.blocker = B.blockValue := by
          simp [hwire, R1Star.computedWire, getWire,
            L4R4ThreeLeafMixedProgress.oneAgainst4, hjk]
        exact False.elim
          (bad_witness_blocker_avoids_uniform_cofactors
            c hcan hk B B.blockValue hblock)
  | const b =>
      obtain ⟨x, hx⟩ := B.blocker_attains
      have hb : b = B.blockValue := by
        simpa [hwire, R1Star.computedWire, getWire] using hx
      have hblock :
          R1Star.computedWire c
              (L4R4ThreeLeafMixedProgress.oneAgainst4
                k false b)
              B.blocker = B.blockValue := by
        simpa [hwire, R1Star.computedWire, getWire] using hb
      exact False.elim
        (bad_witness_blocker_avoids_uniform_cofactors
          c hcan hk B b hblock)

private def xorFlipFour (x : Nat → Bool) : Nat → Bool :=
  fun k => if k < 4 then !x k else x k

private theorem xorFlipFour_raw (x : Nat → Bool) {k : Nat} (hk : k < 4) :
    xorFlipFour x k = !(x k) := by
  simp [xorFlipFour, hk]

private theorem getWire_xorFlipFour_eq_of_no_primary
    (x : Nat → Bool) (prior : List Bool) (z : Wire)
    (h : ∀ k : Nat, k < 4 → z ≠ Wire.inp k) :
    getWire x prior z = getWire (xorFlipFour x) prior z := by
  cases z with
  | inp k =>
      by_cases hk : k < 4
      · exact False.elim ((h k hk) rfl)
      · simp [getWire, xorFlipFour, hk]
  | gate k => rfl
  | const b => rfl

private theorem xor_raw_gate_flip_four_invariant
    (c : Circuit) (x : Nat → Bool) (prior : List Bool)
    {q a b : Nat} {bias : Bool}
    (ha : a < 4) (hb : b < 4)
    (hfn : (c.getD q GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hL : (c.getD q GATE_DEFAULT).lhs = Wire.inp a)
    (hR : (c.getD q GATE_DEFAULT).rhs = Wire.inp b) :
    evalGate (c.getD q GATE_DEFAULT).fn
        (getWire x prior (c.getD q GATE_DEFAULT).lhs)
        (getWire x prior (c.getD q GATE_DEFAULT).rhs) =
    evalGate (c.getD q GATE_DEFAULT).fn
        (getWire (xorFlipFour x) prior (c.getD q GATE_DEFAULT).lhs)
        (getWire (xorFlipFour x) prior (c.getD q GATE_DEFAULT).rhs) := by
  simpa only [hfn, hL, hR, getWire, xorFlipFour_raw x ha,
    xorFlipFour_raw x hb] using
      (xorLike_both_operands_complement (bias) (x a) (x b)).symm

private theorem xor_raw_gate_flip_four_invariant_of_shape
    (c : Circuit) (x : Nat → Bool) (prior : List Bool)
    {q a b : Nat} {bias : Bool}
    (ha : a < 4) (hb : b < 4)
    (hfn : (c.getD q GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hshape :
      ((c.getD q GATE_DEFAULT).lhs = Wire.inp a ∧
       (c.getD q GATE_DEFAULT).rhs = Wire.inp b) ∨
      ((c.getD q GATE_DEFAULT).lhs = Wire.inp b ∧
       (c.getD q GATE_DEFAULT).rhs = Wire.inp a)) :
    evalGate (c.getD q GATE_DEFAULT).fn
        (getWire x prior (c.getD q GATE_DEFAULT).lhs)
        (getWire x prior (c.getD q GATE_DEFAULT).rhs) =
    evalGate (c.getD q GATE_DEFAULT).fn
        (getWire (xorFlipFour x) prior (c.getD q GATE_DEFAULT).lhs)
        (getWire (xorFlipFour x) prior (c.getD q GATE_DEFAULT).rhs) := by
  rcases hshape with h | h
  · exact xor_raw_gate_flip_four_invariant c x prior ha hb hfn h.1 h.2
  · exact xor_raw_gate_flip_four_invariant c x prior hb ha hfn h.1 h.2

/-- Three named XOR gates that exhaust all direct readers of four primary
inputs are invariant under complementing all four inputs.  MOD 3 0 4 is not. -/
theorem MOD40_three_raw_xor_gate_cut_impossible
    (c : Circuit)
    (hcomp : ∀ x : Nat → Bool, circuitOutput c x = MOD 3 0 4 x)
    {root s z : Nat}
    (_hroot : root < c.length) (_hs : s < c.length) (_hz : z < c.length)
    {rootBias sBias zBias : Bool}
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike rootBias)
    (hsFn : (c.getD s GATE_DEFAULT).fn = GateFn.xorLike sBias)
    (hzFn : (c.getD z GATE_DEFAULT).fn = GateFn.xorLike zBias)
    {ru rv su sv zu zv : Nat}
    (hru : ru < 4) (hrv : rv < 4) (hsu : su < 4) (hsv : sv < 4)
    (hzu : zu < 4) (hzv : zv < 4)
    (hrootShape :
      ((c.getD root GATE_DEFAULT).lhs = Wire.inp ru ∧
       (c.getD root GATE_DEFAULT).rhs = Wire.inp rv) ∨
      ((c.getD root GATE_DEFAULT).lhs = Wire.inp rv ∧
       (c.getD root GATE_DEFAULT).rhs = Wire.inp ru))
    (hsShape :
      ((c.getD s GATE_DEFAULT).lhs = Wire.inp su ∧
       (c.getD s GATE_DEFAULT).rhs = Wire.inp sv) ∨
      ((c.getD s GATE_DEFAULT).lhs = Wire.inp sv ∧
       (c.getD s GATE_DEFAULT).rhs = Wire.inp su))
    (hzShape :
      ((c.getD z GATE_DEFAULT).lhs = Wire.inp zu ∧
       (c.getD z GATE_DEFAULT).rhs = Wire.inp zv) ∨
      ((c.getD z GATE_DEFAULT).lhs = Wire.inp zv ∧
       (c.getD z GATE_DEFAULT).rhs = Wire.inp zu))
    (hcut : ∀ q : Nat, q < c.length → q ≠ root → q ≠ s → q ≠ z →
       ∀ k : Nat, k < 4 →
         (c.getD q GATE_DEFAULT).lhs ≠ Wire.inp k ∧
         (c.getD q GATE_DEFAULT).rhs ≠ Wire.inp k) : False := by
  let x : Nat → Bool := fun _ => false
  let y := xorFlipFour x
  have hgate : ∀ gd : GateDef, gd ∈ c → ∀ prior : List Bool,
      evalGate gd.fn (getWire x prior gd.lhs)
          (getWire x prior gd.rhs) =
      evalGate gd.fn (getWire y prior gd.lhs)
          (getWire y prior gd.rhs) := by
    intro gd hmem prior
    obtain ⟨q, hq, hget⟩ := List.mem_iff_getElem.mp hmem
    have hqDef : c.getD q GATE_DEFAULT = gd := by
      rw [getD_eq_get c q hq]
      exact hget
    by_cases hqr : q = root
    · subst q
      calc
        evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) =
            evalGate (c.getD root GATE_DEFAULT).fn
              (getWire x prior (c.getD root GATE_DEFAULT).lhs)
              (getWire x prior (c.getD root GATE_DEFAULT).rhs) := by rw [← hqDef]
        _ = evalGate (c.getD root GATE_DEFAULT).fn
              (getWire y prior (c.getD root GATE_DEFAULT).lhs)
              (getWire y prior (c.getD root GATE_DEFAULT).rhs) :=
            xor_raw_gate_flip_four_invariant_of_shape c x prior hru hrv
              hrootFn hrootShape
        _ = evalGate gd.fn (getWire y prior gd.lhs) (getWire y prior gd.rhs) := by rw [← hqDef]
    · by_cases hqs : q = s
      · subst q
        calc
          evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) =
              evalGate (c.getD s GATE_DEFAULT).fn
                (getWire x prior (c.getD s GATE_DEFAULT).lhs)
                (getWire x prior (c.getD s GATE_DEFAULT).rhs) := by rw [← hqDef]
          _ = evalGate (c.getD s GATE_DEFAULT).fn
                (getWire y prior (c.getD s GATE_DEFAULT).lhs)
                (getWire y prior (c.getD s GATE_DEFAULT).rhs) :=
              xor_raw_gate_flip_four_invariant_of_shape c x prior hsu hsv hsFn hsShape
          _ = evalGate gd.fn (getWire y prior gd.lhs) (getWire y prior gd.rhs) := by rw [← hqDef]
      · by_cases hqz : q = z
        · subst q
          calc
            evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) =
                evalGate (c.getD z GATE_DEFAULT).fn
                  (getWire x prior (c.getD z GATE_DEFAULT).lhs)
                  (getWire x prior (c.getD z GATE_DEFAULT).rhs) := by rw [← hqDef]
            _ = evalGate (c.getD z GATE_DEFAULT).fn
                  (getWire y prior (c.getD z GATE_DEFAULT).lhs)
                  (getWire y prior (c.getD z GATE_DEFAULT).rhs) :=
                xor_raw_gate_flip_four_invariant_of_shape c x prior hzu hzv hzFn hzShape
            _ = evalGate gd.fn (getWire y prior gd.lhs) (getWire y prior gd.rhs) := by rw [← hqDef]
        · have hcutL : ∀ k : Nat, k < 4 → gd.lhs ≠ Wire.inp k := by
            intro k hk h
            have hc : (c.getD q GATE_DEFAULT).lhs = Wire.inp k := by
              simpa only [hqDef] using h
            exact (hcut q hq hqr hqs hqz k hk).1 hc
          have hcutR : ∀ k : Nat, k < 4 → gd.rhs ≠ Wire.inp k := by
            intro k hk h
            have hc : (c.getD q GATE_DEFAULT).rhs = Wire.inp k := by
              simpa only [hqDef] using h
            exact (hcut q hq hqr hqs hqz k hk).2 hc
          have hL := getWire_xorFlipFour_eq_of_no_primary x prior gd.lhs hcutL
          have hR := getWire_xorFlipFour_eq_of_no_primary x prior gd.rhs hcutR
          rw [hL, hR]
  have houtput : circuitOutput c x = circuitOutput c y :=
    circuitOutput_eq_of_gatewise c x y hgate
  have hmod : MOD 3 0 4 x = MOD 3 0 4 y := by
    calc
      MOD 3 0 4 x = circuitOutput c x := (hcomp x).symm
      _ = circuitOutput c y := houtput
      _ = MOD 3 0 4 y := hcomp y
  have hxCount : popcountBelow 4 x = 0 := by
    rw [L4R9PortLower.popcountBelow4]
    simp [x]
  have hx : MOD 3 0 4 x = true := by simp [MOD, hxCount]
  have hyCount : popcountBelow 4 y = 4 := by
    rw [L4R9PortLower.popcountBelow4]
    simp [y, x, xorFlipFour]
  have hy : MOD 3 0 4 y = false := by simp [MOD, hyCount]
  rw [hx, hy] at hmod
  cases hmod

theorem xor_four_primary_exhausted_by_three_gates
    (c : Circuit)
    {root s z u v w k : Nat}
    (hroot : root < c.length) (hs : s < c.length) (hz : z < c.length)
    (hrs : root ≠ s) (_hrz : root ≠ z) (hsz : s ≠ z)
    (hu : u < 4) (hv : v < 4) (hw : w < 4) (hk : k < 4)
    (huv : u ≠ v) (huw : u ≠ w) (huk : u ≠ k)
    (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k)
    (hdu : inpOutDeg c u = 2) (hdv : inpOutDeg c v = 2)
    (hdw : inpOutDeg c w = 1) (hdk : inpOutDeg c k = 1)
    (hrootU :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp u)
    (hsU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u)
    (hsV :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp v ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp v)
    (hzV :
      (c.getD z GATE_DEFAULT).lhs = Wire.inp v ∨
      (c.getD z GATE_DEFAULT).rhs = Wire.inp v)
    (hrootW :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp w ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp w)
    (hzK :
      (c.getD z GATE_DEFAULT).lhs = Wire.inp k ∨
      (c.getD z GATE_DEFAULT).rhs = Wire.inp k) :
    ∀ q : Nat, q < c.length → q ≠ root → q ≠ s → q ≠ z →
      ∀ a : Nat, a < 4 →
        (c.getD q GATE_DEFAULT).lhs ≠ Wire.inp a ∧
        (c.getD q GATE_DEFAULT).rhs ≠ Wire.inp a := by
  have hrootUB := R1Star.refsInpB_true_of_reads _ _ hrootU
  have hsUB := R1Star.refsInpB_true_of_reads _ _ hsU
  have hsVB := R1Star.refsInpB_true_of_reads _ _ hsV
  have hzVB := R1Star.refsInpB_true_of_reads _ _ hzV
  intro q hq hqRoot hqS hqZ a ha
  have hcases : a = u ∨ a = v ∨ a = w ∨ a = k := by omega
  have noRead :
      ¬ ((c.getD q GATE_DEFAULT).lhs = Wire.inp a ∨
         (c.getD q GATE_DEFAULT).rhs = Wire.inp a) := by
    intro hr
    rcases hcases with hau | hav | haw | hak
    · have hrU :
          (c.getD q GATE_DEFAULT).lhs = Wire.inp u ∨
          (c.getD q GATE_DEFAULT).rhs = Wire.inp u := by simpa [hau] using hr
      have hthird := degree_two_readers_exhausted
        c u root s q hdu hroot hrootUB hs hrs hsUB hq
        (R1Star.refsInpB_true_of_reads _ _ hrU)
      rcases hthird with hqr | hqs
      · exact hqRoot hqr
      · exact hqS hqs
    · have hrV :
          (c.getD q GATE_DEFAULT).lhs = Wire.inp v ∨
          (c.getD q GATE_DEFAULT).rhs = Wire.inp v := by simpa [hav] using hr
      have hthird := degree_two_readers_exhausted
        c v s z q hdv hs hsVB hz hsz hzVB hq
        (R1Star.refsInpB_true_of_reads _ _ hrV)
      rcases hthird with hqs | hqz
      · exact hqS hqs
      · exact hqZ hqz
    · have hrW :
          (c.getD q GATE_DEFAULT).lhs = Wire.inp w ∨
          (c.getD q GATE_DEFAULT).rhs = Wire.inp w := by simpa [haw] using hr
      have hqr : root = q :=
        R1Star.inp_reader_unique_of_outDeg_one
          c w root q hdw hroot hq hrootW hrW
      exact hqRoot hqr.symm
    · have hrK :
          (c.getD q GATE_DEFAULT).lhs = Wire.inp k ∨
          (c.getD q GATE_DEFAULT).rhs = Wire.inp k := by simpa [hak] using hr
      have hqz : z = q :=
        R1Star.inp_reader_unique_of_outDeg_one
          c k z q hdk hz hq hzK hrK
      exact hqZ hqz.symm
  constructor
  · intro h
    exact noRead (Or.inl h)
  · intro h
    exact noRead (Or.inr h)

private theorem xor_gate_zero_of_noInputAND_and_two_raw
    (c : Circuit) (hnoAnd : NoInputAND c)
    {k v : Nat} (hzero : 0 < c.length)
    (hshape :
      ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp k ∧
       (c.getD 0 GATE_DEFAULT).rhs = Wire.inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = Wire.inp k)) :
    ∃ bias : Bool,
      (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike bias := by
  cases hfn : (c.getD 0 GATE_DEFAULT).fn with
  | xorLike bias => exact ⟨bias, rfl⟩
  | andLike a b cc =>
      have hno :=
        L4R4ConeANDSemanticEscape.no_input_and_at c hnoAnd 0 hzero
      have hbad : isInputANDGateB (c.getD 0 GATE_DEFAULT) = true := by
        unfold isInputANDGateB
        rw [hfn]
        rcases hshape with h | h
        · rw [h.1, h.2]
        · rw [h.1, h.2]
      rw [hbad] at hno
      cases hno

/-- In the `BX=1`, nonzero-reader branch, a direct raw input as the reader's
other source would complete the four-input cut and contradict MOD. -/
private theorem nonzero_xor_reader_named_other_source_is_gate
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c)
    {root s u w k v : Nat} {rootBias sBias : Bool}
    (hroot : root + 1 < c.length) (hrootPos : 0 < root)
    (hs : s < c.length) (hsNeRoot : s ≠ root) (hsNeZero : s ≠ 0)
    (hu : u < 4) (hw : w < 4) (hk : k < 4) (hv : v < 4)
    (huw : u ≠ w) (huk : u ≠ k) (huv : u ≠ v)
    (hwk : w ≠ k) (hvw : v ≠ w) (hvk : v ≠ k)
    (huDeg : inpOutDeg c u = 2)
    (hwDeg : inpOutDeg c w = 1) (hkDeg : inpOutDeg c k = 1)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike rootBias)
    (hsFn : (c.getD s GATE_DEFAULT).fn = GateFn.xorLike sBias)
    (hrootShape :
      ((c.getD root GATE_DEFAULT).lhs = Wire.inp u ∧
       (c.getD root GATE_DEFAULT).rhs = Wire.inp w) ∨
      ((c.getD root GATE_DEFAULT).lhs = Wire.inp w ∧
       (c.getD root GATE_DEFAULT).rhs = Wire.inp u))
    (hsReadsU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u)
    (hzeroShape :
      ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp k ∧
       (c.getD 0 GATE_DEFAULT).rhs = Wire.inp v) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp v ∧
       (c.getD 0 GATE_DEFAULT).rhs = Wire.inp k)) :
    ∃ g : Nat, g < s ∧
      (((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∧
        (c.getD s GATE_DEFAULT).rhs = Wire.gate g) ∨
       ((c.getD s GATE_DEFAULT).rhs = Wire.inp u ∧
        (c.getD s GATE_DEFAULT).lhs = Wire.gate g)) := by
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  obtain ⟨hLsrc, hRsrc, hne⟩ :=
    L4FormulaUnrollBridge.graphReduced4_sources_valid_distinct
      c hcan.1.1 hred hs
  have hrootReadsW :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp w ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp w := by
    rcases hrootShape with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  have hzeroReadsK :
      (c.getD 0 GATE_DEFAULT).lhs = Wire.inp k ∨
      (c.getD 0 GATE_DEFAULT).rhs = Wire.inp k := by
    rcases hzeroShape with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have rawImpossible : ∀ r : Nat, r < 4 →
      (((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∧
        (c.getD s GATE_DEFAULT).rhs = Wire.inp r) ∨
       ((c.getD s GATE_DEFAULT).rhs = Wire.inp u ∧
        (c.getD s GATE_DEFAULT).lhs = Wire.inp r)) → False := by
    intro r hr hrShape
    have hru : r ≠ u := by
      intro heq
      apply hne
      rcases hrShape with h | h
      · calc
          (c.getD s GATE_DEFAULT).lhs = Wire.inp u := h.1
          _ = Wire.inp r := by rw [heq]
          _ = (c.getD s GATE_DEFAULT).rhs := h.2.symm
      · calc
          (c.getD s GATE_DEFAULT).lhs = Wire.inp r := h.2
          _ = Wire.inp u := by rw [heq]
          _ = (c.getD s GATE_DEFAULT).rhs := h.1.symm
    have hrw : r ≠ w := by
      intro heq
      have hread :
          (c.getD s GATE_DEFAULT).lhs = Wire.inp w ∨
          (c.getD s GATE_DEFAULT).rhs = Wire.inp w := by
        rcases hrShape with h | h
        · exact Or.inr (by simpa [heq] using h.2)
        · exact Or.inl (by simpa [heq] using h.2)
      have heqRoot : s = root :=
        R1Star.inp_reader_unique_of_outDeg_one
          c w s root hwDeg hs (by omega) hread hrootReadsW
      exact hsNeRoot heqRoot
    have hrk : r ≠ k := by
      intro heq
      have hread :
          (c.getD s GATE_DEFAULT).lhs = Wire.inp k ∨
          (c.getD s GATE_DEFAULT).rhs = Wire.inp k := by
        rcases hrShape with h | h
        · exact Or.inr (by simpa [heq] using h.2)
        · exact Or.inl (by simpa [heq] using h.2)
      have heqZero : s = 0 :=
        R1Star.inp_reader_unique_of_outDeg_one
          c k s 0 hkDeg hs (by omega) hread hzeroReadsK
      exact hsNeZero heqZero
    have hrv : r = v := by omega
    have hraw :
        ((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∧
          (c.getD s GATE_DEFAULT).rhs = Wire.inp v) ∨
        ((c.getD s GATE_DEFAULT).lhs = Wire.inp v ∧
          (c.getD s GATE_DEFAULT).rhs = Wire.inp u) := by
      rcases hrShape with h | h
      · exact Or.inl ⟨h.1, by simpa [hrv] using h.2⟩
      · exact Or.inr ⟨by simpa [hrv] using h.2, h.1⟩
    have hzeroReadsV :
        (c.getD 0 GATE_DEFAULT).lhs = Wire.inp v ∨
        (c.getD 0 GATE_DEFAULT).rhs = Wire.inp v := by
      rcases hzeroShape with h | h
      · exact Or.inr h.2
      · exact Or.inl h.1
    have hsReadsV :
        (c.getD s GATE_DEFAULT).lhs = Wire.inp v ∨
        (c.getD s GATE_DEFAULT).rhs = Wire.inp v := by
      rcases hraw with h | h
      · exact Or.inr h.2
      · exact Or.inl h.1
    have hm0 : 0 ∈ (List.range c.length).filter
        (fun q => refsInpB (c.getD q GATE_DEFAULT) v) := by
      apply List.mem_filter.2
      exact ⟨List.mem_range.2 (by omega),
        R1Star.refsInpB_true_of_reads _ _ hzeroReadsV⟩
    have hms : s ∈ (List.range c.length).filter
        (fun q => refsInpB (c.getD q GATE_DEFAULT) v) := by
      apply List.mem_filter.2
      exact ⟨List.mem_range.2 hs,
        R1Star.refsInpB_true_of_reads _ _ hsReadsV⟩
    have hvLower : 2 ≤ inpOutDeg c v := by
      unfold inpOutDeg
      exact L4R1Counting.list_length_ge_two_of_mem_ne hm0 hms
        (by intro h; exact hsNeZero h.symm)
    have hvUpper : inpOutDeg c v ≤ 2 :=
      L4SixGateActualSlack.canonical40_inputOutDeg_le_two c hcan hv
    have hvDeg : inpOutDeg c v = 2 := by omega
    have hrootReadsU :
        (c.getD root GATE_DEFAULT).lhs = Wire.inp u ∨
        (c.getD root GATE_DEFAULT).rhs = Wire.inp u := by
      rcases hrootShape with h | h
      · exact Or.inl h.1
      · exact Or.inr h.2
    have hsReadsU' :
        (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
        (c.getD s GATE_DEFAULT).rhs = Wire.inp u := hsReadsU
    have hcut := xor_four_primary_exhausted_by_three_gates
      c (by omega) hs (by omega)
      (by intro h; exact hsNeRoot h.symm) (by omega) hsNeZero
      hu hv hw hk huv huw huk hvw hvk hwk
      huDeg hvDeg hwDeg hkDeg hrootReadsU hsReadsU' hsReadsV
      hzeroReadsV hrootReadsW hzeroReadsK
    obtain ⟨zBias, hzFn⟩ :=
      xor_gate_zero_of_noInputAND_and_two_raw c hnoAnd (by omega) hzeroShape
    exact MOD40_three_raw_xor_gate_cut_impossible
      c hcan.1.2.1 (by omega) hs (by omega)
      hrootFn hsFn hzFn hu hw hu hv hk hv
      hrootShape hraw hzeroShape hcut
  rcases hsReadsU with hsuL | hsuR
  · rcases L4R4ConeANDSemanticEscape.source4Before_shape
        s _ hRsrc with ⟨r, hr, hrRaw⟩ | ⟨g, hg, hgGate⟩
    · exact False.elim (rawImpossible r hr (Or.inl ⟨hsuL, hrRaw⟩))
    · exact ⟨g, hg, Or.inl ⟨hsuL, hgGate⟩⟩
  · rcases L4R4ConeANDSemanticEscape.source4Before_shape
        s _ hLsrc with ⟨r, hr, hrRaw⟩ | ⟨g, hg, hgGate⟩
    · exact False.elim (rawImpossible r hr (Or.inr ⟨hsuR, hrRaw⟩))
    · exact ⟨g, hg, Or.inr ⟨hsuR, hgGate⟩⟩

theorem positive_root_xor_second_reader_nonzero_has_gate_source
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
        (c.getD s GATE_DEFAULT).lhs = Wire.gate g)) := by
  have hcase :=
    positive_root_xor_second_reader_BX_one_gate0_bad_input_dichotomy
      c hcan hroot hrootPos hrootFn hrootDeg hfirst
      hij hi hj hrootL hrootR hu huLeaf huDeg
      hs hsNeRoot hsReadsU hsFn
  rcases hcase with hzero | hexternal
  · exact False.elim (hsNeZero hzero.1)
  rcases hexternal with ⟨k, v, hsNeZero', hk, hki, hkj, hku,
      hkDeg, _hkBad, hv, hvi, hvj, hvk, hzeroShape⟩
  have _ : s ≠ 0 := hsNeZero'
  have huk : u ≠ k := by
    intro h
    exact hku h.symm
  have hprofile :=
    positive_root_xor_second_reader_other_leaf_degree_one
      c hcan hroot hrootFn hrootDeg hi hj hij
      hrootL hrootR huLeaf huDeg
  rcases hprofile with ⟨hui, hwDeg⟩ | ⟨huj, hwDeg⟩
  · have huw : u ≠ j := by
      intro h
      exact hij (hui.symm.trans h)
    have hwk : j ≠ k := by
      intro h
      exact hkj h.symm
    have huv : u ≠ v := by
      intro h
      exact hvi (h.symm.trans hui)
    have hvw : v ≠ j := hvj
    have hrootShape :
        ((c.getD root GATE_DEFAULT).lhs = Wire.inp u ∧
          (c.getD root GATE_DEFAULT).rhs = Wire.inp j) ∨
        ((c.getD root GATE_DEFAULT).lhs = Wire.inp j ∧
          (c.getD root GATE_DEFAULT).rhs = Wire.inp u) := by
      exact Or.inl ⟨by simpa [hui] using hrootL, hrootR⟩
    exact nonzero_xor_reader_named_other_source_is_gate
      c hcan hnoAnd hroot hrootPos hs hsNeRoot hsNeZero
      hu hj hk hv huw huk huv hwk hvw hvk
      huDeg hwDeg hkDeg hrootFn hsFn hrootShape hsReadsU hzeroShape
  · have huw : u ≠ i := by
      intro h
      exact hij (h.symm.trans huj)
    have hwk : i ≠ k := by
      intro h
      exact hki h.symm
    have huv : u ≠ v := by
      intro h
      exact hvj (h.symm.trans huj)
    have hvw : v ≠ i := hvi
    have hrootShape :
        ((c.getD root GATE_DEFAULT).lhs = Wire.inp u ∧
          (c.getD root GATE_DEFAULT).rhs = Wire.inp i) ∨
        ((c.getD root GATE_DEFAULT).lhs = Wire.inp i ∧
          (c.getD root GATE_DEFAULT).rhs = Wire.inp u) := by
      exact Or.inr ⟨hrootL, by simpa [huj] using hrootR⟩
    exact nonzero_xor_reader_named_other_source_is_gate
      c hcan hnoAnd hroot hrootPos hs hsNeRoot hsNeZero
      hu hi hk hv huw huk huv hwk hvw hvk
      huDeg hwDeg hkDeg hrootFn hsFn hrootShape hsReadsU hzeroShape

/-- A nonzero actual second XOR reader has only the retained root and gate
zero as possible direct-input consumers for three of the four inputs. Thus
an AND source can directly read only the fourth input. -/
theorem nonzero_xor_actual_and_source_raw_input_only_fourth
    (c : Circuit) (hcan : Canonical40 c)
    {root s g u w k v : Nat} {rb sb zb a b cc : Bool}
    (hroot : root < c.length) (hs : s < c.length)
    (_hrootPos : 0 < root)
    (hrootNeS : root ≠ s) (_hsNeZero : s ≠ 0) (hgs : g < s)
    (hu : u < 4) (hw : w < 4) (hk : k < 4) (hv : v < 4)
    (huw : u ≠ w) (huk : u ≠ k) (huv : u ≠ v)
    (hwk : w ≠ k) (hvw : v ≠ w) (hvk : v ≠ k)
    (huDeg : inpOutDeg c u = 2)
    (hwDeg : inpOutDeg c w = 1) (hkDeg : inpOutDeg c k = 1)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike rb)
    (_hsFn : (c.getD s GATE_DEFAULT).fn = GateFn.xorLike sb)
    (hzeroFn : (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike zb)
    (hgFn : (c.getD g GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hrootU :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp u)
    (hrootW :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp w ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp w)
    (hsU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u)
    (hzeroK :
      (c.getD 0 GATE_DEFAULT).lhs = Wire.inp k ∨
      (c.getD 0 GATE_DEFAULT).rhs = Wire.inp k) :
    gateOutDeg c g = 1 ∧
    ∀ t : Nat, t < 4 →
      ((c.getD g GATE_DEFAULT).lhs = Wire.inp t ∨
       (c.getD g GATE_DEFAULT).rhs = Wire.inp t) → t = v := by
  have hg : g < c.length := by omega
  have hgneS : g ≠ s := by omega
  have hgneRoot : g ≠ root := by
    intro h
    subst g
    rw [hrootFn] at hgFn
    cases hgFn
  have hgneZero : g ≠ 0 := by
    intro h
    subst g
    rw [hzeroFn] at hgFn
    cases hgFn
  have hrootUB : refsInpB (c.getD root GATE_DEFAULT) u = true :=
    R1Star.refsInpB_true_of_reads _ _ hrootU
  have hsUB : refsInpB (c.getD s GATE_DEFAULT) u = true :=
    R1Star.refsInpB_true_of_reads _ _ hsU
  refine ⟨L4SixGateActualSlack.canonical40_internal_and_outDeg_eq_one
      c hcan (by omega) hgFn, ?_⟩
  intro t ht hreadsT
  have hcases : t = u ∨ t = w ∨ t = k ∨ t = v := by omega
  rcases hcases with htu | htw | htk | htv
  · have hreadU :
        (c.getD g GATE_DEFAULT).lhs = Wire.inp u ∨
        (c.getD g GATE_DEFAULT).rhs = Wire.inp u := by
      simpa [htu] using hreadsT
    have hreadUB : refsInpB (c.getD g GATE_DEFAULT) u = true :=
      R1Star.refsInpB_true_of_reads _ _ hreadU
    have hthird := degree_two_readers_exhausted
      c u root s g huDeg hroot hrootUB hs hrootNeS hsUB hg hreadUB
    rcases hthird with hgr | hgs'
    · exact False.elim (hgneRoot hgr)
    · exact False.elim (hgneS hgs')
  · have hreadW :
        (c.getD g GATE_DEFAULT).lhs = Wire.inp w ∨
        (c.getD g GATE_DEFAULT).rhs = Wire.inp w := by
      simpa [htw] using hreadsT
    have heq := R1Star.inp_reader_unique_of_outDeg_one
      c w root g hwDeg hroot hg hrootW hreadW
    exact False.elim (hgneRoot heq.symm)
  · have hreadK :
        (c.getD g GATE_DEFAULT).lhs = Wire.inp k ∨
        (c.getD g GATE_DEFAULT).rhs = Wire.inp k := by
      simpa [htk] using hreadsT
    have heq := R1Star.inp_reader_unique_of_outDeg_one
      c k 0 g hkDeg (by omega) hg hzeroK hreadK
    exact False.elim (hgneZero heq.symm)
  · exact htv

end L4R4SecondReaderAND
