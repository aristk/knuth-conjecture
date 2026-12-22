import KnuthConjecture.Foundations.CircuitAffine
import KnuthConjecture.Foundations.CircuitShortenMany

set_option autoImplicit false
namespace L4InputANDNonlinearTools
open L4Canonical
open L4Parity
open L4R3ReplaceGateAt
open L4R3RestrictionBridge
open L4R4TwoInputBranchingXor
open L4R4ConeANDResidualClosed
open L4GraphReducedMinimal
open L4ActualGraphCounts
open R1Star
open CircuitAffine
open CircuitShortenMany

theorem degenAllX_dropCircuit4 (t : Nat) (c : Circuit) (q : Nat)
    (h : DegenAllX c q) : DegenAllX (dropCircuit4 t c) q := by
  rcases h with ⟨b, hb⟩ | ⟨z, s, hz, hzne, hval⟩
  · left
    refine ⟨b, fun x => ?_⟩
    rw [runCircuitAux_dropCircuit4]
    exact hb _
  · right
    refine ⟨dropWire4 t z, s, ?_, ?_, fun x => ?_⟩
    · intro k hk
      cases z with
      | inp m => simp [dropWire4] at hk
      | const b => simp [dropWire4] at hk
      | gate m =>
          simp only [dropWire4, Wire.gate.injEq] at hk
          subst hk
          exact hz m rfl
    · cases z with
      | inp m => simp [dropWire4]
      | const b => simp [dropWire4]
      | gate m => simpa [dropWire4] using hzne
    · rw [runCircuitAux_dropCircuit4, getWire_dropWire4]
      exact hval _

/-- Fixing an input to `0` in a six-gate `MOD 3 0 4` circuit cannot make four
positions degenerate. -/
theorem restrict_false_kill_le_three
    {c : Circuit} (hsix : SixGateCounterexample c) {t : Nat} (ht : t < 4)
    (S : List Nat) (hnd : S.Nodup)
    (hS : ∀ q ∈ S, q < c.length ∧ DegenAllX (fixInput t false c) q) :
    S.length ≤ 3 := by
  obtain ⟨hwf, hcomp, hlen⟩ := hsix
  obtain ⟨hnc, _⟩ := mod3_3_not_const_nor_proj 0 (by omega)
  have hnp := mod3_3_not_proj_any 0 (by omega)
  let R := restrictCircuit4 t false c
  obtain ⟨d, hwfD, hcompD, hlenD⟩ :=
    shorten_many hnc hnp c.length R S
      (WFFrom_restrictCircuit4 0 t false c hwf)
      (restrictCircuit4_false_computes_r0 c hcomp ht) hnd (by
        intro q hq
        obtain ⟨hqc, hqdeg⟩ := hS q hq
        exact ⟨hqc, by rw [restrictCircuit4_length]; exact hqc,
          degenAllX_dropCircuit4 t _ q hqdeg⟩)
  have hlow := L3StructuralLower.lower_r0_wf hwfD hcompD
  rw [restrictCircuit4_length] at hlenD
  omega

/-- Fixing an input to `1` cannot make three positions degenerate. -/
theorem restrict_true_kill_le_two
    {c : Circuit} (hsix : SixGateCounterexample c) {t : Nat} (ht : t < 4)
    (S : List Nat) (hnd : S.Nodup)
    (hS : ∀ q ∈ S, q < c.length ∧ DegenAllX (fixInput t true c) q) :
    S.length ≤ 2 := by
  obtain ⟨hwf, hcomp, hlen⟩ := hsix
  obtain ⟨hnc, _⟩ := mod3_3_not_const_nor_proj 2 (by omega)
  have hnp := mod3_3_not_proj_any 2 (by omega)
  let R := restrictCircuit4 t true c
  obtain ⟨d, hwfD, hcompD, hlenD⟩ :=
    shorten_many hnc hnp c.length R S
      (WFFrom_restrictCircuit4 0 t true c hwf)
      (restrictCircuit4_true_computes_r2 c hcomp ht) hnd (by
        intro q hq
        obtain ⟨hqc, hqdeg⟩ := hS q hq
        exact ⟨hqc, by rw [restrictCircuit4_length]; exact hqc,
          degenAllX_dropCircuit4 t _ q hqdeg⟩)
  have hlow := L3StructuralLower.lower_r2_wf hwfD hcompD
  rw [restrictCircuit4_length] at hlenD
  omega

/-- Merging `x_j := x_i` cannot make three positions degenerate. -/
theorem merge_kill_le_two
    {c : Circuit} (hsix : SixGateCounterexample c) {i j : Nat}
    (hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (S : List Nat) (hnd : S.Nodup)
    (hS : ∀ q ∈ S, q < c.length ∧ DegenAllX (mergeCircuit i j c) q) :
    S.length ≤ 2 := by
  obtain ⟨hwf, hcomp, hlen⟩ := hsix
  obtain ⟨d, hwfD, hcompD, hlenD⟩ :=
    shorten_many mod313_not_const mod313_not_proj c.length
      (mergeCircuit i j c) S (WFFrom_mergeCircuit i j c hwf)
      (mergeCircuit_computes i j hi hj hij c hcomp) hnd (by
        intro q hq
        obtain ⟨hqc, hqdeg⟩ := hS q hq
        exact ⟨hqc, by rw [mergeCircuit_length]; exact hqc, hqdeg⟩)
  have hlow := L3StructuralLower.lower_r1_wf hwfD hcompD
  rw [mergeCircuit_length] at hlenD
  omega

/-- The indices outside a pair `i ≠ j` below `4`. -/
theorem exists_other_two {i j : Nat} (hi : i < 4) (hj : j < 4) (hij : i ≠ j) :
    ∃ k l : Nat, k < 4 ∧ l < 4 ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l ∧
      ∀ x : Nat → Bool,
        popcountBelow 4 x = bn (x i) + bn (x j) + bn (x k) + bn (x l) := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hij
    | (refine ⟨2, 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x => ?_⟩ <;>
        (try rw [popcount_four]) <;> omega)
    | (refine ⟨1, 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x => ?_⟩ <;>
        (try rw [popcount_four]) <;> omega)
    | (refine ⟨1, 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x => ?_⟩ <;>
        (try rw [popcount_four]) <;> omega)
    | (refine ⟨0, 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x => ?_⟩ <;>
        (try rw [popcount_four]) <;> omega)
    | (refine ⟨0, 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x => ?_⟩ <;>
        (try rw [popcount_four]) <;> omega)
    | (refine ⟨0, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x => ?_⟩ <;>
        (try rw [popcount_four]) <;> omega)

/-- The point with coordinates `bi, bj, bk, bl` at `i, j, k, l` and `0`
elsewhere. -/
def pt4 (i j k l : Nat) (bi bj bk bl : Bool) : Nat → Bool :=
  fun m => if m = i then bi else if m = j then bj else if m = k then bk
    else if m = l then bl else false

theorem pt4_i {i j k l : Nat} (bi bj bk bl : Bool) : pt4 i j k l bi bj bk bl i = bi := by
  simp [pt4]

theorem pt4_j {i j k l : Nat} (hij : i ≠ j) (bi bj bk bl : Bool) : pt4 i j k l bi bj bk bl j = bj := by
  simp [pt4, Ne.symm hij]

theorem pt4_k {i j k l : Nat} (hik : i ≠ k) (hjk : j ≠ k) (bi bj bk bl : Bool) : pt4 i j k l bi bj bk bl k = bk := by
  simp [pt4, Ne.symm hik, Ne.symm hjk]

theorem pt4_l {i j k l : Nat} (hil : i ≠ l) (hjl : j ≠ l) (hkl : k ≠ l) (bi bj bk bl : Bool) : pt4 i j k l bi bj bk bl l = bl := by
  simp [pt4, Ne.symm hil, Ne.symm hjl, Ne.symm hkl]

theorem vxor_pt4 {i j k l : Nat} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (a b c d a' b' c' d' : Bool) :
    vxor (pt4 i j k l a b c d) (pt4 i j k l a' b' c' d') =
      pt4 i j k l (xor a a') (xor b b') (xor c c') (xor d d') := by
  funext m
  unfold vxor pt4
  by_cases h1 : m = i
  · simp [h1]
  · by_cases h2 : m = j
    · simp [h2, Ne.symm hij]
    · by_cases h3 : m = k
      · simp [h3, Ne.symm hik, Ne.symm hjk]
      · by_cases h4 : m = l
        · simp [h4, Ne.symm hil, Ne.symm hjl, Ne.symm hkl]
        · simp [h1, h2, h3, h4]

theorem zeroPt_eq_pt4 (i j k l : Nat) : zeroPt = pt4 i j k l false false false false := by
  funext m
  unfold zeroPt pt4
  simp only [ite_self]

/-- `MOD 3 0 4` at a four-coordinate point. -/
theorem MOD_pt4 {i j k l : Nat} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hpop : ∀ x : Nat → Bool,
      popcountBelow 4 x = bn (x i) + bn (x j) + bn (x k) + bn (x l))
    (bi bj bk bl : Bool) :
    MOD 3 0 4 (pt4 i j k l bi bj bk bl) =
      decide ((bn bi + bn bj + bn bk + bn bl) % 3 = 0) := by
  unfold MOD
  rw [hpop, pt4_i, pt4_j hij, pt4_k hik hjk, pt4_l hil hjl hkl]

/-- Every coordinate below `4` is one of `i, j, k, l`. -/
theorem restrict4_eq_pt4 {i j k l : Nat} (hi : i < 4) (hj : j < 4) (hk : k < 4)
    (hl : l < 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (x : Nat → Bool) :
    (fun m => if m < 4 then x m else false) = pt4 i j k l (x i) (x j) (x k) (x l) := by
  funext m
  unfold pt4
  by_cases h1 : m = i
  · subst h1; simp [hi]
  · by_cases h2 : m = j
    · subst h2; simp [hj, h1]
    · by_cases h3 : m = k
      · subst h3; simp [hk, h1, h2]
      · by_cases h4 : m = l
        · subst h4; simp [hl, h1, h2, h3]
        · have hm : ¬ m < 4 := by omega
          simp [hm, h1, h2, h3, h4]

/-- Two circuits with the same gates except at `p`, where `p` is read in `c`
only by `G`: every other gate agrees below `G`, and everywhere once `G`
agrees. -/
theorem values_agree_off (c c' : Circuit) (hwf : WFFrom 0 c) (hwf' : WFFrom 0 c')
    (hlen : c'.length = c.length) {p G : Nat}
    (hsame : ∀ q, q < c.length → q ≠ p →
      c'.getD q GATE_DEFAULT = c.getD q GATE_DEFAULT)
    (honly : ∀ q, q < c.length → q ≠ G →
      ¬ ((c.getD q GATE_DEFAULT).lhs = Wire.gate p ∨
        (c.getD q GATE_DEFAULT).rhs = Wire.gate p))
    (x : Nat → Bool) :
    ∀ q, q < c.length → q ≠ p →
      (q < G ∨ gateValue c x G = gateValue c' x G) →
      gateValue c x q = gateValue c' x q := by
  intro q
  induction q using Nat.strongRecOn with
  | _ q ih =>
      intro hq hqp hcond
      by_cases hqG : q = G
      · subst hqG
        rcases hcond with h | h
        · exact absurd h (Nat.lt_irrefl q)
        · exact h
      · have hq' : q < c'.length := by omega
        rw [gateValue_self c hwf hq x, gateValue_self c' hwf' hq' x, hsame q hq hqp]
        have hrefs := WFFrom_getD_local 0 c hwf q hq
        simp only [Nat.zero_add] at hrefs
        have hw : ∀ w : Wire,
            ((c.getD q GATE_DEFAULT).lhs = w ∨ (c.getD q GATE_DEFAULT).rhs = w) →
            wireRefOk q w →
            getWire x (runCircuitAux x [] c) w =
              getWire x (runCircuitAux x [] c') w := by
          intro w hread hok
          cases w with
          | inp t => rfl
          | const b => rfl
          | gate m =>
              have hmq : m < q := hok
              have hmp : m ≠ p := by
                intro h
                subst h
                exact honly q hq hqG hread
              have hcond' : m < G ∨ gateValue c x G = gateValue c' x G := by
                rcases hcond with h | h
                · exact Or.inl (by omega)
                · exact Or.inr h
              exact ih m hmq (by omega) hmp hcond'
        rw [hw _ (Or.inl rfl) hrefs.1, hw _ (Or.inr rfl) hrefs.2]

/-- Gates below `B` whose input operands all satisfy `A` agree on two
assignments that agree on `A`. -/
theorem values_agree_of_inputs (c : Circuit) (hwf : WFFrom 0 c) (B : Nat)
    (A : Nat → Prop)
    (hread : ∀ q, q < B → q < c.length → ∀ m,
      ((c.getD q GATE_DEFAULT).lhs = Wire.inp m ∨
        (c.getD q GATE_DEFAULT).rhs = Wire.inp m) → A m)
    (x y : Nat → Bool) (hxy : ∀ m, A m → x m = y m) :
    ∀ q, q < B → q < c.length → gateValue c x q = gateValue c y q := by
  intro q
  induction q using Nat.strongRecOn with
  | _ q ih =>
      intro hqB hq
      rw [gateValue_self c hwf hq x, gateValue_self c hwf hq y]
      have hrefs := WFFrom_getD_local 0 c hwf q hq
      simp only [Nat.zero_add] at hrefs
      have hw : ∀ w : Wire,
          ((c.getD q GATE_DEFAULT).lhs = w ∨ (c.getD q GATE_DEFAULT).rhs = w) →
          wireRefOk q w →
          getWire x (runCircuitAux x [] c) w =
            getWire y (runCircuitAux y [] c) w := by
        intro w hw hok
        cases w with
        | inp m => exact hxy m (hread q hqB hq m hw)
        | const b => rfl
        | gate m =>
            have hmq : m < q := hok
            exact ih m hmq (by omega) (by omega)
      rw [hw _ (Or.inl rfl) hrefs.1, hw _ (Or.inr rfl) hrefs.2]

/-- A gate whose two operands have constant values is constant. -/
theorem gate_const_of_operands_const (c : Circuit) (hwf : WFFrom 0 c) {q : Nat}
    (hq : q < c.length) (κ1 κ2 : Bool)
    (h1 : ∀ x, getWire x (runCircuitAux x [] c) (c.getD q GATE_DEFAULT).lhs = κ1)
    (h2 : ∀ x, getWire x (runCircuitAux x [] c) (c.getD q GATE_DEFAULT).rhs = κ2) :
    ∀ x, gateValue c x q = evalGate (c.getD q GATE_DEFAULT).fn κ1 κ2 := by
  intro x
  rw [gateValue_self c hwf hq x, h1 x, h2 x]

/-- One table gate reading inputs `i, j` and computing `φ`. -/
def pairGate (φ : Bool → Bool → Bool) (i j : Nat) : GateDef :=
  embedGate ⟨φ false false, φ false true, φ true false, φ true true,
    Wire.inp i, Wire.inp j⟩

theorem evalGate_pairGate (φ : Bool → Bool → Bool) (i j : Nat)
    (x : Nat → Bool) (P : List Bool) :
    evalGate (pairGate φ i j).fn
        (getWire x P (pairGate φ i j).lhs)
        (getWire x P (pairGate φ i j).rhs) = φ (x i) (x j) := by
  unfold pairGate embedGate
  simp only
  rw [getWire_keepWire, getWire_keepWire, evalGate_tableFn]
  show tableEval _ _ _ _ (x i) (x j) = φ (x i) (x j)
  cases x i <;> cases x j <;> rfl

/-- **A gate computing a function of two inputs cannot be the only reader
of an internal gate** in a length-minimal circuit: replacing it by one table
gate on the inputs leaves that internal gate unread. -/
theorem replace_by_input_pair_impossible
    {f : (Nat → Bool) → Bool} {c : Circuit}
    (hmin : LengthMinimalFor f c)
    {a G : Nat} (hG : G < c.length) (haInt : a + 1 < c.length)
    (honly : ∀ q : Nat, q < c.length →
      refsGateB (c.getD q GATE_DEFAULT) a = true → q = G)
    (i j : Nat) (φ : Bool → Bool → Bool)
    (hφ : ∀ x, gateValue c x G = φ (x i) (x j)) :
    False := by
  have hwf : WFFrom 0 c := hmin.wf
  let G' := pairGate φ i j
  have hkeep : ∀ (keep : Bool) (m : Nat), wireRefOk G (keepWire keep (Wire.inp m)) := by
    intro keep m
    unfold keepWire
    split <;> trivial
  have hnewL : wireRefOk G G'.lhs := hkeep _ i
  have hnewR : wireRefOk G G'.rhs := hkeep _ j
  have hlocal :
      ∀ x : Nat → Bool,
        evalGate G'.fn
            (computedWireFrom x [] c G'.lhs)
            (computedWireFrom x [] c G'.rhs) =
          evalGate (c.getD G GATE_DEFAULT).fn
            (computedWireFrom x [] c (c.getD G GATE_DEFAULT).lhs)
            (computedWireFrom x [] c (c.getD G GATE_DEFAULT).rhs) := by
    intro x
    have hG := runCircuitAux_getD_local x [] c (by simpa using hwf) hG
    simp only at hG
    rw [← hG]
    simp only [computedWireFrom, List.nil_append]
    rw [evalGate_pairGate]
    exact (hφ x).symm
  let c' := replaceGateAt G G' c
  have hwf' : WFFrom 0 c' :=
    WFFrom_replaceGateAt 0 c hwf G G' (by simpa using hnewL) (by simpa using hnewR)
  have hlen' : c'.length = c.length := replaceGateAt_length c G G'
  have hcomp' : ∀ x : Nat → Bool, circuitOutput c' x = f x := by
    intro x
    rw [circuitOutput_replaceGateAt c hwf G hG G' hnewL hnewR hlocal x]
    exact hmin.computes x
  have hmin' : LengthMinimalFor f c' :=
    lengthMinimalFor_of_same_length hmin hwf' hcomp' hlen'
  have hlive : 0 < gateOutDeg c' a :=
    gates_live_of_lengthMinimal hmin' a (by rw [hlen']; omega)
  have hdead : gateOutDeg c' a = 0 := by
    unfold gateOutDeg
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq hrefs
    have hqC : q < c.length := by
      rw [← hlen']
      exact List.mem_range.mp hq
    by_cases hqG : q = G
    · subst hqG
      rw [replaceGateAt_getD_self c hG G'] at hrefs
      unfold refsGateB at hrefs
      simp only [Bool.or_eq_true, beq_iff_eq] at hrefs
      rcases hrefs with h | h
      · exact keepWire_ne_gate (by simp) h
      · exact keepWire_ne_gate (by simp) h
    · rw [replaceGateAt_getD_of_ne c hG hqC hqG G'] at hrefs
      exact hqG (honly q hqC hrefs)
  omega

theorem input_reader_mem' (c : Circuit) {q i : Nat} (hq : q < c.length)
    (hread : (c.getD q GATE_DEFAULT).lhs = .inp i ∨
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

/-- An input of out-degree two has exactly the two named readers. -/
theorem reader_eq_of_deg_two (c : Circuit) {t q1 q2 q : Nat}
    (hdeg : inpOutDeg c t = 2)
    (h1 : q1 < c.length) (h2 : q2 < c.length) (hq : q < c.length) (h12 : q1 ≠ q2)
    (r1 : (c.getD q1 GATE_DEFAULT).lhs = .inp t ∨ (c.getD q1 GATE_DEFAULT).rhs = .inp t)
    (r2 : (c.getD q2 GATE_DEFAULT).lhs = .inp t ∨ (c.getD q2 GATE_DEFAULT).rhs = .inp t)
    (r : (c.getD q GATE_DEFAULT).lhs = .inp t ∨ (c.getD q GATE_DEFAULT).rhs = .inp t) :
    q = q1 ∨ q = q2 := by
  have m1 := input_reader_mem' c h1 r1
  have m2 := input_reader_mem' c h2 r2
  have m := input_reader_mem' c hq r
  have hlen : (L4FormulaUnrollBridge.readersOfWire c (.inp t)).length = 2 := by
    rw [L4FormulaUnrollBridge.readers_input_length_eq_outDeg, hdeg]
  generalize L4FormulaUnrollBridge.readersOfWire c (.inp t) = rs at m1 m2 m hlen
  by_cases eq : q = q1
  · exact Or.inl eq
  right
  have one : (rs.erase q1).length = 1 := by rw [List.length_erase_of_mem m1,hlen]
  have a := (List.mem_erase_of_ne (Ne.symm h12)).mpr m2
  have b := (List.mem_erase_of_ne eq).mpr m
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp one
  rw [hi, List.mem_singleton] at a b
  exact b.trans a.symm

end L4InputANDNonlinearTools
