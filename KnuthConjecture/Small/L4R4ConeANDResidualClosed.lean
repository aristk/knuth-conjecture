import KnuthConjecture.Small.L4R4ZeroRootClosed

set_option autoImplicit false
namespace L4R4ConeANDResidualClosed
open L4Canonical
open L4Parity
open L4R4PrimaryTree
open L4R4PrimaryExtraction
open L4R4PrimaryExtractionProgress
open L4GraphReducedMinimal
open L4R3ReplaceGateAt
open L4ActualGraphCounts
open L4FormulaUnrollBridge
open R1Star

theorem gateValue_self (c : Circuit) (hwf : WFFrom 0 c) {p : Nat}
    (hp : p < c.length) (x : Nat → Bool) :
    gateValue c x p =
      evalGate (c.getD p GATE_DEFAULT).fn
        (getWire x (runCircuitAux x [] c) (c.getD p GATE_DEFAULT).lhs)
        (getWire x (runCircuitAux x [] c) (c.getD p GATE_DEFAULT).rhs) := by
  have h := runCircuitAux_getD_local x [] c (by simpa using hwf) hp
  simpa [computedWireFrom, gateValue] using h

theorem wireRefOk_mono {m n : Nat} (hmn : m ≤ n) {w : Wire}
    (h : wireRefOk m w) : wireRefOk n w := by
  cases w with
  | inp i => trivial
  | const b => trivial
  | gate j =>
      show j < n
      have : j < m := h
      omega

/-- Select the value of one of `a`'s operands `{y, z}`. -/
def triSel (y w : Wire) (u v : Bool) : Bool :=
  if w = y then u else v

/-- The value of an operand `{gate a, y}` of `G`, as a function of the
values `u, v` of `y, z`. -/
def triOp (gA : GateDef) (a : Nat) (y w : Wire) (u v : Bool) : Bool :=
  if w = Wire.gate a then evalGate gA.fn (triSel y gA.lhs u v) (triSel y gA.rhs u v)
  else u

def triPhi (gA gG : GateDef) (a : Nat) (y : Wire) (u v : Bool) : Bool :=
  evalGate gG.fn (triOp gA a y gG.lhs u v) (triOp gA a y gG.rhs u v)

/-- One table gate reading `y, z` and computing `G`. -/
def triGate (gA gG : GateDef) (a : Nat) (y z : Wire) : GateDef :=
  embedGate
    ⟨triPhi gA gG a y false false, triPhi gA gG a y false true,
      triPhi gA gG a y true false, triPhi gA gG a y true true, y, z⟩

theorem evalGate_triGate (gA gG : GateDef) (a : Nat) (y z : Wire)
    (x : Nat → Bool) (P : List Bool) :
    evalGate (triGate gA gG a y z).fn
        (getWire x P (triGate gA gG a y z).lhs)
        (getWire x P (triGate gA gG a y z).rhs) =
      triPhi gA gG a y (getWire x P y) (getWire x P z) := by
  unfold triGate embedGate
  simp only
  rw [getWire_keepWire, getWire_keepWire, evalGate_tableFn]
  cases getWire x P y <;> cases getWire x P z <;> rfl

theorem triSel_eq (x : Nat → Bool) (P : List Bool) {y z w : Wire}
    (hw : w = y ∨ w = z) :
    triSel y w (getWire x P y) (getWire x P z) = getWire x P w := by
  unfold triSel
  rcases hw with rfl | rfl
  · simp
  · by_cases hwy : w = y
    · rw [ite_eq_left hwy, hwy]
    · rw [ite_eq_right hwy]

theorem keepWire_ne_gate {keep : Bool} {w : Wire} {a : Nat}
    (h : w ≠ Wire.gate a) : keepWire keep w ≠ Wire.gate a := by
  cases keep with
  | false => simp [keepWire]
  | true => simpa [keepWire] using h

/-- **Triangle.**  A gate `a` whose only reader is `G`, sharing the operand
`y` with `G`, contradicts length-minimality. -/
theorem triangle_impossible
    {f : (Nat → Bool) → Bool} {c : Circuit}
    (hmin : LengthMinimalFor f c)
    {a G : Nat} (hG : G < c.length) (haG : a < G)
    (honly : ∀ q : Nat, q < c.length →
      refsGateB (c.getD q GATE_DEFAULT) a = true → q = G)
    {y z : Wire}
    (hGops :
      ((c.getD G GATE_DEFAULT).lhs = Wire.gate a ∧
        (c.getD G GATE_DEFAULT).rhs = y) ∨
      ((c.getD G GATE_DEFAULT).lhs = y ∧
        (c.getD G GATE_DEFAULT).rhs = Wire.gate a))
    (haops :
      ((c.getD a GATE_DEFAULT).lhs = y ∧
        (c.getD a GATE_DEFAULT).rhs = z) ∨
      ((c.getD a GATE_DEFAULT).lhs = z ∧
        (c.getD a GATE_DEFAULT).rhs = y)) :
    False := by
  have hwf : WFFrom 0 c := hmin.wf
  have ha : a < c.length := by omega
  have hrefA := WFFrom_getD_local 0 c hwf a ha
  have hrefG := WFFrom_getD_local 0 c hwf G hG
  simp only [Nat.zero_add] at hrefA hrefG
  have hyA : wireRefOk a y := by
    rcases haops with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [← h1]; exact hrefA.1
    · rw [← h2]; exact hrefA.2
  have hzA : wireRefOk a z := by
    rcases haops with ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [← h2]; exact hrefA.2
    · rw [← h1]; exact hrefA.1
  have hyG : wireRefOk G y := wireRefOk_mono (by omega) hyA
  have hzG : wireRefOk G z := wireRefOk_mono (by omega) hzA
  have hyNe : y ≠ Wire.gate a := by
    intro h
    rw [h] at hyA
    exact (Nat.lt_irrefl a) hyA
  have hzNe : z ≠ Wire.gate a := by
    intro h
    rw [h] at hzA
    exact (Nat.lt_irrefl a) hzA
  let gA := c.getD a GATE_DEFAULT
  let gG := c.getD G GATE_DEFAULT
  let G' := triGate gA gG a y z
  have hnewL : wireRefOk G G'.lhs := by
    show wireRefOk G (keepWire _ y)
    unfold keepWire
    split
    · exact hyG
    · trivial
  have hnewR : wireRefOk G G'.rhs := by
    show wireRefOk G (keepWire _ z)
    unfold keepWire
    split
    · exact hzG
    · trivial
  have hlocal :
      ∀ x : Nat → Bool,
        evalGate G'.fn
            (computedWireFrom x [] c G'.lhs)
            (computedWireFrom x [] c G'.rhs) =
          evalGate (c.getD G GATE_DEFAULT).fn
            (computedWireFrom x [] c (c.getD G GATE_DEFAULT).lhs)
            (computedWireFrom x [] c (c.getD G GATE_DEFAULT).rhs) := by
    intro x
    simp only [computedWireFrom, List.nil_append]
    rw [evalGate_triGate]
    let P := runCircuitAux x [] c
    have hAval :
        getWire x P (Wire.gate a) =
          evalGate gA.fn (getWire x P gA.lhs) (getWire x P gA.rhs) :=
      gateValue_self c hwf ha x
    have hAlhs : gA.lhs = y ∨ gA.lhs = z := by
      rcases haops with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    have hArhs : gA.rhs = y ∨ gA.rhs = z := by
      rcases haops with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2
    have hop :
        ∀ w : Wire, (w = Wire.gate a ∨ w = y) →
          triOp gA a y w (getWire x P y) (getWire x P z) = getWire x P w := by
      intro w hw
      unfold triOp
      rcases hw with rfl | rfl
      · rw [ite_eq_left rfl, triSel_eq x P hAlhs, triSel_eq x P hArhs]
        exact hAval.symm
      · rw [ite_eq_right hyNe]
    have hGl : gG.lhs = Wire.gate a ∨ gG.lhs = y := by
      rcases hGops with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    have hGr : gG.rhs = Wire.gate a ∨ gG.rhs = y := by
      rcases hGops with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2
    unfold triPhi
    rw [hop gG.lhs hGl, hop gG.rhs hGr]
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
      · exact keepWire_ne_gate hyNe h
      · exact keepWire_ne_gate hzNe h
    · rw [replaceGateAt_getD_of_ne c hG hqC hqG G'] at hrefs
      exact hqG (honly q hqC hrefs)
  omega

/-- **Cut.**  If every reader of input `i`, and every reader of a gate in
`S`, lies in `S` or is `k`, then assignments differing only at `i` give
equal values outside `S` as soon as they give equal values at `k`. -/
theorem gateValues_eq_of_cut
    (c : Circuit) (hwf : WFFrom 0 c) (S : Nat → Prop) {i k : Nat}
    (hin : ∀ q : Nat, q < c.length →
      ((c.getD q GATE_DEFAULT).lhs = Wire.inp i ∨
        (c.getD q GATE_DEFAULT).rhs = Wire.inp i) → S q ∨ q = k)
    (hS : ∀ q s : Nat, q < c.length → S s →
      ((c.getD q GATE_DEFAULT).lhs = Wire.gate s ∨
        (c.getD q GATE_DEFAULT).rhs = Wire.gate s) → S q ∨ q = k)
    (x y : Nat → Bool) (hxy : ∀ t : Nat, t ≠ i → x t = y t)
    (hkv : gateValue c x k = gateValue c y k) :
    ∀ q : Nat, q < c.length → ¬ S q → gateValue c x q = gateValue c y q := by
  intro q
  induction q using Nat.strongRecOn with
  | _ q ih =>
      intro hq hnS
      by_cases hqk : q = k
      · subst hqk
        exact hkv
      · rw [gateValue_self c hwf hq x, gateValue_self c hwf hq y]
        have hrefs := WFFrom_getD_local 0 c hwf q hq
        simp only [Nat.zero_add] at hrefs
        have hw :
            ∀ w : Wire,
              ((c.getD q GATE_DEFAULT).lhs = w ∨
                (c.getD q GATE_DEFAULT).rhs = w) →
              wireRefOk q w →
              getWire x (runCircuitAux x [] c) w =
                getWire y (runCircuitAux y [] c) w := by
          intro w hread hok
          cases w with
          | inp t =>
              by_cases hti : t = i
              · subst hti
                rcases hin q hq hread with hSq | hqk'
                · exact False.elim (hnS hSq)
                · exact False.elim (hqk hqk')
              · exact hxy t hti
          | const b => rfl
          | gate s =>
              have hsq : s < q := hok
              by_cases hSs : S s
              · rcases hS q s hq hSs hread with hSq | hqk'
                · exact False.elim (hnS hSq)
                · exact False.elim (hqk hqk')
              · exact ih s hsq (by omega) hSs
        rw [hw _ (Or.inl rfl) hrefs.1, hw _ (Or.inr rfl) hrefs.2]

theorem output_eq_of_cut
    (c : Circuit) (hwf : WFFrom 0 c) (S : Nat → Prop) {i k : Nat}
    (hin : ∀ q : Nat, q < c.length →
      ((c.getD q GATE_DEFAULT).lhs = Wire.inp i ∨
        (c.getD q GATE_DEFAULT).rhs = Wire.inp i) → S q ∨ q = k)
    (hS : ∀ q s : Nat, q < c.length → S s →
      ((c.getD q GATE_DEFAULT).lhs = Wire.gate s ∨
        (c.getD q GATE_DEFAULT).rhs = Wire.gate s) → S q ∨ q = k)
    (hpos : 0 < c.length) (hlast : ¬ S (c.length - 1))
    (x y : Nat → Bool) (hxy : ∀ t : Nat, t ≠ i → x t = y t)
    (hkv : gateValue c x k = gateValue c y k) :
    circuitOutput c x = circuitOutput c y := by
  rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c x hpos,
    CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c y hpos]
  exact gateValues_eq_of_cut c hwf S hin hS x y hxy hkv
    (c.length - 1) (by omega) hlast

theorem popcount_upd_true (n i : Nat) (hi : i < n) (x : Nat → Bool)
    (hx : x i = false) :
    popcountBelow n (upd x i true) = popcountBelow n x + 1 := by
  have h := popcountBelow_upd_lt n i hi true x
  rw [hx] at h
  simpa using h

theorem popcount_zero (n : Nat) : popcountBelow n (fun _ => false) = 0 := by
  simp [popcountBelow]

/-- Flipping one input at the all-zero point changes `MOD 3 0 4`. -/
theorem mod40_zero_flip (i : Nat) (hi : i < 4) :
    MOD 3 0 4 (fun _ => false) ≠ MOD 3 0 4 (upd (fun _ => false) i true) := by
  have h := popcount_upd_true 4 i hi (fun _ => false) rfl
  rw [popcount_zero] at h
  unfold MOD
  rw [h, popcount_zero]
  simp

/-- The pair indicator of `{j, l}`. -/
def pairPt (j l : Nat) : Nat → Bool :=
  upd (upd (fun _ => false) j true) l true

theorem pairPt_apply (j l t : Nat) :
    pairPt j l t = (decide (t = j) || decide (t = l)) := by
  unfold pairPt upd
  by_cases htl : t = l
  · simp [htl]
  · by_cases htj : t = j
    · simp [htj]
    · simp [htj, htl]

/-- Flipping a third input at a weight-two point changes `MOD 3 0 4`. -/
theorem mod40_pair_flip (i j l : Nat) (hi : i < 4) (hj : j < 4) (hl : l < 4)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    MOD 3 0 4 (pairPt j l) ≠ MOD 3 0 4 (upd (pairPt j l) i true) := by
  have h1 := popcount_upd_true 4 j hj (fun _ => false) rfl
  have h2 := popcount_upd_true 4 l hl (upd (fun _ => false) j true)
    (by simp [upd, Ne.symm hjl])
  have h3 := popcount_upd_true 4 i hi (pairPt j l)
    (by rw [pairPt_apply]; simp [hij, hil])
  rw [popcount_zero] at h1
  have hp : popcountBelow 4 (pairPt j l) = 2 := by
    unfold pairPt
    rw [h2, h1]
  unfold MOD
  rw [h3, hp]
  simp

theorem lt_of_reads_gate (c : Circuit) (hwf : WFFrom 0 c) {q s : Nat}
    (hq : q < c.length)
    (h : (c.getD q GATE_DEFAULT).lhs = Wire.gate s ∨
      (c.getD q GATE_DEFAULT).rhs = Wire.gate s) :
    s < q := by
  have hrefs := WFFrom_getD_local 0 c hwf q hq
  simp only [Nat.zero_add] at hrefs
  rcases h with h | h
  · have := hrefs.1
    rw [h] at this
    exact this
  · have := hrefs.2
    rw [h] at this
    exact this

theorem exists_reader_of_pos {c : Circuit} {p : Nat}
    (h : 0 < gateOutDeg c p) :
    ∃ q : Nat, q < c.length ∧
      refsGateB (c.getD q GATE_DEFAULT) p = true := by
  unfold gateOutDeg at h
  obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos h
  obtain ⟨hqr, href⟩ := List.mem_filter.mp hq
  exact ⟨q, List.mem_range.mp hqr, href⟩

theorem branch_long_is_node {c : Circuit} {w : Wire} {l : List Nat}
    (h : PrimaryParityBranch c w l) (hl : 2 ≤ l.length) :
    ∃ m : Nat, w = Wire.gate m ∧
      (∃ bias : Bool, (c.getD m GATE_DEFAULT).fn = GateFn.xorLike bias) ∧
      gateOutDeg c m = 1 := by
  cases h with
  | leaf i hi => simp at hl
  | node m hm a hfn hpriv hL hR => exact ⟨m, rfl, ⟨a, hfn⟩, hpriv⟩

theorem source_zero_input {w : Wire} (h : Source4Before 0 w) :
    ∃ i : Nat, i < 4 ∧ w = Wire.inp i := by
  cases h with
  | inp i hi => exact ⟨i, hi, rfl⟩
  | gate k hk => omega

theorem source_one_cases {w : Wire} (h : Source4Before 1 w) :
    (∃ i : Nat, i < 4 ∧ w = Wire.inp i) ∨ w = Wire.gate 0 := by
  cases h with
  | inp i hi => exact Or.inl ⟨i, hi, rfl⟩
  | gate k hk =>
      right
      have : k = 0 := by omega
      rw [this]

/-- Two distinct reads of a gate with two operands pin both operands. -/
theorem operands_of_two_reads {gd : GateDef} {u v : Wire} (huv : u ≠ v)
    (hu : gd.lhs = u ∨ gd.rhs = u) (hv : gd.lhs = v ∨ gd.rhs = v) :
    (gd.lhs = u ∧ gd.rhs = v) ∨ (gd.lhs = v ∧ gd.rhs = u) := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact False.elim (huv (hu.symm.trans hv))
  · exact Or.inl ⟨hu, hv⟩
  · exact Or.inr ⟨hv, hu⟩
  · exact False.elim (huv (hu.symm.trans hv))

/-- A gate reading `u` has the form `(u, z)` or `(z, u)`. -/
theorem operands_of_read {gd : GateDef} {u : Wire}
    (hu : gd.lhs = u ∨ gd.rhs = u) :
    ∃ z : Wire, (gd.lhs = u ∧ gd.rhs = z) ∨ (gd.lhs = z ∧ gd.rhs = u) := by
  rcases hu with hu | hu
  · exact ⟨gd.rhs, Or.inl ⟨hu, rfl⟩⟩
  · exact ⟨gd.lhs, Or.inr ⟨rfl, hu⟩⟩

/-- An AND gate is constant once one operand takes its blocking value. -/
theorem and_blocked_by_wire (c : Circuit) (hwf : WFFrom 0 c) {k : Nat}
    (hk : k < c.length) {a b cc : Bool}
    (hfn : (c.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc)
    {w v : Wire}
    (hops :
      ((c.getD k GATE_DEFAULT).lhs = w ∧ (c.getD k GATE_DEFAULT).rhs = v) ∨
      ((c.getD k GATE_DEFAULT).lhs = v ∧ (c.getD k GATE_DEFAULT).rhs = w)) :
    ∃ β : Bool, ∀ x : Nat → Bool,
      getWire x (runCircuitAux x [] c) v = β → gateValue c x k = cc := by
  rcases hops with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · refine ⟨b, fun x hx => ?_⟩
    rw [gateValue_self c hwf hk x, hfn, hr, hx]
    simp [evalGate]
  · refine ⟨a, fun x hx => ?_⟩
    rw [gateValue_self c hwf hk x, hfn, hl, hx]
    simp [evalGate]

/-- **Hidden leaf of gate zero.**  If input `i` is read only by gate `0`,
gate `0` only by gate `1`, and gate `1` is blocked by input `c'`, then
`MOD 3 0 4` would be insensitive to `x_i`. -/
theorem hidden_leaf_of_gate_zero
    (c : Circuit) (hcan : Canonical40 c)
    {i j c' : Nat} (hi : i < 4) (hj : j < 4) (hc : c' < 4)
    (hij : i ≠ j) (hic : i ≠ c') (hjc : j ≠ c')
    (hdeg : inpOutDeg c i = 1)
    (h0reads : (c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∨
      (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i)
    (honly0 : ∀ q : Nat, q < c.length →
      refsGateB (c.getD q GATE_DEFAULT) 0 = true → q = 1)
    {β cc : Bool}
    (hβ : ∀ x : Nat → Bool, x c' = β → gateValue c x 1 = cc) :
    False := by
  have hwf : WFFrom 0 c := hcan.1.1
  have hlen6 : c.length = 6 := hcan.1.2.2
  have hcut :
      ∀ x : Nat → Bool, x c' = β →
        circuitOutput c x = circuitOutput c (upd x i true) := by
    intro x hx
    refine output_eq_of_cut c hwf (fun q => q = 0) (i := i) (k := 1)
      ?_ ?_ (by omega) (by omega) x (upd x i true) ?_ ?_
    · intro q hq hread
      left
      exact inp_reader_unique_of_outDeg_one c i q 0 hdeg hq (by omega)
        hread h0reads
    · intro q s hq hs hread
      right
      subst hs
      exact honly0 q hq (by
        unfold refsGateB
        simp only [Bool.or_eq_true, beq_iff_eq]
        exact hread)
    · intro t ht
      simp [upd, ht]
    · have hy : (upd x i true) c' = β := by
        simp [upd, Ne.symm hic, hx]
      rw [hβ x hx, hβ _ hy]
  cases β with
  | false =>
      have h := hcut (fun _ => false) rfl
      rw [hcan.1.2.1, hcan.1.2.1] at h
      exact mod40_zero_flip i hi h
  | true =>
      have hx : pairPt c' j c' = true := by
        rw [pairPt_apply]
        simp
      have h := hcut (pairPt c' j) hx
      rw [hcan.1.2.1, hcan.1.2.1] at h
      exact mod40_pair_flip i c' j hi hc hj hic hij (Ne.symm hjc) h

/-- **Hidden direct leaf of gate one.**  If input `c'` is read only by gate
`1 = AND(gate 0, x_c')` and gate `0 = XOR(x_a, x_b)`, then blocking gate
`1` through gate `0` makes `MOD 3 0 4` insensitive to `x_c'`. -/
theorem hidden_leaf_of_gate_one
    (c : Circuit) (hcan : Canonical40 c)
    {a' b' c' : Nat} (ha : a' < 4) (_hb : b' < 4) (hc : c' < 4)
    (hab : a' ≠ b') (hac : a' ≠ c') (hbc : b' ≠ c')
    (hdeg : inpOutDeg c c' = 1)
    (h1reads : (c.getD 1 GATE_DEFAULT).lhs = Wire.inp c' ∨
      (c.getD 1 GATE_DEFAULT).rhs = Wire.inp c')
    {bias0 : Bool}
    (hgate0 : ∀ x : Nat → Bool,
      gateValue c x 0 = xor (xor (x a') (x b')) bias0)
    {β cc : Bool}
    (hβ : ∀ x : Nat → Bool, gateValue c x 0 = β → gateValue c x 1 = cc) :
    False := by
  have hwf : WFFrom 0 c := hcan.1.1
  have hlen6 : c.length = 6 := hcan.1.2.2
  have hcut :
      ∀ x : Nat → Bool, xor (xor (x a') (x b')) bias0 = β →
        circuitOutput c x = circuitOutput c (upd x c' true) := by
    intro x hx
    refine output_eq_of_cut c hwf (fun _ => False) (i := c') (k := 1)
      ?_ ?_ (by omega) (by simp) x (upd x c' true) ?_ ?_
    · intro q hq hread
      right
      exact inp_reader_unique_of_outDeg_one c c' q 1 hdeg hq (by omega)
        hread h1reads
    · intro q s _ hs _
      exact False.elim hs
    · intro t ht
      simp [upd, ht]
    · have hy : xor (xor ((upd x c' true) a') ((upd x c' true) b')) bias0 = β := by
        simp only [upd, ite_eq_right hac, ite_eq_right hbc]
        exact hx
      rw [hβ x (by rw [hgate0]; exact hx), hβ _ (by rw [hgate0]; exact hy)]
  by_cases hbias : bias0 = β
  · have h := hcut (fun _ => false) (by simp [hbias])
    rw [hcan.1.2.1, hcan.1.2.1] at h
    exact mod40_zero_flip c' hc h
  · have hd : ∃ d : Nat, d < 4 ∧ d ≠ a' ∧ d ≠ b' ∧ d ≠ c' := by
      by_cases h0 : 0 ≠ a' ∧ 0 ≠ b' ∧ 0 ≠ c'
      · exact ⟨0, by omega, h0.1, h0.2.1, h0.2.2⟩
      by_cases h1 : 1 ≠ a' ∧ 1 ≠ b' ∧ 1 ≠ c'
      · exact ⟨1, by omega, h1.1, h1.2.1, h1.2.2⟩
      by_cases h2 : 2 ≠ a' ∧ 2 ≠ b' ∧ 2 ≠ c'
      · exact ⟨2, by omega, h2.1, h2.2.1, h2.2.2⟩
      by_cases h3 : 3 ≠ a' ∧ 3 ≠ b' ∧ 3 ≠ c'
      · exact ⟨3, by omega, h3.1, h3.2.1, h3.2.2⟩
      omega
    obtain ⟨d, hd4, hda, hdb, hdc⟩ := hd
    have hxa : pairPt a' d a' = true := by
      rw [pairPt_apply]
      simp
    have hxb : pairPt a' d b' = false := by
      rw [pairPt_apply]
      simp [Ne.symm hab, Ne.symm hdb]
    have hval : xor (xor (pairPt a' d a') (pairPt a' d b')) bias0 = β := by
      rw [hxa, hxb]
      cases bias0 <;> cases β <;> simp_all
    have h := hcut (pairPt a' d) hval
    rw [hcan.1.2.1, hcan.1.2.1] at h
    exact mod40_pair_flip c' a' d hc ha hd4 (Ne.symm hac) (Ne.symm hdc)
      (Ne.symm hda) h

/-- At `root = 2` the cone AND is gate `1 = AND(gate 0, x_c')` with
`gate 0 = XOR(x_a', x_b')`; a shared leaf is a triangle and otherwise a
degree-one leaf is hidden. -/
theorem gate_one_and_of_gate_zero_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {a b cc : Bool}
    (hfn1 : (c.getD 1 GATE_DEFAULT).fn = GateFn.andLike a b cc)
    {c' : Nat} (hc : c' < 4)
    (hops1 :
      ((c.getD 1 GATE_DEFAULT).lhs = Wire.gate 0 ∧
        (c.getD 1 GATE_DEFAULT).rhs = Wire.inp c') ∨
      ((c.getD 1 GATE_DEFAULT).lhs = Wire.inp c' ∧
        (c.getD 1 GATE_DEFAULT).rhs = Wire.gate 0))
    {bias0 : Bool}
    (hfn0 : (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike bias0)
    (hdeg0 : gateOutDeg c 0 = 1) :
    False := by
  have hwf : WFFrom 0 c := hcan.1.1
  have hlen6 : c.length = 6 := hcan.1.2.2
  have hmin : LengthMinimalFor (MOD 3 0 4) c :=
    L4SixGateActualSlack.lengthMinimalFor_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  obtain ⟨hs0L, hs0R, hne0⟩ :=
    graphReduced4_sources_valid_distinct c hwf hred (q := 0) (by omega)
  obtain ⟨a', ha, hl0⟩ := source_zero_input hs0L
  obtain ⟨b', hb, hr0⟩ := source_zero_input hs0R
  have hab : a' ≠ b' := by
    intro h
    apply hne0
    rw [hl0, hr0, h]
  have h1reads0 : (c.getD 1 GATE_DEFAULT).lhs = Wire.gate 0 ∨
      (c.getD 1 GATE_DEFAULT).rhs = Wire.gate 0 := by
    rcases hops1 with ⟨h, _⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have h1readsC : (c.getD 1 GATE_DEFAULT).lhs = Wire.inp c' ∨
      (c.getD 1 GATE_DEFAULT).rhs = Wire.inp c' := by
    rcases hops1 with ⟨_, h⟩ | ⟨h, _⟩
    · exact Or.inr h
    · exact Or.inl h
  have honly0 : ∀ q : Nat, q < c.length →
      refsGateB (c.getD q GATE_DEFAULT) 0 = true → q = 1 := by
    intro q hq href
    exact gate_reader_unique_of_outDeg_one c 0 q 1 hdeg0 hq (by omega)
      (L4R4TwoInputBranchingXor.reads_of_refsGateB href) h1reads0
  by_cases hca : c' = a'
  · subst hca
    exact triangle_impossible hmin (a := 0) (G := 1) (by omega) (by omega)
      honly0 (y := Wire.inp c') (z := Wire.inp b') hops1 (Or.inl ⟨hl0, hr0⟩)
  by_cases hcb : c' = b'
  · subst hcb
    exact triangle_impossible hmin (a := 0) (G := 1) (by omega) (by omega)
      honly0 (y := Wire.inp c') (z := Wire.inp a') hops1 (Or.inr ⟨hl0, hr0⟩)
  obtain ⟨i1, i2, hi1, hi2, hi12, hd1, hd2⟩ :=
    L4R4PrimaryExtractionPartial.canonical40_has_two_degree_one_inputs c hcan
  have hhidden :
      inpOutDeg c a' = 1 ∨ inpOutDeg c b' = 1 ∨ inpOutDeg c c' = 1 := by
    by_cases h1a : i1 = a'
    · rw [h1a] at hd1; exact Or.inl hd1
    by_cases h1b : i1 = b'
    · rw [h1b] at hd1; exact Or.inr (Or.inl hd1)
    by_cases h1c : i1 = c'
    · rw [h1c] at hd1; exact Or.inr (Or.inr hd1)
    by_cases h2a : i2 = a'
    · rw [h2a] at hd2; exact Or.inl hd2
    by_cases h2b : i2 = b'
    · rw [h2b] at hd2; exact Or.inr (Or.inl hd2)
    by_cases h2c : i2 = c'
    · rw [h2c] at hd2; exact Or.inr (Or.inr hd2)
    omega
  obtain ⟨β1, hβ1⟩ := and_blocked_by_wire c hwf (k := 1) (by omega) hfn1 hops1
  have hβc : ∀ x : Nat → Bool, x c' = β1 → gateValue c x 1 = cc := by
    intro x hx
    exact hβ1 x hx
  rcases hhidden with hda | hdb | hdc
  · exact hidden_leaf_of_gate_zero c hcan ha hb hc hab (Ne.symm hca)
      (Ne.symm hcb) hda (Or.inl hl0) honly0 hβc
  · exact hidden_leaf_of_gate_zero c hcan hb ha hc (Ne.symm hab) (Ne.symm hcb)
      (Ne.symm hca) hdb (Or.inr hr0) honly0 hβc
  · have hops1' :
        ((c.getD 1 GATE_DEFAULT).lhs = Wire.inp c' ∧
          (c.getD 1 GATE_DEFAULT).rhs = Wire.gate 0) ∨
        ((c.getD 1 GATE_DEFAULT).lhs = Wire.gate 0 ∧
          (c.getD 1 GATE_DEFAULT).rhs = Wire.inp c') := by
      rcases hops1 with h | h
      · exact Or.inr h
      · exact Or.inl h
    obtain ⟨β0, hβ0⟩ := and_blocked_by_wire c hwf (k := 1) (by omega) hfn1 hops1'
    have hgate0 : ∀ x : Nat → Bool,
        gateValue c x 0 = xor (xor (x a') (x b')) bias0 := by
      intro x
      rw [gateValue_self c hwf (by omega) x, hfn0, hl0, hr0]
      rfl
    exact hidden_leaf_of_gate_one c hcan ha hb hc hab (Ne.symm hca)
      (Ne.symm hcb) hdc h1readsC hgate0 (fun x hx => hβ0 x hx)

/-- **The independent cone-AND residual is impossible.** -/
theorem independent_cone_residual_impossible
    (c : Circuit) (hcan : Canonical40 c) :
    ¬ R4IndependentConeANDResidual40 c := by
  rintro ⟨root, rootBias, w, hroot, hfnroot, hdegroot, hwsrc, hwside,
    k, a, b, cc, left, right, deltaL, deltaR, outBias,
    hk, hfnk, hdegk, hcone, hL, hR, hlen, hsem, hnotL, hnotR, hne⟩
  have hwf : WFFrom 0 c := hcan.1.1
  have hlen6 : c.length = 6 := hcan.1.2.2
  have hmin : LengthMinimalFor (MOD 3 0 4) c :=
    L4SixGateActualSlack.lengthMinimalFor_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have hred : GraphReduced 4 c :=
    L4SixGateActualSlack.graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  obtain ⟨r1, r2, hr1, hr2, h21, hrf1, hrf2⟩ :=
    L4R4TwoInputBranchingXor.two_readers_of_gateOutDeg c root (by omega)
  have hread1 := L4R4TwoInputBranchingXor.reads_of_refsGateB hrf1
  have hread2 := L4R4TwoInputBranchingXor.reads_of_refsGateB hrf2
  have hrootR2 : root < r2 := lt_of_reads_gate c hwf hr2 hread2
  have hkC : k < c.length := by omega
  have hkpos : 1 ≤ k := by
    rcases hlen with hl | hl
    · obtain ⟨m, hm, _, _⟩ := branch_long_is_node hL hl
      have := lt_of_reads_gate c hwf hkC (Or.inl hm)
      omega
    · obtain ⟨m, hm, _, _⟩ := branch_long_is_node hR hl
      have := lt_of_reads_gate c hwf hkC (Or.inr hm)
      omega
  have hcases : root = 2 ∨ root = 3 := by omega
  rcases hcases with hroot2 | hroot3
  · -- `root = 2`: the cone AND is gate `1`.
    have hk1 : k = 1 := by omega
    subst hk1
    obtain ⟨hs1L, hs1R, hne1⟩ :=
      graphReduced4_sources_valid_distinct c hwf hred (q := 1) (by omega)
    have hshape :
        ∃ c' : Nat, c' < 4 ∧
          (∃ bias0 : Bool,
            (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike bias0) ∧
          gateOutDeg c 0 = 1 ∧
          (((c.getD 1 GATE_DEFAULT).lhs = Wire.gate 0 ∧
              (c.getD 1 GATE_DEFAULT).rhs = Wire.inp c') ∨
            ((c.getD 1 GATE_DEFAULT).lhs = Wire.inp c' ∧
              (c.getD 1 GATE_DEFAULT).rhs = Wire.gate 0)) := by
      rcases hlen with hl | hl
      · obtain ⟨m, hm, hxor, hpriv⟩ := branch_long_is_node hL hl
        have hm0 : m = 0 := by
          have := lt_of_reads_gate c hwf hkC (Or.inl hm)
          omega
        subst hm0
        rcases source_one_cases hs1R with ⟨c', hc', hrc⟩ | hrg
        · exact ⟨c', hc', hxor, hpriv, Or.inl ⟨hm, hrc⟩⟩
        · exact False.elim (hne1 (hm.trans hrg.symm))
      · obtain ⟨m, hm, hxor, hpriv⟩ := branch_long_is_node hR hl
        have hm0 : m = 0 := by
          have := lt_of_reads_gate c hwf hkC (Or.inr hm)
          omega
        subst hm0
        rcases source_one_cases hs1L with ⟨c', hc', hlc⟩ | hlg
        · exact ⟨c', hc', hxor, hpriv, Or.inr ⟨hlc, hm⟩⟩
        · exact False.elim (hne1 (hlg.trans hm.symm))
    obtain ⟨c', hc', ⟨bias0, hfn0⟩, hdeg0, hops1⟩ := hshape
    exact gate_one_and_of_gate_zero_impossible c hcan hfnk hc' hops1 hfn0 hdeg0
  · -- `root = 3`: its readers `4, 5` form a triangle.
    have hr2eq : r2 = 4 := by omega
    have hr1eq : r1 = 5 := by omega
    subst hr2eq
    subst hr1eq
    subst hroot3
    have hlive4 : 0 < gateOutDeg c 4 := hred.gates_live 4 (by omega)
    obtain ⟨q, hq, hqref⟩ := exists_reader_of_pos hlive4
    have hqread := L4R4TwoInputBranchingXor.reads_of_refsGateB hqref
    have hq4 : 4 < q := lt_of_reads_gate c hwf hq hqread
    have hq5 : q = 5 := by omega
    subst hq5
    have honly : ∀ q' : Nat, q' < c.length →
        refsGateB (c.getD q' GATE_DEFAULT) 4 = true → q' = 5 := by
      intro q' hq' href
      have := lt_of_reads_gate c hwf hq'
        (L4R4TwoInputBranchingXor.reads_of_refsGateB href)
      omega
    have hGops := operands_of_two_reads
      (show Wire.gate 4 ≠ Wire.gate 3 by simp) hqread hread1
    obtain ⟨z, hz⟩ := operands_of_read hread2
    exact triangle_impossible hmin (a := 4) (G := 5) (by omega) (by omega)
      honly hGops hz

/-- **`R4PrimaryExtraction40`**, unconditionally for every circuit. -/
theorem r4PrimaryExtraction40 (c : Circuit) : R4PrimaryExtraction40 c := by
  intro hcan
  exact L4R4ZeroRootClosed.R4PrimaryExtraction40_of_no_cone_residual c
    (independent_cone_residual_impossible c hcan) hcan

end L4R4ConeANDResidualClosed
