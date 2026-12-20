import KnuthConjecture.Small.L4R4Gate0BranchingCollision
import KnuthConjecture.Small.L4R4OtherOperandEnabling
import KnuthConjecture.Small.L4R4ThreeLeafD1Two

set_option autoImplicit false
namespace L4Parity
open L4Canonical
open L4ActualGraphCounts
open CircuitTwoBadBridge
open L4FormulaUnrollBridge
open L4GraphReducedMinimal
open L4R3Antichain
open L4R3CascadeLength
open L4R3ReplaceGateAt
open L4R3RestrictionBridge
open L4R1Paths
open L4SixGateActualSlack
open R1Star

private theorem source4Before_input_or_gate_local
    {q : Nat} {w : Wire}
    (h : Source4Before q w) :
    (∃ j : Nat, j < 4 ∧ w = Wire.inp j) ∨
      (∃ u : Nat, u < q ∧ w = Wire.gate u) := by
  cases h with
  | inp j hj => exact Or.inl ⟨j, hj, rfl⟩
  | gate u hu => exact Or.inr ⟨u, hu, rfl⟩

private theorem noInputAND_forbids_primary_primary_and_local
    (c : Circuit) (hno : NoInputAND c)
    {p i j : Nat} {a b cc : Bool}
    (hp : p < c.length)
    (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hL : (c.getD p GATE_DEFAULT).lhs = Wire.inp i)
    (hR : (c.getD p GATE_DEFAULT).rhs = Wire.inp j) :
    False := by
  have hall :
      (List.range c.length).all
        (fun q => !(isInputANDGateB (c.getD q GATE_DEFAULT))) = true := by
    simpa [NoInputAND, noInputANDB] using hno
  have hpNo := (List.all_eq_true.mp hall) p (by simp [hp])
  have hin : isInputANDGateB (c.getD p GATE_DEFAULT) = true := by
    unfold isInputANDGateB
    rw [hfn, hL, hR]
  rw [hin] at hpNo
  contradiction

private theorem directAnd_other_operand_is_gate_local
    (c : Circuit) (hcan : Canonical40 c) (hno : NoInputAND c)
    {k n : Nat} (hn : IsDirectAndConsumerAt c k n) :
    ∃ g : Nat,
      g < n ∧
      (((c.getD n GATE_DEFAULT).lhs = Wire.inp k ∧
        (c.getD n GATE_DEFAULT).rhs = Wire.gate g) ∨
       ((c.getD n GATE_DEFAULT).rhs = Wire.inp k ∧
        (c.getD n GATE_DEFAULT).lhs = Wire.gate g)) := by
  rcases hn with ⟨hnLt, a, b, cc, hnFn, hnRead⟩
  have hred : GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  obtain ⟨hsrcL, hsrcR, _hne⟩ :=
    graphReduced4_sources_valid_distinct c hcan.1.1 hred hnLt
  rcases hnRead with hL | hR
  · rcases source4Before_input_or_gate_local hsrcR with
      ⟨j, hj, hRj⟩ | ⟨g, hg, hRg⟩
    · exact False.elim <|
        noInputAND_forbids_primary_primary_and_local
          c hno hnLt hnFn hL hRj
    · exact ⟨g, hg, Or.inl ⟨hL, hRg⟩⟩
  · rcases source4Before_input_or_gate_local hsrcL with
      ⟨j, hj, hLj⟩ | ⟨g, hg, hLg⟩
    · exact False.elim <|
        noInputAND_forbids_primary_primary_and_local
          c hno hnLt hnFn hLj hR
    · exact ⟨g, hg, Or.inr ⟨hR, hLg⟩⟩

private theorem fourth_coordinate
    {i j k : Nat}
    (hi : i < 4) (hj : j < 4) (hk : k < 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ r : Nat, r < 4 ∧ r ≠ i ∧ r ≠ j ∧ r ≠ k := by
  have hcases (v : Nat) (hv : v < 4) :
      v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hcases i hi with rfl | rfl | rfl | rfl <;>
  rcases hcases j hj with rfl | rfl | rfl | rfl <;>
  rcases hcases k hk with rfl | rfl | rfl | rfl <;>
  first
  | omega
  | exact ⟨0, by omega, by omega, by omega, by omega⟩
  | exact ⟨1, by omega, by omega, by omega, by omega⟩
  | exact ⟨2, by omega, by omega, by omega, by omega⟩
  | exact ⟨3, by omega, by omega, by omega, by omega⟩

private theorem privatePath_to_member_gate
    {c : Circuit} {i : Nat} {w : Wire}
    {P : PrivateXorPath c i w} {q : Nat}
    (hmem : CircuitTwoBadBridge.PrivateXorPath.HasGate P q) :
    PrivateXorPath c i (Wire.gate q) := by
  induction hmem with
  | gate_l_here p bias hfn hprivate Psub =>
      exact .gate_l p bias hfn hprivate Psub
  | gate_l_tail p bias hfn hprivate Psub htail ih => exact ih
  | gate_r_here p bias hfn hprivate Psub =>
      exact .gate_r p bias hfn hprivate Psub
  | gate_r_tail p bias hfn hprivate Psub htail ih => exact ih

private theorem privateXorPath_other_operand_not_synDepends
    (c : Circuit) (hwf : WF c)
    {i boundary : Nat} {w v : Wire}
    (P : PrivateXorPath c i w)
    (hboundary : boundary < c.length)
    (hread : gateReads c boundary w)
    (hinput : inpOutDeg c i = 1)
    (hreadV : gateReads c boundary v)
    (hne : v ≠ w) :
    ¬ SynDepends c i v := by
  intro hdep
  have hdepW : SynDepends c i w :=
    CircuitTwoBadBridge.PrivateXorPath.synDepends P
  cases v with
  | const b => cases hdep
  | inp t =>
      have hti : t = i := by
        cases hdep
        rfl
      subst t
      cases w with
      | inp q =>
          have hqi : q = i := by
            cases P
            rfl
          exact hne (by simp [hqi])
      | gate q =>
          have hq : q < boundary :=
            lt_of_gateReads_gate c hwf hboundary hread
          have hqLen : q < c.length := Nat.lt_trans hq hboundary
          obtain ⟨r, hrq, hrread⟩ :=
            synDepends_gate_has_input_reader c hwf hdepW rfl hqLen
          have hr : r < boundary := Nat.lt_of_le_of_lt hrq hq
          have hrLen : r < c.length := Nat.lt_trans hr hboundary
          have heq := inp_reader_unique_of_outDeg_one
            c i r boundary hinput hrLen hboundary hrread hreadV
          omega
      | const b => cases P
  | gate q =>
      have hq : q < boundary :=
        lt_of_gateReads_gate c hwf hboundary hreadV
      have hmem := synDepends_before_boundary_hasGate
        c hwf P hboundary hread hinput hq hdep
      have Q : PrivateXorPath c i (Wire.gate q) :=
        privatePath_to_member_gate hmem
      have heq := private_carriers_eq_of_same_boundary
        c hwf hboundary hinput P Q hread hreadV
      exact hne heq.symm

private theorem computedWire_eq_of_not_synDepends
    (c : Circuit) (hwf : WF c)
    {i : Nat} {w : Wire}
    (hnot : ¬ SynDepends c i w)
    {bound : Nat}
    (hbound : bound ≤ c.length)
    (href : wireRefOk bound w)
    (x y : Nat → Bool)
    (hagree : ∀ t : Nat, t ≠ i → x t = y t) :
    computedWire c x w = computedWire c y w := by
  cases w with
  | inp t =>
      have hti : t ≠ i := by
        intro h
        subst t
        exact hnot SynDepends.inp
      change x t = y t
      exact hagree t hti
  | const b => rfl
  | gate q =>
      have hnot' : ¬ SynDepends c i (Wire.gate q) := hnot
      have hq : q < c.length := Nat.lt_of_lt_of_le href hbound
      have heq := gateValue_eq_of_not_synDepends
        c hwf hq hnot' x y hagree
      change gateValue c x q = gateValue c y q
      exact heq

private theorem xorLike_ne_of_left_ne
    (bias leftX leftY right : Bool)
    (hleft : leftX ≠ leftY) :
    evalGate (.xorLike bias) leftX right ≠
      evalGate (.xorLike bias) leftY right := by
  cases bias <;> cases leftX <;> cases leftY <;> cases right <;>
    simp_all [evalGate]

private theorem xorLike_ne_of_right_ne
    (bias left rightX rightY : Bool)
    (hright : rightX ≠ rightY) :
    evalGate (.xorLike bias) left rightX ≠
      evalGate (.xorLike bias) left rightY := by
  cases bias <;> cases left <;> cases rightX <;> cases rightY <;>
    simp_all [evalGate]

private theorem privateXorPath_wire_flips
    (c : Circuit) (hwf : WF c) (hred : GraphReduced 4 c)
    {i : Nat} (hinput : inpOutDeg c i = 1)
    (x y : Nat → Bool)
    (hagree : ∀ t : Nat, t ≠ i → x t = y t)
    (hflip : x i ≠ y i)
    {w : Wire} (P : PrivateXorPath c i w)
    {boundary : Nat}
    (hboundary : boundary < c.length)
    (hread : gateReads c boundary w) :
    computedWire c x w ≠ computedWire c y w := by
  induction P generalizing boundary hboundary with
  | input =>
      change x i ≠ y i
      exact hflip
  | gate_l p bias hfn hprivate Psub ih =>
      have hp : p < boundary :=
        lt_of_gateReads_gate c hwf hboundary hread
      have hpLen : p < c.length := Nat.lt_trans hp hboundary
      obtain ⟨_, _, hdistinct⟩ :=
        graphReduced_two_sources_mem_distinct c hred hpLen
      have hleftFlip := ih hpLen (Or.inl rfl)
      have hnotRight := privateXorPath_other_operand_not_synDepends
        c hwf Psub hpLen (Or.inl rfl) hinput (Or.inr rfl)
        hdistinct.symm
      have hrightRef :
          wireRefOk p (c.getD p GATE_DEFAULT).rhs := by
        cases hrhs : (c.getD p GATE_DEFAULT).rhs with
        | inp t => simp [wireRefOk]
        | const b => simp [wireRefOk]
        | gate q =>
            exact lt_of_gateReads_gate c hwf hpLen (Or.inr hrhs)
      have hrightEq := computedWire_eq_of_not_synDepends
        c hwf hnotRight (Nat.le_of_lt hpLen) hrightRef x y hagree
      have hevalX := gateValue_eval c hwf x hpLen
      have hevalY := gateValue_eval c hwf y hpLen
      have hout : gateValue c x p ≠ gateValue c y p := by
        rw [hevalX, hevalY, hfn, hrightEq]
        exact xorLike_ne_of_left_ne bias
          (computedWire c x (c.getD p GATE_DEFAULT).lhs)
          (computedWire c y (c.getD p GATE_DEFAULT).lhs)
          (computedWire c y (c.getD p GATE_DEFAULT).rhs) hleftFlip
      simpa only [R1Star.computedWire_gate] using hout
  | gate_r p bias hfn hprivate Psub ih =>
      have hp : p < boundary :=
        lt_of_gateReads_gate c hwf hboundary hread
      have hpLen : p < c.length := Nat.lt_trans hp hboundary
      obtain ⟨_, _, hdistinct⟩ :=
        graphReduced_two_sources_mem_distinct c hred hpLen
      have hrightFlip := ih hpLen (Or.inr rfl)
      have hnotLeft := privateXorPath_other_operand_not_synDepends
        c hwf Psub hpLen (Or.inr rfl) hinput (Or.inl rfl)
        hdistinct
      have hleftRef :
          wireRefOk p (c.getD p GATE_DEFAULT).lhs := by
        cases hlhs : (c.getD p GATE_DEFAULT).lhs with
        | inp t => simp [wireRefOk]
        | const b => simp [wireRefOk]
        | gate q =>
            exact lt_of_gateReads_gate c hwf hpLen (Or.inl hlhs)
      have hleftEq := computedWire_eq_of_not_synDepends
        c hwf hnotLeft (Nat.le_of_lt hpLen) hleftRef x y hagree
      have hevalX := gateValue_eval c hwf x hpLen
      have hevalY := gateValue_eval c hwf y hpLen
      have hout : gateValue c x p ≠ gateValue c y p := by
        rw [hevalX, hevalY, hfn, hleftEq]
        exact xorLike_ne_of_right_ne bias
          (computedWire c y (c.getD p GATE_DEFAULT).lhs)
          (computedWire c x (c.getD p GATE_DEFAULT).rhs)
          (computedWire c y (c.getD p GATE_DEFAULT).rhs) hrightFlip
      simpa only [R1Star.computedWire_gate] using hout

private theorem privateXorInto_gateValue_flips
    (c : Circuit) (hwf : WF c) (hred : GraphReduced 4 c)
    {i p : Nat} (P : PrivateXorInto c i p)
    (hp : p < c.length) {bias : Bool}
    (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.xorLike bias)
    (x y : Nat → Bool)
    (hagree : ∀ t : Nat, t ≠ i → x t = y t)
    (hflip : x i ≠ y i) :
    gateValue c x p ≠ gateValue c y p := by
  have hcarrier := privateXorPath_wire_flips
    c hwf hred P.input_deg1 x y hagree hflip P.carrier_path
    hp P.carrier_operand
  rcases P.carrier_operand with hleft | hright
  · obtain ⟨_, _, hdistinct⟩ :=
      graphReduced_two_sources_mem_distinct c hred hp
    have hnotRight := privateXorPath_other_operand_not_synDepends
      c hwf P.carrier_path hp (Or.inl hleft) P.input_deg1 (Or.inr rfl)
      (by simpa only [hleft] using hdistinct.symm)
    have hrightRef :
        wireRefOk p (c.getD p GATE_DEFAULT).rhs := by
      cases hrhs : (c.getD p GATE_DEFAULT).rhs with
      | inp t => simp [wireRefOk]
      | const b => simp [wireRefOk]
      | gate q =>
          exact lt_of_gateReads_gate c hwf hp (Or.inr hrhs)
    have hrightEq := computedWire_eq_of_not_synDepends
      c hwf hnotRight (Nat.le_of_lt hp) hrightRef x y hagree
    have hevalX := gateValue_eval c hwf x hp
    have hevalY := gateValue_eval c hwf y hp
    have hleftFlip :
        computedWire c x (c.getD p GATE_DEFAULT).lhs ≠
          computedWire c y (c.getD p GATE_DEFAULT).lhs := by
      simpa only [hleft] using hcarrier
    rw [hevalX, hevalY, hfn, hrightEq]
    exact xorLike_ne_of_left_ne bias
      (computedWire c x (c.getD p GATE_DEFAULT).lhs)
      (computedWire c y (c.getD p GATE_DEFAULT).lhs)
      (computedWire c y (c.getD p GATE_DEFAULT).rhs) hleftFlip
  · obtain ⟨_, _, hdistinct⟩ :=
      graphReduced_two_sources_mem_distinct c hred hp
    have hnotLeft := privateXorPath_other_operand_not_synDepends
      c hwf P.carrier_path hp (Or.inr hright) P.input_deg1 (Or.inl rfl)
      (by simpa only [hright] using hdistinct)
    have hleftRef :
        wireRefOk p (c.getD p GATE_DEFAULT).lhs := by
      cases hlhs : (c.getD p GATE_DEFAULT).lhs with
      | inp t => simp [wireRefOk]
      | const b => simp [wireRefOk]
      | gate q =>
          exact lt_of_gateReads_gate c hwf hp (Or.inl hlhs)
    have hleftEq := computedWire_eq_of_not_synDepends
      c hwf hnotLeft (Nat.le_of_lt hp) hleftRef x y hagree
    have hevalX := gateValue_eval c hwf x hp
    have hevalY := gateValue_eval c hwf y hp
    have hrightFlip :
        computedWire c x (c.getD p GATE_DEFAULT).rhs ≠
          computedWire c y (c.getD p GATE_DEFAULT).rhs := by
      simpa only [hright] using hcarrier
    rw [hevalX, hevalY, hfn, hleftEq]
    exact xorLike_ne_of_right_ne bias
      (computedWire c y (c.getD p GATE_DEFAULT).lhs)
      (computedWire c x (c.getD p GATE_DEFAULT).rhs)
      (computedWire c y (c.getD p GATE_DEFAULT).rhs) hrightFlip

private theorem dependent_gate_not_before_private_xor_into
    (c : Circuit) (hwf : WF c)
    {i u n g : Nat} {a b cc bias : Bool}
    (P : PrivateXorInto c i u)
    (hu : u < c.length) (hn : n < c.length)
    (hUfn : (c.getD u GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hnFn : (c.getD n GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hread : gateReads c n (Wire.gate g))
    (x y : Nat → Bool)
    (hagree : ∀ t : Nat, t ≠ i → x t = y t)
    (hdiff : gateValue c x g ≠ gateValue c y g)
    (hgu : g < u) :
    False := by
  have hdep : SynDepends c i (.gate g) := by
    apply Classical.byContradiction
    intro hnot
    have heq := gateValue_eq_of_not_synDepends
      c hwf (by omega) hnot x y hagree
    exact hdiff heq
  have hmem := synDepends_before_boundary_hasGate
    c hwf P.carrier_path hu P.carrier_operand P.input_deg1 hgu hdep
  have hclosed :=
    CircuitTwoBadBridge.PrivateXorPath.gate_reader_closed
      c hwf (P := P.carrier_path) hu P.carrier_operand hmem hn hread
  rcases hclosed with hnu | hpath
  · subst n
    rw [hUfn] at hnFn
    cases hnFn
  · obtain ⟨_, hfn, _⟩ := hasGate_is_private_xor hpath
    rw [hnFn] at hfn
    cases hfn

private theorem blocked_carrier_output_derivative_impossible
    (c : Circuit) (hmin : LengthMinimalFor (MOD 3 0 4) c)
    (hred : GraphReduced 4 c)
    {i r j k u n : Nat} {bias block cc : Bool}
    (hi : i < 4) (hr : r < 4) (hj : j < 4) (hk : k < 4)
    (hir : i ≠ r) (hij : i ≠ j) (hik : i ≠ k)
    (hrj : r ≠ j) (hrk : r ≠ k) (hjk : j ≠ k)
    (P : PrivateXorInto c j u)
    (hu : u < n) (hn : n < c.length)
    (hUfn : (c.getD u GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hkDeg : inpOutDeg c k = 1)
    (hnotK : ¬ SynDepends c k (Wire.gate u))
    (hreadK : gateReads c n (Wire.inp k))
    (hblockedN : ∀ z : Nat → Bool,
      gateValue c z u = block → gateValue c z n = cc) :
    False := by
  classical
  let x : Nat → Bool := upd (upd (fun _ => false) i true) r true
  let y : Nat → Bool := upd x j true
  have hxi : x i = true := by simp [x, upd]
  have hxr : x r = true := by simp [x, upd]
  have hyi : y i = true := by simp [y, upd, hij, hxi]
  have hyr : y r = true := by simp [y, upd, hrj, hxr]
  have hxj : x j = false := by simp [x, upd, hij.symm, hrj.symm]
  have hyj : y j = true := by simp [y, upd]
  have hxy : ∀ t : Nat, t ≠ j → x t = y t := by
    intro t ht
    simp [y, upd, ht]
  have hflipj : x j ≠ y j := by simp [hxj, hyj]
  have hUflip := privateXorInto_gateValue_flips
    c hmin.wf hred P (Nat.lt_trans hu hn) hUfn x y hxy hflipj
  have hsome : gateValue c x u = block ∨ gateValue c y u = block := by
    by_cases hxblock : gateValue c x u = block
    · exact Or.inl hxblock
    · right
      by_cases hyblock : gateValue c y u = block
      · exact hyblock
      · have heq : gateValue c x u = gateValue c y u := by
          cases hxv : gateValue c x u <;>
            cases hyv : gateValue c y u <;> cases block <;> simp_all
        exact False.elim (hUflip heq)
  let v : Nat → Bool := if gateValue c x u = block then x else y
  have hvblock : gateValue c v u = block := by
    by_cases h : gateValue c x u = block
    · simp [v, h]
    · have hyblock := hsome.resolve_left h
      simp [v, h, hyblock]
  have hvi : v i = true := by
    by_cases h : gateValue c x u = block
    · simp [v, h, hxi]
    · simp [v, h, hyi]
  have hvr : v r = true := by
    by_cases h : gateValue c x u = block
    · simp [v, h, hxr]
    · simp [v, h, hyr]
  have hxk : x k = false := by
    simp [x, upd, hik.symm, hrk.symm]
  have hyk : y k = false := by
    simp [y, upd, hjk.symm, hxk]
  have hvk : v k = false := by
    by_cases h : gateValue c x u = block
    · simp [v, h, hxk]
    · simp [v, h, hyk]
  let w := upd v k (!(v k))
  have hwk : w k = true := by simp [w, upd, hvk]
  have hwagree : ∀ t : Nat, t ≠ k → v t = w t := by
    intro t htk
    simp [w, upd, htk]
  have hUsame := CircuitTwoBadBridge.gateValue_eq_of_not_synDepends
    c hmin.wf (Nat.lt_trans hu hn) hnotK v w hwagree
  have hvN := hblockedN v hvblock
  have hwN := hblockedN w (hUsame.symm.trans hvblock)
  have hNsame : gateValue c v n = gateValue c w n := hvN.trans hwN.symm
  have houts := circuitOutput_equal_if_unique_reader_gate_value_same
    c hmin.wf hn hkDeg hreadK v w hwagree hNsame
  have htarget := mod40_flips_degree_one_input_when_two_true
    v hi hr hj hk hir hij hik hrj hrk hjk hvi hvr
  have hcomputesV := hmin.computes v
  have hcomputesW := hmin.computes w
  exact htarget (hcomputesV.symm.trans (houts.trans hcomputesW))

private theorem private_xor_other_operand_not_equal_carrier
    (c : Circuit) (hcan : Canonical40 c)
    (hmin : LengthMinimalFor (MOD 3 0 4) c)
    {i r j k u n : Nat} {a b cc bias : Bool}
    (hi : i < 4) (hr : r < 4) (hj : j < 4) (hk : k < 4)
    (hir : i ≠ r) (hij : i ≠ j) (hik : i ≠ k)
    (hrj : r ≠ j) (hrk : r ≠ k) (hjk : j ≠ k)
    (P : PrivateXorInto c j u)
    (hu : u < n) (hn : n < c.length)
    (hUfn : (c.getD u GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hNfn : (c.getD n GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hreadK : gateReads c n (Wire.inp k))
    (hreadU : gateReads c n (Wire.gate u))
    (hkDeg : inpOutDeg c k = 1) :
    False := by
  have hred : GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have hnotK : ¬ SynDepends c k (Wire.gate u) := by
    intro hdep
    have huC : u < c.length := Nat.lt_trans hu hn
    obtain ⟨q, hqu, hqread⟩ :=
      synDepends_gate_has_input_reader c hmin.wf hdep rfl huC
    have hqC : q < c.length := by omega
    have hqn := inp_reader_unique_of_outDeg_one
      c k q n hkDeg hqC hn hqread hreadK
    omega
  rcases hreadK with hKL | hKR
  · rcases hreadU with hUL | hUR
    · have hbad : Wire.inp k = Wire.gate u := hKL.symm.trans hUL
      cases hbad
    · have hblockedN : ∀ z : Nat → Bool,
          gateValue c z u = b → gateValue c z n = cc := by
        intro z hz
        have hlocal := L4R3ReplaceGateAt.runCircuitAux_getD_local
          z [] c hmin.wf hn
        have hvalue : gateValue c z n =
            evalGate (.andLike a b cc) (z k) (gateValue c z u) := by
          simpa only [hNfn, hKL, hUR,
            L4R3ReplaceGateAt.computedWireFrom, List.nil_append,
            getWire, gateValue] using hlocal
        rw [hvalue, hz]
        exact andLike_blocked_right a b cc (z k)
      exact blocked_carrier_output_derivative_impossible
        c hmin hred hi hr hj hk hir hij hik hrj hrk hjk P hu hn hUfn
        hkDeg hnotK (Or.inl hKL) hblockedN
  · rcases hreadU with hUL | hUR
    · have hblockedN : ∀ z : Nat → Bool,
          gateValue c z u = a → gateValue c z n = cc := by
        intro z hz
        have hlocal := L4R3ReplaceGateAt.runCircuitAux_getD_local
          z [] c hmin.wf hn
        have hvalue : gateValue c z n =
            evalGate (.andLike a b cc) (gateValue c z u) (z k) := by
          simpa only [hNfn, hUL, hKR,
            L4R3ReplaceGateAt.computedWireFrom, List.nil_append,
            getWire, gateValue] using hlocal
        rw [hvalue, hz]
        exact andLike_blocked_left a b cc (z k)
      exact blocked_carrier_output_derivative_impossible
        c hmin hred hi hr hj hk hir hij hik hrj hrk hjk P hu hn hUfn
        hkDeg hnotK (Or.inr hKR) hblockedN
    · have hbad : Wire.inp k = Wire.gate u := hKR.symm.trans hUR
      cases hbad

/-- The R1-bad degree-one input from the `p >= 3` frontier has a direct
    AND consumer whose earlier gate operand genuinely depends on the other
    degree-one input. This is the application of the steps 1–3 bridge to
    the actual canonical frontier, including the missing fourth coordinate.
-/
theorem canonical40_p_ge_three_bad_other_operand_depends_on_j
    (c : Circuit) (hcan : Canonical40 c) (hno : NoInputAND c)
    (hp3 : 3 ≤ p c) :
    ∃ i m t u k n j : Nat, ∃ s b : Bool,
      ∃ B : BadWitness c k,
        Nonempty (PrivateXorInto c j u) ∧
        i < 4 ∧
        (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike s ∧
        ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∨
         (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i) ∧
        0 < m ∧ m < t ∧ t < c.length ∧
        BlockedDirectAndAt c i m false ∧
        ReadsGateAt c t m ∧
        (∀ q : Nat, q < c.length → ReadsGateAt c q m → q = t) ∧
        u < m ∧
        (((c.getD m GATE_DEFAULT).lhs = Wire.inp i ∧
          (c.getD m GATE_DEFAULT).rhs = Wire.gate u) ∨
         ((c.getD m GATE_DEFAULT).rhs = Wire.inp i ∧
          (c.getD m GATE_DEFAULT).lhs = Wire.gate u)) ∧
        gateOutDeg c u = 2 ∧
        (c.getD u GATE_DEFAULT).fn = GateFn.xorLike b ∧
        k < 4 ∧ n < c.length ∧ inpOutDeg c k = 1 ∧
        inputHasNonlinearConsumerB c k = true ∧
        IsDirectAndConsumerAt c k n ∧ B.first = n ∧
        j < 4 ∧ i ≠ j ∧ j ≠ k ∧ inpOutDeg c j = 1 ∧
        i ≠ k ∧
        ∃ r g : Nat,
          r < 4 ∧ r ≠ i ∧ r ≠ j ∧ r ≠ k ∧
          g < n ∧ u < g ∧
          (((c.getD n GATE_DEFAULT).lhs = Wire.inp k ∧
            (c.getD n GATE_DEFAULT).rhs = Wire.gate g) ∨
           ((c.getD n GATE_DEFAULT).rhs = Wire.inp k ∧
            (c.getD n GATE_DEFAULT).lhs = Wire.gate g)) ∧
          ∃ x y : Nat → Bool,
            (∀ t : Nat, t ≠ j → x t = y t) ∧
            gateValue c x g ≠ gateValue c y g := by
  obtain ⟨i, m, t, u, k, n, j, s, b, B, P,
      hi, h0fn, h0read, hmPos, hmt, ht,
      hblock, hread, huniq, hum, hshape, hUdeg, hUfn,
      hk, hnLt, hdk, hpk, hdirect, hfirst, hj, hjk, hdj⟩ :=
    canonical40_p_ge_three_good_input_enters_gate0_source
      c hcan hno hp3
  have hmin : LengthMinimalFor (MOD 3 0 4) c :=
    lengthMinimalFor_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have hnInternal : n + 1 < c.length :=
    canonical40_direct_and_not_output c hcan hk hdirect
  obtain ⟨g, hg, hside⟩ :=
    directAnd_other_operand_is_gate_local c hcan hno hdirect
  rcases hdirect with ⟨hnDirect, andA, andB, andCC, hnFn, hnRead⟩
  have hdirect' : IsDirectAndConsumerAt c k n :=
    ⟨hnDirect, andA, andB, andCC, hnFn, hnRead⟩
  have h0lt : 0 < c.length := by
    rw [hcan.1.2.2]
    omega
  have hmReadsI : gateReads c m (Wire.inp i) := by
    rcases hshape with ⟨hL, _hR⟩ | ⟨hR, _hL⟩
    · exact Or.inl hL
    · exact Or.inr hR
  have hiNeJ : i ≠ j := by
    intro hij
    subst j
    have hsame := inp_reader_unique_of_outDeg_one
      c i 0 m hdj h0lt (by omega) (by
        rcases h0read with h | h
        · exact Or.inl h
        · exact Or.inr h) hmReadsI
    omega
  have hiNeK : i ≠ k := by
    intro hik
    subst k
    have hsame := inp_reader_unique_of_outDeg_one
      c i 0 m hdk h0lt (by omega) (by
        rcases h0read with h | h
        · exact Or.inl h
        · exact Or.inr h) hmReadsI
    omega
  have hik : i ≠ k := hiNeK
  obtain ⟨r, hr, hir, hrj, hrk⟩ :=
    fourth_coordinate hi hj hk hiNeJ hiNeK hjk
  have hdep :
      ∃ r g : Nat,
        r < 4 ∧ r ≠ i ∧ r ≠ j ∧ r ≠ k ∧
        g < n ∧ u < g ∧
        ((((c.getD n GATE_DEFAULT).lhs = Wire.inp k ∧
           (c.getD n GATE_DEFAULT).rhs = Wire.gate g) ∨
          ((c.getD n GATE_DEFAULT).rhs = Wire.inp k ∧
           (c.getD n GATE_DEFAULT).lhs = Wire.gate g))) ∧
        ∃ x y : Nat → Bool,
          (∀ t : Nat, t ≠ j → x t = y t) ∧
          gateValue c x g ≠ gateValue c y g := by
    rcases hside with hleft | hright
    · rcases hleft with ⟨hnL, hnR⟩
      obtain ⟨x, y, hxy, hdiff⟩ :=
        canonical40_other_and_operand_depends_on_j
          c hmin hi hr hj hk hiNeJ hiNeK hir.symm hjk hrj.symm hrk.symm
          hnLt hnInternal hnFn hnL hnR hg hdk
      have hnotBelow : ¬ g < u := by
        intro hgu
        exact dependent_gate_not_before_private_xor_into
          c hmin.wf (Classical.choice P) (by omega) hnLt hUfn hnFn
          (Or.inr hnR) x y hxy hdiff hgu
      have hnotEqual : g ≠ u := by
        intro hgu
        subst g
        exact private_xor_other_operand_not_equal_carrier
          c hcan hmin hi hr hj hk hir.symm hiNeJ hiNeK
          hrj hrk hjk (Classical.choice P) (by omega) hnLt hUfn hnFn
          (Or.inl hnL) (Or.inr hnR) hdk
      have huLtG : u < g := by omega
      exact ⟨r, g, hr, hir, hrj, hrk, hg, huLtG,
        Or.inl ⟨hnL, hnR⟩,
        x, y, hxy, hdiff⟩
    · rcases hright with ⟨hnR, hnL⟩
      obtain ⟨x, y, hxy, hdiff⟩ :=
        canonical40_other_and_operand_depends_on_j_right
          c hmin hi hr hj hk hiNeJ hiNeK hir.symm hjk hrj.symm hrk.symm
          hnLt hnInternal hnFn hnL hnR hg hdk
      have hnotBelow : ¬ g < u := by
        intro hgu
        exact dependent_gate_not_before_private_xor_into
          c hmin.wf (Classical.choice P) (by omega) hnLt hUfn hnFn
          (Or.inl hnL) x y hxy hdiff hgu
      have hnotEqual : g ≠ u := by
        intro hgu
        subst g
        exact private_xor_other_operand_not_equal_carrier
          c hcan hmin hi hr hj hk hir.symm hiNeJ hiNeK
          hrj hrk hjk (Classical.choice P) (by omega) hnLt hUfn hnFn
          (Or.inr hnR) (Or.inl hnL) hdk
      have huLtG : u < g := by omega
      exact ⟨r, g, hr, hir, hrj, hrk, hg, huLtG,
        Or.inr ⟨hnR, hnL⟩,
        x, y, hxy, hdiff⟩
  exact ⟨i, m, t, u, k, n, j, s, b, B, P,
    hi, h0fn, h0read, hmPos, hmt, ht,
    hblock, hread, huniq, hum, hshape, hUdeg, hUfn,
    hk, hnLt, hdk, hpk, hdirect', hfirst, hj, hiNeJ, hjk, hdj, hiNeK,
    hdep⟩

private theorem inputHasNonlinearConsumerB_exists_direct_local
    {c : Circuit} {i : Nat}
    (h : inputHasNonlinearConsumerB c i = true) :
    ∃ m : Nat, IsDirectAndConsumerAt c i m := by
  unfold inputHasNonlinearConsumerB at h
  rw [List.any_eq_true] at h
  obtain ⟨m, hmMem, hmHit⟩ := h
  have hm : m < c.length := by simpa using hmMem
  rw [Bool.and_eq_true] at hmHit
  have hmHit' :
      isAndGateB (c.getD m GATE_DEFAULT) = true ∧
      gateReadsInputB (c.getD m GATE_DEFAULT) i = true := by
    simpa only [List.getD_eq_getElem?_getD] using hmHit
  cases hfn : (c.getD m GATE_DEFAULT).fn with
  | xorLike bias =>
      have hnot : isAndGateB (c.getD m GATE_DEFAULT) = false := by
        unfold isAndGateB
        rw [hfn]
      rw [hnot] at hmHit'
      cases hmHit'.1
  | andLike a b cc =>
      have hread := hmHit'.2
      have href : refsInpB (c.getD m GATE_DEFAULT) i = true := by
        rw [← L4SixGateActualSlack.gateReadsInputB_eq_refsInpB]
        exact hread
      have hside :
          (c.getD m GATE_DEFAULT).lhs = Wire.inp i ∨
          (c.getD m GATE_DEFAULT).rhs = Wire.inp i := by
        simpa [refsInpB] using href
      exact ⟨m, ⟨hm, a, b, cc, hfn, hside⟩⟩

private theorem p_le_two_of_two_inputs_no_direct_and_local
    (c : Circuit) {i j : Nat}
    (hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (hpi : inputHasNonlinearConsumerB c i = false)
    (hpj : inputHasNonlinearConsumerB c j = false) :
    p c ≤ 2 := by
  let xs := List.range 4
  have hiFalse : i ∈ xs.filter
      (fun k => !(inputHasNonlinearConsumerB c k)) := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hi, by simp [hpi]⟩
  have hjFalse : j ∈ xs.filter
      (fun k => !(inputHasNonlinearConsumerB c k)) := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hj, by simp [hpj]⟩
  have hfalse :
      2 ≤ (xs.filter
        (fun k => !(inputHasNonlinearConsumerB c k))).length :=
    L4R1Counting.list_length_ge_two_of_mem_ne hiFalse hjFalse hij
  have hpart :
      (xs.filter (inputHasNonlinearConsumerB c)).length +
        (xs.filter
          (fun k => !(inputHasNonlinearConsumerB c k))).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        cases hpx : inputHasNonlinearConsumerB c x <;>
          simp [hpx] <;> omega
  have hlenXs : xs.length = 4 := by simp [xs]
  have htrue :
      (xs.filter (inputHasNonlinearConsumerB c)).length ≤ 2 := by
    omega
  simpa [L4Parity.p, xs] using htrue

private theorem privateXorInto_input_has_no_direct_and
    (c : Circuit) (hwf : WF c)
    {j u : Nat} (P : PrivateXorInto c j u)
    (huDeg : gateOutDeg c u = 2)
    (hUxor : ∃ b : Bool,
      (c.getD u GATE_DEFAULT).fn = GateFn.xorLike b) :
    inputHasNonlinearConsumerB c j = false := by
  cases hflag : inputHasNonlinearConsumerB c j with
  | false => rfl
  | true =>
      obtain ⟨q, hq⟩ := inputHasNonlinearConsumerB_exists_direct_local hflag
      rcases hq with ⟨hqLt, a, b, cc, hqFn, hqRead⟩
      have hqInput : gateReads c q (Wire.inp j) := by
        rcases hqRead with h | h
        · exact Or.inl h
        · exact Or.inr h
      have hclosed :=
        CircuitTwoBadBridge.PrivateXorPath.input_reader_closed
          c hwf P.carrier_path
          (L4R4TwoInputGate.lt_of_gateOutDeg_pos
            c hwf u (by omega))
          (show gateReads c u P.carrier from P.carrier_operand)
          P.input_deg1 hqLt hqInput
      rcases hclosed with hqu | hpath
      · subst q
        rcases hUxor with ⟨bias, hUfn⟩
        rw [hUfn] at hqFn
        cases hqFn
      · obtain ⟨bias, hpathFn, _hpathDeg⟩ :=
          L4R1Paths.hasGate_is_private_xor hpath
        rw [hpathFn] at hqFn
        cases hqFn

private theorem distinct_direct_and_readers_have_distinct_gates
    (c : Circuit) (hno : NoInputAND c)
    {i j m q : Nat} (hij : i ≠ j)
    (hm : IsDirectAndConsumerAt c i m)
    (hq : IsDirectAndConsumerAt c j q) :
    q ≠ m := by
  intro heq
  subst q
  rcases hm with ⟨hmLt, a, b, cc, hmFn, hmRead⟩
  rcases hq with ⟨_hqLt, a', b', cc', hqFn, hqRead⟩
  rw [hmFn] at hqFn
  cases hqFn
  rcases hmRead with hiL | hiR
  · rcases hqRead with hjL | hjR
    · have heq : Wire.inp i = Wire.inp j := hiL.symm.trans hjL
      injection heq with hindex
      exact hij hindex
    · exact noInputAND_forbids_primary_primary_and_local
        c hno hmLt hmFn hiL hjR
  · rcases hqRead with hjL | hjR
    · exact noInputAND_forbids_primary_primary_and_local
        c hno hmLt hmFn hjL hiR
    · have heq : Wire.inp i = Wire.inp j := hiR.symm.trans hjR
      injection heq with hindex
      exact hij hindex

private theorem privateXorPath_terminal_shape
    {c : Circuit} {j : Nat} {w : Wire}
    (P : PrivateXorPath c j w) :
    w = Wire.inp j ∨ ∃ q : Nat, w = Wire.gate q := by
  cases P with
  | input => exact Or.inl rfl
  | @gate_l q bit hfn hprivate hsub => exact Or.inr ⟨q, rfl⟩
  | @gate_r q bit hfn hprivate hsub => exact Or.inr ⟨q, rfl⟩

private theorem branching_source_not_gate_zero_local
    (c : Circuit) (hcan : Canonical40 c) (hno : NoInputAND c)
    (hp3 : 3 ≤ p c)
    {i j m u : Nat} {s : Bool}
    (hij : i ≠ j)
    (h0fn : (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike s)
    (h0read :
      (c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∨
      (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i)
    (hm : BlockedDirectAndAt c i m false)
    (hshape :
      ((c.getD m GATE_DEFAULT).lhs = Wire.inp i ∧
       (c.getD m GATE_DEFAULT).rhs = Wire.gate u) ∨
      ((c.getD m GATE_DEFAULT).rhs = Wire.inp i ∧
       (c.getD m GATE_DEFAULT).lhs = Wire.gate u))
    (huDeg : gateOutDeg c u = 2)
    (P : PrivateXorInto c j u) :
    u ≠ 0 := by
  intro hu0
  subst u
  have hred : GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have h0lt : 0 < c.length := by
    rw [hcan.1.2.2]
    omega
  obtain ⟨hsrcL, hsrcR, _hne⟩ :=
    graphReduced4_sources_valid_distinct c hcan.1.1 hred h0lt
  have hleftInput :
      ∃ v : Nat, v < 4 ∧
        (c.getD 0 GATE_DEFAULT).lhs = Wire.inp v := by
    rcases source4Before_input_or_gate_local hsrcL with h | h
    · exact h
    · rcases h with ⟨q, hq, _hwire⟩
      omega
  have hrightInput :
      ∃ v : Nat, v < 4 ∧
        (c.getD 0 GATE_DEFAULT).rhs = Wire.inp v := by
    rcases source4Before_input_or_gate_local hsrcR with h | h
    · exact h
    · rcases h with ⟨q, hq, _hwire⟩
      omega
  obtain ⟨vL, _hvL, h0L⟩ := hleftInput
  obtain ⟨vR, _hvR, h0R⟩ := hrightInput
  have hcarrierInput : ∃ v : Nat, P.carrier = Wire.inp v := by
    rcases P.carrier_operand with h | h
    · exact ⟨vL, h.symm.trans h0L⟩
    · exact ⟨vR, h.symm.trans h0R⟩
  have hcarrier : P.carrier = Wire.inp j := by
    rcases privateXorPath_terminal_shape P.carrier_path with hin | ⟨q, hgate⟩
    · exact hin
    · obtain ⟨v, hv⟩ := hcarrierInput
      rw [hgate] at hv
      cases hv
  have h0shape :
      ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∧
       (c.getD 0 GATE_DEFAULT).rhs = Wire.inp j) ∨
      ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp j ∧
       (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i) := by
    rcases h0read with hreadL | hreadR
    · rcases P.carrier_operand with hcarL | hcarR
      · have heq : Wire.inp i = Wire.inp j :=
          hreadL.symm.trans (hcarL.trans hcarrier)
        have hindices : i = j := by injection heq
        exact False.elim (hij hindices)
      · exact Or.inl ⟨hreadL, hcarR.trans hcarrier⟩
    · rcases P.carrier_operand with hcarL | hcarR
      · exact Or.inr ⟨hcarL.trans hcarrier, hreadR⟩
      · have heq : Wire.inp i = Wire.inp j :=
          hreadR.symm.trans (hcarR.trans hcarrier)
        have hindices : i = j := by injection heq
        exact False.elim (hij hindices)
  have h0sem : ∀ x : Nat → Bool,
      computedWireFrom x [] c (.gate 0) =
        evalGate (.xorLike s) (x i) (x j) := by
    intro x
    have heval := computedWireFrom_gate_eval
      c hcan.1.1 x (p := 0) (by rw [hcan.1.2.2]; omega)
    rw [h0fn] at heval
    rcases h0shape with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · rw [hL, hR] at heval
      simpa only [computedWireFrom, getWire] using heval
    · rw [hL, hR] at heval
      simpa only [computedWireFrom, getWire, evalGate,
        Bool.xor_comm] using heval
  have hBX : BX c = 1 :=
    (canonical40_p_ge_three_exact_profile c hcan hno hp3).2.1
  rcases hm with ⟨hmLt, a, b, cc, hmFn, _hmRead⟩
  have hm0shape :
      ((c.getD m GATE_DEFAULT).lhs = Wire.inp i ∧
       (c.getD m GATE_DEFAULT).rhs = Wire.gate 0) ∨
      ((c.getD m GATE_DEFAULT).lhs = Wire.gate 0 ∧
       (c.getD m GATE_DEFAULT).rhs = Wire.inp i) := by
    rcases hshape with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.2, h.1⟩
  exact canonical40_gate0_branching_collision_impossible
    c hcan hmLt hBX h0fn huDeg h0sem hmFn hm0shape

private theorem residual_positions_local
    {u m n q g : Nat}
    (hu : 0 < u) (hum : u < m) (hug : u < g) (hgn : g < n)
    (hqPos : 0 < q)
    (hmn : m ≠ n) (hmq : m ≠ q) (hnq : n ≠ q)
    (hun : u ≠ n) (huq : u ≠ q)
    (huLt : u < 5) (hmLt : m < 5) (hnLt : n < 5)
    (hqLt : q < 5) (hgLt : g < 5) :
    (g = q → u = 1) ∧
      (g = m → (u = 1 ∨ (u = 2 ∧ q = 1 ∧ m = 3 ∧ n = 4))) := by
  constructor
  · intro hgq
    omega
  · intro hgm
    omega

private theorem list_length_two_has_other
    {α : Type} {xs : List α}
    (hlen : xs.length = 2) (hnodup : xs.Nodup)
    {a : α} (ha : a ∈ xs) :
    ∃ b : α, b ∈ xs ∧ b ≠ a := by
  cases xs with
  | nil => simp at hlen
  | cons b xs =>
      cases xs with
      | nil => simp at hlen
      | cons d xs =>
          cases xs with
          | nil =>
              have hbd : b ≠ d := by simpa using hnodup
              have ha' : a = b ∨ a = d := by simpa using ha
              rcases ha' with hab | had
              · subst a
                exact ⟨d, by simp, hbd.symm⟩
              · subst a
                exact ⟨b, by simp, hbd⟩
          | cons e xs => simp at hlen

private theorem second_gate_reader_of_outdeg_two
    (c : Circuit) {u m : Nat}
    (hmLt : m < c.length)
    (hUdeg : gateOutDeg c u = 2)
    (hmRead : gateReads c m (Wire.gate u)) :
    ∃ e : Nat, e ≠ m ∧ e < c.length ∧
      gateReads c e (Wire.gate u) := by
  let xs := L4FormulaUnrollBridge.readersOfWire c (.gate u)
  have hlen : xs.length = 2 := by
    simpa [xs, L4FormulaUnrollBridge.readers_gate_length_eq_outDeg] using hUdeg
  have hnodup : xs.Nodup := by
    dsimp [xs, L4FormulaUnrollBridge.readersOfWire]
    exact List.Sublist.nodup List.filter_sublist List.nodup_range
  have hmRef :
      refsWireB (c.getD m GATE_DEFAULT) (.gate u) = true := by
    unfold refsWireB
    rcases hmRead with h | h
    · rw [h]
      simp
    · rw [h]
      simp
  have hmMem : m ∈ xs := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hmLt, hmRef⟩
  obtain ⟨e, heMem, hem⟩ := list_length_two_has_other hlen hnodup hmMem
  have heData :
      e < c.length ∧
        refsWireB (c.getD e GATE_DEFAULT) (.gate u) = true := by
    simpa [xs, L4FormulaUnrollBridge.readersOfWire] using heMem
  have heRead : gateReads c e (Wire.gate u) := by
    simpa [gateReads, refsWireB] using heData.2
  exact ⟨e, hem, heData.1, heRead⟩

private theorem input_reader_mem_local
    (c : Circuit) {i p : Nat}
    (hp : p < c.length)
    (hread : gateReads c p (Wire.inp i)) :
    p ∈ L4FormulaUnrollBridge.readersOfWire c (Wire.inp i) := by
  apply List.mem_filter.mpr
  have href : refsWireB (c.getD p GATE_DEFAULT) (Wire.inp i) = true := by
    unfold refsWireB
    rcases hread with h | h
    · rw [h]
      simp
    · rw [h]
      simp
  exact ⟨List.mem_range.mpr hp, href⟩

private theorem internal_five_slots_cover_local
    {u m n q x : Nat}
    (hu : 0 < u) (hm : 0 < m) (hn : 0 < n) (hq : 0 < q)
    (hum : u ≠ m) (hun : u ≠ n) (huq : u ≠ q)
    (hmn : m ≠ n) (hmq : m ≠ q) (hnq : n ≠ q)
    (huLt : u < 5) (hmLt : m < 5) (hnLt : n < 5) (hqLt : q < 5)
    (hx : x < 5) :
    x = 0 ∨ x = u ∨ x = m ∨ x = n ∨ x = q := by
  omega

/-- The exact `p = 3` frontier forces its fourth primary input to have a
    direct AND consumer as well. That consumer is distinct from the already
    identified consumers of the mixed input and the bad input, since sharing
    either gate would create a forbidden primary-primary AND. -/
theorem canonical40_p_ge_three_fourth_input_direct_and
    (c : Circuit) (hcan : Canonical40 c) (hno : NoInputAND c)
    (hp3 : 3 ≤ p c) :
    ∃ i m t u k n j r g q e : Nat, ∃ s b : Bool,
      i < 4 ∧ j < 4 ∧ k < 4 ∧ r < 4 ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ r ≠ i ∧ r ≠ j ∧ r ≠ k ∧
      (c.getD 0 GATE_DEFAULT).fn = GateFn.xorLike s ∧
      ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∨
       (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i) ∧
      0 < m ∧ m < t ∧ t < c.length ∧
      BlockedDirectAndAt c i m false ∧
      0 < u ∧
      ReadsGateAt c t m ∧
      (∀ q : Nat, q < c.length → ReadsGateAt c q m → q = t) ∧
      u < m ∧
      (((c.getD m GATE_DEFAULT).lhs = Wire.inp i ∧
        (c.getD m GATE_DEFAULT).rhs = Wire.gate u) ∨
       ((c.getD m GATE_DEFAULT).rhs = Wire.inp i ∧
        (c.getD m GATE_DEFAULT).lhs = Wire.gate u)) ∧
      gateOutDeg c u = 2 ∧
      (c.getD u GATE_DEFAULT).fn = GateFn.xorLike b ∧
      n < c.length ∧ inpOutDeg c k = 1 ∧
      IsDirectAndConsumerAt c k n ∧ inpOutDeg c j = 1 ∧
      inputHasNonlinearConsumerB c j = false ∧ p c = 3 ∧
      u < g ∧ g < n ∧
      (((c.getD n GATE_DEFAULT).lhs = Wire.inp k ∧
        (c.getD n GATE_DEFAULT).rhs = Wire.gate g) ∨
       ((c.getD n GATE_DEFAULT).rhs = Wire.inp k ∧
        (c.getD n GATE_DEFAULT).lhs = Wire.gate g)) ∧
      (∃ x y : Nat → Bool,
        (∀ z : Nat, z ≠ j → x z = y z) ∧
        gateValue c x g ≠ gateValue c y g) ∧
      Nonempty (PrivateXorInto c j u) ∧
      IsDirectAndConsumerAt c r q ∧ q ≠ m ∧ q ≠ n ∧ m ≠ n ∧
      e ≠ m ∧ e < c.length ∧ gateReads c e (Wire.gate u) ∧
      inpOutDeg c i = 2 ∧ inpOutDeg c r = 2 ∧
      (∀ v, v + 1 < c.length → v ≠ u → gateOutDeg c v = 1) ∧
      q + 1 < c.length ∧ (g = m ∨ g = q) ∧
      (g = q → u = 1) ∧
      (g = m → (u = 1 ∨ (u = 2 ∧ q = 1 ∧ m = 3 ∧ n = 4))) := by
  obtain ⟨i, m, t, u, k, n, j, s, b, B, P,
      hi, h0fn, h0read, hmPos, hmt, ht,
      hblock, hread, huniq, hum, hshape, hUdeg, hUfn,
      hk, hnLt, hdk, hpk, hdirect, hfirst, hj, hiNeJ, hjk, hdj, hiNeK,
      hdep⟩ :=
    canonical40_p_ge_three_bad_other_operand_depends_on_j
      c hcan hno hp3
  rcases hdep with ⟨r, g, hr, hir, hrj, hrk, hg, hug, hNg, hvariation⟩
  have Pj : PrivateXorInto c j u := Classical.choice P
  have huNe0 : u ≠ 0 :=
    branching_source_not_gate_zero_local
      c hcan hno hp3 hiNeJ h0fn h0read hblock hshape hUdeg Pj
  have huPos : 0 < u := by omega
  have hflagJ : inputHasNonlinearConsumerB c j = false :=
    privateXorInto_input_has_no_direct_and
      c hcan.1.1 Pj hUdeg ⟨b, hUfn⟩
  have hpExact : p c = 3 :=
    (canonical40_p_ge_three_exact_profile c hcan hno hp3).2.2
  have hflagR : inputHasNonlinearConsumerB c r = true := by
    cases hrFlag : inputHasNonlinearConsumerB c r with
    | false =>
        have hpLe2 := p_le_two_of_two_inputs_no_direct_and_local
          c hj hr hrj.symm hflagJ hrFlag
        omega
    | true => rfl
  obtain ⟨q, hq⟩ :=
    inputHasNonlinearConsumerB_exists_direct_local hflagR
  have hmDirect : IsDirectAndConsumerAt c i m := hblock.isDirect
  have hmReadsU : gateReads c m (Wire.gate u) := by
    rcases hshape with ⟨_, hU⟩ | ⟨_, hU⟩
    · exact Or.inr hU
    · exact Or.inl hU
  obtain ⟨e, heNeM, heLt, heReadsU⟩ :=
    second_gate_reader_of_outdeg_two c hblock.1 hUdeg hmReadsU
  have hqm : q ≠ m :=
    distinct_direct_and_readers_have_distinct_gates
      c hno (i := i) (j := r) (m := m) (q := q)
      hir.symm hmDirect hq
  have hqn : q ≠ n :=
    distinct_direct_and_readers_have_distinct_gates
      c hno (i := k) (j := r) (m := n) (q := q)
      hrk.symm hdirect hq
  have hnm : n ≠ m :=
    distinct_direct_and_readers_have_distinct_gates
      c hno (i := i) (j := k) (m := m) (q := n)
      hiNeK hmDirect hdirect
  have hmn : m ≠ n := by
    intro heq
    exact hnm heq.symm

  have hred : GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have hzero : QActual 4 c = 0 :=
    (sixGate_actual_zero_slack 0 (by omega) c hcan.1).2.1
  have h0ReadsI : gateReads c 0 (Wire.inp i) := by
    rcases h0read with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hmReadsI : gateReads c m (Wire.inp i) := by
    rcases hmDirect with ⟨_, _, _, _, _, hread⟩
    exact hread
  have h0Mem := input_reader_mem_local c (by omega) h0ReadsI
  have hmMem := input_reader_mem_local c hblock.1 hmReadsI
  have hiLower : 2 ≤ inpOutDeg c i := by
    have hlen : 2 ≤
        (L4FormulaUnrollBridge.readersOfWire c (Wire.inp i)).length :=
      L4R1Counting.list_length_ge_two_of_mem_ne hmMem h0Mem (by omega)
    simpa only [L4FormulaUnrollBridge.readers_input_length_eq_outDeg] using hlen
  have hiUpper : inpOutDeg c i ≤ 2 :=
    inputOutDeg_le_two_of_QActual_zero 4 c hzero hi
  have hiDeg : inpOutDeg c i = 2 := by omega

  have hrPos : 0 < inpOutDeg c r := hred.inputs_live r hr
  have hrUpper : inpOutDeg c r ≤ 2 :=
    inputOutDeg_le_two_of_QActual_zero 4 c hzero hr
  have hrNotOne : inpOutDeg c r ≠ 1 := by
    intro hrd1
    let xs := (List.range 4).filter
      (fun v => decide (inpOutDeg c v = 1))
    have hjMem : j ∈ xs := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr hj, by simp [hdj]⟩
    have hkMem : k ∈ xs := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr hk, by simp [hdk]⟩
    have hrMem : r ∈ xs := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr hr, by simp [hrd1]⟩
    have hthree : 3 ≤ xs.length :=
      L4R1Counting.list_length_ge_three_of_mem_pairwise
        hjMem hkMem hrMem hjk hrj.symm hrk.symm
    have hlen : xs.length = 2 := by
      simpa [xs, d1] using
        (canonical40_p_ge_three_exact_profile c hcan hno hp3).1
    omega
  have hrDeg : inpOutDeg c r = 2 := by omega

  have hBX : BX c = 1 :=
    (canonical40_p_ge_three_exact_profile c hcan hno hp3).2.1
  have huLt : u < c.length := by omega
  have hotherGateDeg :
      ∀ v, v + 1 < c.length → v ≠ u → gateOutDeg c v = 1 := by
    intro v hv hvu
    exact L4R4ThreeLeafD1Two.canonical40_other_internal_gate_outDeg_one
      c hcan u huLt hUfn (by omega) hBX hv hvu

  have hqInternal : q + 1 < c.length :=
    canonical40_direct_and_not_output c hcan hr hq
  have hnInternal : n + 1 < c.length :=
    canonical40_direct_and_not_output c hcan hk hdirect
  have hdirectParts := hdirect
  have hqParts := hq
  rcases hmDirect with ⟨_, am, bm, cm, hMfn, _⟩
  rcases hdirectParts with ⟨hnLt', an, bn, cn, hNfn, hNread⟩
  rcases hqParts with ⟨hqLt', aq, bq, cq, hQfn, hQread⟩
  have hNdirectFinal : IsDirectAndConsumerAt c k n :=
    ⟨hnLt', an, bn, cn, hNfn, hNread⟩
  have hQdirectFinal : IsDirectAndConsumerAt c r q :=
    ⟨hqLt', aq, bq, cq, hQfn, hQread⟩
  have hgIsMOrQ : g = m ∨ g = q := by
    by_cases hgm : g = m
    · exact Or.inl hgm
    · by_cases hgq : g = q
      · exact Or.inr hgq
      · have hslots : False := by
          have h0u : 0 ≠ u := by omega
          have h0m : 0 ≠ m := by omega
          have h0n : 0 ≠ n := by
            intro heq
            have hNfnZero : (c.getD 0 GATE_DEFAULT).fn =
                GateFn.andLike an bn cn := by
              simpa [heq.symm] using hNfn
            rw [h0fn] at hNfnZero
            cases hNfnZero
          have h0q : 0 ≠ q := by
            intro heq
            subst q
            rw [h0fn] at hQfn
            cases hQfn
          have h0g : 0 ≠ g := by omega
          have hum : u ≠ m := by
            intro heq
            subst m
            rw [hUfn] at hMfn
            cases hMfn
          have hun : u ≠ n := by
            intro heq
            have hNfnU : (c.getD u GATE_DEFAULT).fn =
                GateFn.andLike an bn cn := by
              simpa [heq.symm] using hNfn
            rw [hUfn] at hNfnU
            cases hNfnU
          have huq : u ≠ q := by
            intro heq
            subst q
            rw [hUfn] at hQfn
            cases hQfn
          have hug : u ≠ g := by omega
          have hmq : m ≠ q := by
            intro heq
            exact hqm heq.symm
          have hmg : m ≠ g := by
            intro heq
            exact hgm heq.symm
          have hng : n ≠ g := by omega
          have hqg : q ≠ g := by
            intro heq
            exact hgq heq.symm
          have hlen : c.length = 6 := hcan.1.2.2
          have h0lt : 0 < 5 := by omega
          have hult : u < 5 := by omega
          have hmlt : m < 5 := by omega
          have hnlt5 : n < 5 := by omega
          have hqlt : q < 5 := by omega
          have hglt5 : g < 5 := by omega
          omega
        exact False.elim hslots

  have hqPos : 0 < q := by
    have hqNe0 : q ≠ 0 := by
      intro heq
      subst q
      rw [h0fn] at hQfn
      cases hQfn
    omega
  have hun : u ≠ n := by
    intro heq
    have hNfnU : (c.getD u GATE_DEFAULT).fn =
        GateFn.andLike an bn cn := by
      simpa [heq.symm] using hNfn
    rw [hUfn] at hNfnU
    cases hNfnU
  have huq : u ≠ q := by
    intro heq
    have hQfnU : (c.getD u GATE_DEFAULT).fn =
        GateFn.andLike aq bq cq := by
      simpa [heq.symm] using hQfn
    rw [hUfn] at hQfnU
    cases hQfnU
  have hmq : m ≠ q := by
    intro heq
    exact hqm heq.symm
  have hnq : n ≠ q := by
    intro heq
    exact hqn heq.symm
  have hlen6 : c.length = 6 := hcan.1.2.2
  have huLt5 : u < 5 := by omega
  have hmLt5 : m < 5 := by omega
  have hnLt5 : n < 5 := by omega
  have hqLt5 : q < 5 := by omega
  have hgLt5 : g < 5 := by omega
  have hindexCases := residual_positions_local
    huPos hum hug hg hqPos hmn hmq hnq hun huq
    huLt5 hmLt5 hnLt5 hqLt5 hgLt5

  exact ⟨i, m, t, u, k, n, j, r, g, q, e, s, b,
    hi, hj, hk, hr, hiNeJ, hiNeK, hjk, hir, hrj, hrk,
    h0fn, h0read, hmPos, hmt, ht, hblock, huPos, hread, huniq, hum,
    hshape, hUdeg, hUfn, hnLt, hdk, hNdirectFinal, hdj, hflagJ, hpExact,
    hug, hg, hNg, hvariation, ⟨Pj⟩, hQdirectFinal, hqm, hqn, hmn,
    heNeM, heLt, heReadsU, hiDeg, hrDeg, hotherGateDeg,
    hqInternal, hgIsMOrQ, hindexCases.1, hindexCases.2⟩

/-- Preserve the original frontier witnesses while adding the actual source
    gate and operand orientation of `q`. -/
theorem canonical40_p_ge_three_fourth_and_source_slot_full
    (c : Circuit) (hcan : Canonical40 c) (hno : NoInputAND c)
    (hp3 : 3 ≤ p c) :
    ∃ i m t u k n j r g q e v : Nat, ∃ s b : Bool,
      i < 4 ∧ j < 4 ∧ k < 4 ∧ r < 4 ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      r ≠ i ∧ r ≠ j ∧ r ≠ k ∧
      (c.getD 0 GATE_DEFAULT).fn =
        GateFn.xorLike s ∧
      ((c.getD 0 GATE_DEFAULT).lhs = Wire.inp i ∨
       (c.getD 0 GATE_DEFAULT).rhs = Wire.inp i) ∧
      0 < m ∧ m < t ∧ t < c.length ∧
      BlockedDirectAndAt c i m false ∧
      ReadsGateAt c t m ∧
      (∀ z : Nat,
        z < c.length →
        ReadsGateAt c z m →
        z = t) ∧
      0 < u ∧ u < m ∧
      (((c.getD m GATE_DEFAULT).lhs = Wire.inp i ∧
        (c.getD m GATE_DEFAULT).rhs = Wire.gate u) ∨
       ((c.getD m GATE_DEFAULT).rhs = Wire.inp i ∧
        (c.getD m GATE_DEFAULT).lhs = Wire.gate u)) ∧
      gateOutDeg c u = 2 ∧
      (c.getD u GATE_DEFAULT).fn =
        GateFn.xorLike b ∧
      inpOutDeg c k = 1 ∧
      inpOutDeg c j = 1 ∧
      inpOutDeg c i = 2 ∧
      inpOutDeg c r = 2 ∧
      IsDirectAndConsumerAt c k n ∧
      IsDirectAndConsumerAt c r q ∧
      u < g ∧ g < n ∧
      (((c.getD n GATE_DEFAULT).lhs = Wire.inp k ∧
        (c.getD n GATE_DEFAULT).rhs = Wire.gate g) ∨
       ((c.getD n GATE_DEFAULT).rhs = Wire.inp k ∧
        (c.getD n GATE_DEFAULT).lhs = Wire.gate g)) ∧
      Nonempty (PrivateXorInto c j u) ∧
      e ≠ m ∧ e < c.length ∧ gateReads c e (Wire.gate u) ∧
      v < q ∧
      (((c.getD q GATE_DEFAULT).lhs = Wire.inp r ∧
        (c.getD q GATE_DEFAULT).rhs = Wire.gate v) ∨
       ((c.getD q GATE_DEFAULT).rhs = Wire.inp r ∧
        (c.getD q GATE_DEFAULT).lhs = Wire.gate v)) ∧
      (v = 0 ∨ v = u ∨ v = m ∨ v = n) ∧
      m ≠ n ∧ m ≠ q ∧ q ≠ n ∧
      q + 1 < c.length ∧
      (∀ z,
        z + 1 < c.length →
        z ≠ u →
        gateOutDeg c z = 1) ∧
      (g = m ∨ g = q) ∧
      (g = q → u = 1) ∧
      (g = m → (u = 1 ∨ (u = 2 ∧ q = 1 ∧ m = 3 ∧ n = 4))) := by
  obtain
    ⟨i, m, t, u, k, n, j, r, g, q, e, s, b,
      hi, hj, hk, hr,
      hij, hik, hjk, hri, hrj, hrk,
      h0fn, h0read,
      hmPos, hmt, ht,
      hblock, huPos, hread, huniq,
      hum, hshape, hUdeg, hUfn,
      _hnLt, hdk, hNdirect, hdj, _hflagJ, _hpExact,
      hug, hgn, hNshape,
      _hvariation, hPj, hQdirect,
      hqm, hqn, hmn,
      heNeM, heLt, heReadsU,
      hiDeg, hrDeg, hotherGateDeg,
      hqInternal, hgIsMOrQ, hgQIndex, hgMIndex⟩ :=
    canonical40_p_ge_three_fourth_input_direct_and
      c hcan hno hp3

  have huNeQ : u ≠ q := by
    intro heq
    subst q
    rcases hQdirect with
      ⟨_, aq, bq, cq, hQfn, _⟩
    rw [hUfn] at hQfn
    cases hQfn

  obtain ⟨v, hvq, hQshape⟩ :=
    directAnd_other_operand_is_gate_local
      c hcan hno hQdirect

  have hqNeN : q ≠ n := hqn
  have huNeN : u ≠ n := by
    intro heq
    rcases hNdirect with ⟨_, an, bn, cn, hNfn, _⟩
    have hNfnU : (c.getD u GATE_DEFAULT).fn =
        GateFn.andLike an bn cn := by
      simpa [heq.symm] using hNfn
    rw [hUfn] at hNfnU
    cases hNfnU
  have hnInternal : n + 1 < c.length :=
    canonical40_direct_and_not_output c hcan hk hNdirect
  have hvCase : v = 0 ∨ v = u ∨ v = m ∨ v = n := by
    have hlen6 : c.length = 6 := hcan.1.2.2
    have hslot := internal_five_slots_cover_local
      (u := u) (m := m) (n := n) (q := q) (x := v)
      huPos hmPos (by omega) (by omega)
      (by omega) huNeN huNeQ hmn hqm.symm hqNeN.symm
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases hslot with h0 | hu | hm | hn | hq
    · exact Or.inl h0
    · exact Or.inr (Or.inl hu)
    · exact Or.inr (Or.inr (Or.inl hm))
    · exact Or.inr (Or.inr (Or.inr hn))
    · omega
  exact
    ⟨i, m, t, u, k, n, j, r, g, q, e, v, s, b,
      hi, hj, hk, hr,
      hij, hik, hjk, hri, hrj, hrk,
      h0fn, h0read,
      hmPos, hmt, ht,
      hblock, hread, huniq,
      huPos, hum, hshape, hUdeg, hUfn,
      hdk, hdj, hiDeg, hrDeg,
      hNdirect, hQdirect,
      hug, hgn, hNshape,
      hPj,
      heNeM, heLt, heReadsU,
      hvq, hQshape, hvCase,
      hmn, hqm.symm, hqNeN,
      hqInternal, hotherGateDeg,
      hgIsMOrQ, hgQIndex, hgMIndex⟩

end L4Parity
