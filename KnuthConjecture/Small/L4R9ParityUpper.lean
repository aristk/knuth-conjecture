import KnuthConjecture.Small.L4ParityReadOnce
import KnuthConjecture.Small.L4R9ListCore
import KnuthConjecture.Small.L4SixGateActualSlack

set_option autoImplicit false
namespace L4R9ParityUpper
open L4Parity
open L4ParityReadOnce
open L4ActualGraphCounts
open L4GraphReducedMinimal
open L4MODGraphProfile
open L4R9ListCore
open R1Star

/-- A wire is read by an andLike gate. -/
def NonlinearReader (c : Circuit) (w : Wire) : Prop :=
  ∃ q : Nat, q < c.length ∧
    (∃ a b cc : Bool,
      (c.getD q GATE_DEFAULT).fn = GateFn.andLike a b cc) ∧
    gateReads c q w

 theorem mem_nonlinearPortWires_has_nonlinear_reader
    (c : Circuit) {w : Wire}
    (hw : w ∈ nonlinearPortWires c) :
    NonlinearReader c w := by
  unfold nonlinearPortWires at hw
  simp only [List.mem_flatMap] at hw
  obtain ⟨q, hqRange, hwq⟩ := hw
  have hq : q < c.length := by simpa using hqRange
  change w ∈
    match (c.getD q GATE_DEFAULT).fn with
    | .xorLike _ => []
    | .andLike _ _ _ =>
        singletonIfPort c (c.getD q GATE_DEFAULT).lhs ++
        singletonIfPort c (c.getD q GATE_DEFAULT).rhs at hwq
  have hfn' : ((c[q]?).getD GATE_DEFAULT).fn =
      (c.getD q GATE_DEFAULT).fn := by
    simp [List.getD_eq_getElem?_getD]
  cases hcases : ((c[q]?).getD GATE_DEFAULT).fn with
  | xorLike bias =>
      have hcases' : (c.getD q GATE_DEFAULT).fn =
          GateFn.xorLike bias := by
        rw [← hfn']
        exact hcases
      rw [hcases'] at hwq
      simp at hwq
  | andLike a b cc =>
      have hcases' : (c.getD q GATE_DEFAULT).fn =
          GateFn.andLike a b cc := by
        rw [← hfn']
        exact hcases
      rw [hcases'] at hwq
      rw [List.mem_append] at hwq
      rcases hwq with hL | hR
      · cases hport : isPrimaryOrXorWireB c
            ((c[q]?).getD GATE_DEFAULT).lhs with
        | false => simp [singletonIfPort, hport] at hL
        | true =>
            have hEq : w = ((c[q]?).getD GATE_DEFAULT).lhs := by
              simpa [singletonIfPort, hport] using hL
            have hread : (c.getD q GATE_DEFAULT).lhs = w := by
              simpa only [List.getD_eq_getElem?_getD] using hEq.symm
            exact ⟨q, hq, ⟨a, b, cc, by
              simpa only [List.getD_eq_getElem?_getD] using hcases⟩,
              Or.inl hread⟩
      · cases hport : isPrimaryOrXorWireB c
            ((c[q]?).getD GATE_DEFAULT).rhs with
        | false => simp [singletonIfPort, hport] at hR
        | true =>
            have hEq : w = ((c[q]?).getD GATE_DEFAULT).rhs := by
              simpa [singletonIfPort, hport] using hR
            have hread : (c.getD q GATE_DEFAULT).rhs = w := by
              simpa only [List.getD_eq_getElem?_getD] using hEq.symm
            exact ⟨q, hq, ⟨a, b, cc, by
              simpa only [List.getD_eq_getElem?_getD] using hcases⟩,
              Or.inr hread⟩

 theorem nonlinear_port_input_lt_four
    (r : Nat) (hr : r < 3)
    (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r 4) c)
    {i : Nat}
    (hi : Wire.inp i ∈ nonlinearPortWires c) :
    i < 4 := by
  obtain ⟨q, hq, _hfn, hread⟩ :=
    mem_nonlinearPortWires_has_nonlinear_reader c hi
  have hextra :=
    no_extra_input_operand_of_lengthMinimal
      hmin (MOD3_4_graphTargetProfile r hr) hq
  have hget :
      c.getD q GATE_DEFAULT = c.get ⟨q, hq⟩ :=
    getD_eq_get c q hq
  rcases hread with hL | hR
  · apply hextra.1 i
    rw [← hget]
    exact hL
  · apply hextra.2 i
    rw [← hget]
    exact hR

 theorem nonlinear_port_input_has_direct_and
    (c : Circuit) {i : Nat}
    (hi : Wire.inp i ∈ nonlinearPortWires c) :
    inputHasNonlinearConsumerB c i = true := by
  obtain ⟨q, hq, ⟨a, b, cc, hfn⟩, hread⟩ :=
    mem_nonlinearPortWires_has_nonlinear_reader c hi
  unfold inputHasNonlinearConsumerB
  apply List.any_eq_true.2
  refine ⟨q, ?_, ?_⟩
  · simpa using hq
  · change
      (L4Parity.isAndGateB (c.getD q GATE_DEFAULT) &&
        gateReadsInputB (c.getD q GATE_DEFAULT) i) = true
    have hfn' : ((c[q]?).getD GATE_DEFAULT).fn =
        GateFn.andLike a b cc := by
      simpa only [List.getD_eq_getElem?_getD] using hfn
    have hreadB : gateReadsInputB (c.getD q GATE_DEFAULT) i = true := by
      unfold gateReadsInputB
      rcases hread with hL | hR
      · rw [hL]
        simp [wireIsInputB]
      · rw [hR]
        simp [wireIsInputB]
    have hand : L4Parity.isAndGateB (c.getD q GATE_DEFAULT) = true := by
      simp [L4Parity.isAndGateB, hfn']
    rw [hand, hreadB]
    rfl

 theorem nonlinear_port_gate_is_xor
    (c : Circuit) {k : Nat}
    (hk : Wire.gate k ∈ nonlinearPortWires c) :
    k < c.length ∧
    ∃ a : Bool,
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a := by
  unfold nonlinearPortWires at hk
  simp only [List.mem_flatMap] at hk
  obtain ⟨q, hqRange, hkq⟩ := hk
  have hq : q < c.length := by simpa using hqRange
  change Wire.gate k ∈
    match (c.getD q GATE_DEFAULT).fn with
    | .xorLike _ => []
    | .andLike _ _ _ =>
        singletonIfPort c (c.getD q GATE_DEFAULT).lhs ++
        singletonIfPort c (c.getD q GATE_DEFAULT).rhs at hkq
  have hfn' : ((c[q]?).getD GATE_DEFAULT).fn =
      (c.getD q GATE_DEFAULT).fn := by
    simp [List.getD_eq_getElem?_getD]
  cases hcases : ((c[q]?).getD GATE_DEFAULT).fn with
  | xorLike bias =>
      have hcases' : (c.getD q GATE_DEFAULT).fn =
          GateFn.xorLike bias := by
        rw [← hfn']
        exact hcases
      rw [hcases'] at hkq
      simp at hkq
  | andLike a b cc =>
      have hcases' : (c.getD q GATE_DEFAULT).fn =
          GateFn.andLike a b cc := by
        rw [← hfn']
        exact hcases
      rw [hcases'] at hkq
      rw [List.mem_append] at hkq
      rcases hkq with hL | hR
      · cases hport : isPrimaryOrXorWireB c
            ((c[q]?).getD GATE_DEFAULT).lhs with
        | false => simp [singletonIfPort, hport] at hL
        | true =>
            have hEq : Wire.gate k =
                ((c[q]?).getD GATE_DEFAULT).lhs := by
              simpa [singletonIfPort, hport] using hL
            have hpGate : isPrimaryOrXorWireB c (Wire.gate k) = true := by
              rw [← hEq] at hport
              exact hport
            have hparts : k < c.length ∧
                isXorGateB (c.getD k GATE_DEFAULT) = true := by
              simpa [isPrimaryOrXorWireB] using hpGate
            refine ⟨?_, ?_⟩
            · simpa using hparts.1
            · have hxor : isXorGateB (c.getD k GATE_DEFAULT) = true := by
                simpa only [List.getD_eq_getElem?_getD] using hparts.2
              cases hg : ((c[k]?).getD GATE_DEFAULT).fn with
              | xorLike bias =>
                  have hkgd : (c.getD k GATE_DEFAULT).fn =
                      GateFn.xorLike bias := by
                    simpa only [List.getD_eq_getElem?_getD] using hg
                  exact ⟨bias, hkgd⟩
              | andLike x y z => simp [isXorGateB, hg] at hxor
      · cases hport : isPrimaryOrXorWireB c
            ((c[q]?).getD GATE_DEFAULT).rhs with
        | false => simp [singletonIfPort, hport] at hR
        | true =>
            have hEq : Wire.gate k =
                ((c[q]?).getD GATE_DEFAULT).rhs := by
              simpa [singletonIfPort, hport] using hR
            have hpGate : isPrimaryOrXorWireB c (Wire.gate k) = true := by
              rw [← hEq] at hport
              exact hport
            have hparts : k < c.length ∧
                isXorGateB (c.getD k GATE_DEFAULT) = true := by
              simpa [isPrimaryOrXorWireB] using hpGate
            refine ⟨?_, ?_⟩
            · simpa using hparts.1
            · have hxor : isXorGateB (c.getD k GATE_DEFAULT) = true := by
                simpa only [List.getD_eq_getElem?_getD] using hparts.2
              cases hg : ((c[k]?).getD GATE_DEFAULT).fn with
              | xorLike bias =>
                  have hkgd : (c.getD k GATE_DEFAULT).fn =
                      GateFn.xorLike bias := by
                    simpa only [List.getD_eq_getElem?_getD] using hg
                  exact ⟨bias, hkgd⟩
              | andLike x y z => simp [isXorGateB, hg] at hxor

 theorem noSelfXor_of_lengthMinimal_MOD3_4
    (r : Nat) (hr : r < 3)
    (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r 4) c) :
    NoSelfXor c := by
  intro k hk a hfn
  have hdup :=
    no_duplicate_operand_of_lengthMinimal
      hmin (MOD3_4_graphTargetProfile r hr) hk
  have hget :
      c.getD k GATE_DEFAULT = c.get ⟨k, hk⟩ :=
    getD_eq_get c k hk
  rw [hget]
  exact hdup

/-- Every recorded internal read lies strictly below its immediate reader. -/
theorem internalReads_operand_lt_root
    (c : Circuit) (hwf : WF c)
    {root j fuel : Nat}
    (hroot : root < c.length)
    {w : Wire}
    (hreadRoot : gateReads c root w)
    (h : InternalReads c fuel w j) :
    j < root := by
  obtain ⟨k, rfl⟩ := internalReads_wire_is_gate c h
  have hpath := internalReads_to_upPath c fuel k j h
  have hjk := privateUpPath_le c hwf hpath
  have hkr := lt_of_gateReads_gate c hwf hroot hreadRoot
  omega

/--
Certificate for one private branch, under a known XOR parent that reads the
branch root.  The list contains exactly the private XOR nodes of the branch.
-/
theorem parityBranch_certificate
    (c : Circuit)
    (hwf : WF c)
    (hself : NoSelfXor c)
    {parent : Nat}
    (hparent : parent < c.length)
    {pa : Bool}
    (hparentFn :
      (c.getD parent GATE_DEFAULT).fn = GateFn.xorLike pa)
    {w : Wire}
    (hparentRead : gateReads c parent w) :
    ∀ {m : Nat}, ParityBranch c w m →
      ∃ ns : List Nat,
        ns.Nodup ∧
        ns.length + 1 = m ∧
        (∀ k, k ∈ ns → PrivateXorNode c k) ∧
        (∀ k, k ∈ ns → ∃ fuel, InternalReads c fuel w k) ∧
        (∀ k, k ∈ ns →
          ∃ q : Nat, q < c.length ∧
            (∃ a : Bool,
              (c.getD q GATE_DEFAULT).fn = GateFn.xorLike a) ∧
            gateReads c q (.gate k)) := by
  let Cert : Wire → Nat → Prop := fun w m =>
    ∀ {parent : Nat}, parent < c.length →
      ∀ {pa : Bool},
        (c.getD parent GATE_DEFAULT).fn = GateFn.xorLike pa →
        gateReads c parent w →
        ∃ ns : List Nat,
          ns.Nodup ∧
          ns.length + 1 = m ∧
          (∀ k, k ∈ ns → PrivateXorNode c k) ∧
          (∀ k, k ∈ ns → ∃ fuel, InternalReads c fuel w k) ∧
          (∀ k, k ∈ ns →
            ∃ q : Nat, q < c.length ∧
              (∃ a : Bool,
                (c.getD q GATE_DEFAULT).fn = GateFn.xorLike a) ∧
              gateReads c q (.gate k))
  intro m htree
  have hrec : ∀ {w m}, ParityBranch c w m → Cert w m := by
    intro w m h
    exact ParityBranch.rec
      (motive_1 := fun _ _ _ => True)
      (motive_2 := fun w m _ => Cert w m)
      (root := by
        intro k hk a hfn hbranch mL mR hL hR ihL ihR
        trivial)
      (leaf := by
        intro w hleaf parent hparent pa hparentFn hparentRead
        exact ⟨[], by simp⟩)
      (node := by
        intro k hk a hfn hprivate mL mR hL hR ihL ihR
          parent hparent pa hparentFn hparentRead
        dsimp [Cert] at ihL ihR ⊢
        have hkPrivate : PrivateXorNode c k :=
          ⟨hk, hprivate, ⟨a, hfn⟩⟩
        have hreadL : gateReads c k (c.getD k GATE_DEFAULT).lhs := Or.inl rfl
        have hreadR : gateReads c k (c.getD k GATE_DEFAULT).rhs := Or.inr rfl
        obtain ⟨nsL, hnL, hlenL, hprivL, hIRL, hparL⟩ :=
          ihL hk hfn hreadL
        obtain ⟨nsR, hnR, hlenR, hprivR, hIRR, hparR⟩ :=
          ihR hk hfn hreadR
        have hkNotL : k ∉ nsL := by
          intro hmem
          obtain ⟨fuel, hIR⟩ := hIRL k hmem
          have hlt := internalReads_operand_lt_root
            c hwf hk hreadL hIR
          omega
        have hkNotR : k ∉ nsR := by
          intro hmem
          obtain ⟨fuel, hIR⟩ := hIRR k hmem
          have hlt := internalReads_operand_lt_root
            c hwf hk hreadR hIR
          omega
        have hdisj : ∀ j, j ∈ nsL → j ∈ nsR → False := by
          intro j hjL hjR
          obtain ⟨fuelL, hJL⟩ := hIRL j hjL
          obtain ⟨fuelR, hJR⟩ := hIRR j hjR
          exact internalReads_operands_disjoint
            c hwf hself hk hfn hJL hJR
        let ns := k :: (nsL ++ nsR)
        refine ⟨ns, ?_, ?_, ?_, ?_, ?_⟩
        · unfold ns
          apply List.nodup_cons.2
          constructor
          · simp [hkNotL, hkNotR]
          · apply List.nodup_append.mpr
            refine ⟨hnL, hnR, ?_⟩
            intro a ha b hb hab
            exact hdisj a ha (hab ▸ hb)
        · unfold ns
          simp
          omega
        · intro j hj
          unfold ns at hj
          simp only [List.mem_cons, List.mem_append] at hj
          rcases hj with rfl | hj | hj
          · exact hkPrivate
          · exact hprivL j hj
          · exact hprivR j hj
        · intro j hj
          unfold ns at hj
          simp only [List.mem_cons, List.mem_append] at hj
          rcases hj with rfl | hj | hj
          · refine ⟨1, ?_⟩
            simp [InternalReads, hkPrivate]
          · obtain ⟨fuel, hfuel⟩ := hIRL j hj
            refine ⟨fuel + 1, ?_⟩
            change PrivateXorNode c k ∧
              (j = k ∨ InternalReads c fuel
                (c.getD k GATE_DEFAULT).lhs j ∨
                InternalReads c fuel
                  (c.getD k GATE_DEFAULT).rhs j)
            exact ⟨hkPrivate, Or.inr (Or.inl hfuel)⟩
          · obtain ⟨fuel, hfuel⟩ := hIRR j hj
            refine ⟨fuel + 1, ?_⟩
            change PrivateXorNode c k ∧
              (j = k ∨ InternalReads c fuel
                (c.getD k GATE_DEFAULT).lhs j ∨
                InternalReads c fuel
                  (c.getD k GATE_DEFAULT).rhs j)
            exact ⟨hkPrivate, Or.inr (Or.inr hfuel)⟩
        · intro j hj
          unfold ns at hj
          simp only [List.mem_cons, List.mem_append] at hj
          rcases hj with rfl | hj | hj
          · exact ⟨parent, hparent, ⟨pa, hparentFn⟩, hparentRead⟩
          · exact hparL j hj
          · exact hparR j hj)
      h
  exact hrec htree hparent hparentFn hparentRead

/-- The physical XOR positions certified by a parity tree are read-once. -/
theorem parityTree_certificate
    (c : Circuit)
    (hwf : WF c)
    (hself : NoSelfXor c)
    {root m : Nat}
    (htree : ParityTree c (.gate root) m) :
    ∃ ns : List Nat,
      ns.Nodup ∧
      ns.length + 1 = m ∧
      root ∈ ns ∧
      (∀ k, k ∈ ns →
        ∃ a : Bool,
          k < c.length ∧
          (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a) ∧
      (∀ k, k ∈ ns → k ≠ root → gateOutDeg c k = 1) ∧
      (∀ k, k ∈ ns → k ≠ root →
        ∃ q : Nat, q < c.length ∧
          (∃ a : Bool,
            (c.getD q GATE_DEFAULT).fn = GateFn.xorLike a) ∧
          gateReads c q (.gate k)) := by
  cases htree with
  | @root root hk a hfn hbranch mL mR hL hR =>
      have hreadL : gateReads c root (c.getD root GATE_DEFAULT).lhs := Or.inl rfl
      have hreadR : gateReads c root (c.getD root GATE_DEFAULT).rhs := Or.inr rfl
      obtain ⟨nsL, hnL, hlenL, hprivL, hIRL, hparL⟩ :=
        parityBranch_certificate c hwf hself hk hfn hreadL hL
      obtain ⟨nsR, hnR, hlenR, hprivR, hIRR, hparR⟩ :=
        parityBranch_certificate c hwf hself hk hfn hreadR hR
      have hrootNotL : root ∉ nsL := by
        intro hmem
        obtain ⟨fuel, hIR⟩ := hIRL root hmem
        have hlt := internalReads_operand_lt_root c hwf hk hreadL hIR
        omega
      have hrootNotR : root ∉ nsR := by
        intro hmem
        obtain ⟨fuel, hIR⟩ := hIRR root hmem
        have hlt := internalReads_operand_lt_root c hwf hk hreadR hIR
        omega
      have hdisj : ∀ j, j ∈ nsL → j ∈ nsR → False := by
        intro j hjL hjR
        obtain ⟨fuelL, hJL⟩ := hIRL j hjL
        obtain ⟨fuelR, hJR⟩ := hIRR j hjR
        exact internalReads_operands_disjoint
          c hwf hself hk hfn hJL hJR
      let ns := root :: (nsL ++ nsR)
      refine ⟨ns, ?_, ?_, by simp [ns], ?_, ?_, ?_⟩
      · unfold ns
        apply List.nodup_cons.2
        refine ⟨by simp [hrootNotL, hrootNotR], ?_⟩
        apply List.nodup_append.mpr
        refine ⟨hnL, hnR, ?_⟩
        intro a ha b hb hab
        exact hdisj a ha (hab ▸ hb)
      · unfold ns
        simp
        omega
      · intro k hmem
        unfold ns at hmem
        simp only [List.mem_cons, List.mem_append] at hmem
        rcases hmem with rfl | hmem | hmem
        · exact ⟨a, hk, hfn⟩
        · obtain ⟨_, hdeg, ⟨b, hb⟩⟩ := hprivL k hmem
          exact ⟨b, (hprivL k hmem).1, hb⟩
        · obtain ⟨_, hdeg, ⟨b, hb⟩⟩ := hprivR k hmem
          exact ⟨b, (hprivR k hmem).1, hb⟩
      · intro k hmem hne
        unfold ns at hmem
        simp only [List.mem_cons, List.mem_append] at hmem
        rcases hmem with hrootEq | hmem | hmem
        · exact False.elim (hne hrootEq)
        · exact (hprivL k hmem).2.1
        · exact (hprivR k hmem).2.1
      · intro k hmem hne
        unfold ns at hmem
        simp only [List.mem_cons, List.mem_append] at hmem
        rcases hmem with hrootEq | hmem | hmem
        · exact False.elim (hne hrootEq)
        · exact hparL k hmem
        · exact hparR k hmem

/-- A private non-root tree node cannot also feed an andLike gate. -/
theorem parityTree_nonroot_not_nonlinear_port
    (c : Circuit)
    {root m : Nat}
    (ns : List Nat)
    (hcert :
      ns.Nodup ∧
      ns.length + 1 = m ∧
      root ∈ ns ∧
      (∀ k, k ∈ ns →
        ∃ a : Bool,
          k < c.length ∧
          (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a) ∧
      (∀ k, k ∈ ns → k ≠ root → gateOutDeg c k = 1) ∧
      (∀ k, k ∈ ns → k ≠ root →
        ∃ q : Nat, q < c.length ∧
          (∃ a : Bool,
            (c.getD q GATE_DEFAULT).fn = GateFn.xorLike a) ∧
          gateReads c q (.gate k)))
    {k : Nat}
    (hk : k ∈ ns) (hne : k ≠ root) :
    Wire.gate k ∉ nonlinearPortWires c := by
  intro hport
  obtain ⟨qAnd, hqAnd, ⟨aa, ab, ac, hAndFn⟩, hAndRead⟩ :=
    mem_nonlinearPortWires_has_nonlinear_reader c hport
  obtain ⟨qXor, hqXor, ⟨xa, hXorFn⟩, hXorRead⟩ :=
    hcert.2.2.2.2.2 k hk hne
  have heq : qAnd = qXor :=
    L4ParityReadOnce.gate_reader_unique_of_outDeg_one
      c k qAnd qXor
      (hcert.2.2.2.2.1 k hk hne)
      hqAnd hqXor hAndRead hXorRead
  subst qXor
  rw [hAndFn] at hXorFn
  cases hXorFn

/-- Port set with duplicates removed. -/
def portSet (c : Circuit) : List Wire :=
  (nonlinearPortWires c).eraseDups

def isInputWireB : Wire → Bool
  | .inp _ => true
  | _ => false

def inputPortWires (c : Circuit) : List Wire :=
  (portSet c).filter isInputWireB

def gatePortWires (c : Circuit) : List Wire :=
  (portSet c).filter (fun w => !isInputWireB w)

def inputIndex : Wire → Nat
  | .inp i => i
  | _ => 0

def gateIndex : Wire → Nat
  | .gate k => k
  | _ => 0

def inputPortIndices (c : Circuit) : List Nat :=
  (inputPortWires c).map inputIndex

def gatePortPositions (c : Circuit) : List Nat :=
  (gatePortWires c).map gateIndex

def pPositions (c : Circuit) : List Nat :=
  (List.range 4).filter (fun i => inputHasNonlinearConsumerB c i)

 theorem pPositions_length (c : Circuit) :
    (pPositions c).length = p c := rfl

theorem portSet_nodup (c : Circuit) : (portSet c).Nodup := by
  have h : ∀ n : Nat, ∀ xs : List Wire,
      xs.length = n → xs.eraseDups.Nodup := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih xs hlen
    cases xs with
    | nil => simp
    | cons w ws =>
        rw [List.eraseDups_cons]
        apply List.nodup_cons.mpr
        constructor
        · simp
        · have hle := List.length_filter_le
            (fun b : Wire => !b == w) ws
          have hlen' : ws.length + 1 = n := by simpa using hlen
          have hws : ws.length < n := by omega
          have hlt := Nat.lt_of_le_of_lt hle hws
          exact ih _ hlt _ rfl
  exact h (nonlinearPortWires c).length (nonlinearPortWires c) rfl

 theorem filter_complement_partition_length
    {α : Type} (xs : List α) (f : α → Bool) :
    xs.length =
      (xs.filter f).length +
        (xs.filter (fun x => !f x)).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases h : f a <;> simp [h, ih, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm]

 theorem portSet_partition_length (c : Circuit) :
    (portSet c).length =
      (inputPortWires c).length + (gatePortWires c).length := by
  exact filter_complement_partition_length (portSet c) isInputWireB

 theorem inputPortIndices_length (c : Circuit) :
    (inputPortIndices c).length = (inputPortWires c).length := by
  simp [inputPortIndices]

 theorem gatePortPositions_length (c : Circuit) :
    (gatePortPositions c).length = (gatePortWires c).length := by
  simp [gatePortPositions]

 theorem map_nodup_of_injective_on
    {α β : Type}
    (xs : List α) (f : α → β)
    (hn : xs.Nodup)
    (hinj :
      ∀ a, a ∈ xs → ∀ b, b ∈ xs → f a = f b → a = b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons]
      rw [List.nodup_cons] at hn
      apply List.nodup_cons.mpr
      constructor
      · intro hmem
        simp only [List.mem_map] at hmem
        obtain ⟨b, hb, hfb⟩ := hmem
        have hab : a = b :=
          hinj a (by simp) b (by simp [hb]) hfb.symm
        subst b
        exact hn.1 hb
      · apply ih hn.2
        intro b hb c hc hbc
        exact hinj b (by simp [hb]) c (by simp [hc]) hbc

 theorem mem_inputPortWires_is_input
    (c : Circuit) {w : Wire}
    (hw : w ∈ inputPortWires c) :
    ∃ i : Nat, w = Wire.inp i := by
  have hp : isInputWireB w = true := (List.mem_filter.1 hw).2
  cases w with
  | inp i => exact ⟨i, rfl⟩
  | gate k => simp [isInputWireB] at hp
  | const b => simp [isInputWireB] at hp

theorem const_not_mem_nonlinearPortWires
    (c : Circuit) (b : Bool) :
    Wire.const b ∉ nonlinearPortWires c := by
  intro h
  unfold nonlinearPortWires at h
  simp only [List.mem_flatMap] at h
  obtain ⟨q, hq, hmem⟩ := h
  change Wire.const b ∈
    match (c.getD q GATE_DEFAULT).fn with
    | .xorLike _ => []
    | .andLike _ _ _ =>
        singletonIfPort c (c.getD q GATE_DEFAULT).lhs ++
        singletonIfPort c (c.getD q GATE_DEFAULT).rhs at hmem
  have hfn' : ((c[q]?).getD GATE_DEFAULT).fn =
      (c.getD q GATE_DEFAULT).fn := by
    simp [List.getD_eq_getElem?_getD]
  have hconst_singleton : ∀ w : Wire,
      Wire.const b ∉ singletonIfPort c w := by
    intro w hmem
    cases w with
    | inp i =>
        simp [singletonIfPort, isPrimaryOrXorWireB] at hmem
    | const b' =>
        simp [singletonIfPort, isPrimaryOrXorWireB] at hmem
    | gate k =>
        cases hp : isPrimaryOrXorWireB c (Wire.gate k) <;>
          simp [singletonIfPort, hp] at hmem
  cases hcases : ((c[q]?).getD GATE_DEFAULT).fn with
  | xorLike bias =>
      have hcases' : (c.getD q GATE_DEFAULT).fn =
          GateFn.xorLike bias := by
        rw [← hfn']
        exact hcases
      rw [hcases'] at hmem
      simp at hmem
  | andLike a aa cc =>
      have hcases' : (c.getD q GATE_DEFAULT).fn =
          GateFn.andLike a aa cc := by
        rw [← hfn']
        exact hcases
      rw [hcases'] at hmem
      rw [List.mem_append] at hmem
      rcases hmem with hL | hR
      · exact hconst_singleton _ hL
      · exact hconst_singleton _ hR

theorem mem_gatePortWires_is_gate
    (c : Circuit) {w : Wire}
    (hw : w ∈ gatePortWires c) :
    ∃ k : Nat, w = Wire.gate k := by
  have hnon := (List.mem_filter.1 hw).2
  have hset : w ∈ portSet c := (List.mem_filter.1 hw).1
  cases w with
  | inp i => simp [isInputWireB] at hnon
  | gate k => exact ⟨k, rfl⟩
  | const b =>
      have horig : Wire.const b ∈ nonlinearPortWires c := by
        simpa [portSet] using hset
      exact False.elim (const_not_mem_nonlinearPortWires c b horig)

 theorem inputPortIndices_nodup (c : Circuit) :
    (inputPortIndices c).Nodup := by
  unfold inputPortIndices
  apply map_nodup_of_injective_on
      (inputPortWires c) inputIndex
      ((portSet_nodup c).filter isInputWireB)
  intro a ha b hb hab
  obtain ⟨i, rfl⟩ := mem_inputPortWires_is_input c ha
  obtain ⟨j, rfl⟩ := mem_inputPortWires_is_input c hb
  simp [inputIndex] at hab
  subst j
  rfl

 theorem gatePortPositions_nodup (c : Circuit) :
    (gatePortPositions c).Nodup := by
  unfold gatePortPositions
  apply map_nodup_of_injective_on
      (gatePortWires c) gateIndex
      ((portSet_nodup c).filter (fun w => !isInputWireB w))
  intro a ha b hb hab
  obtain ⟨i, rfl⟩ := mem_gatePortWires_is_gate c ha
  obtain ⟨j, rfl⟩ := mem_gatePortWires_is_gate c hb
  simp [gateIndex] at hab
  subst j
  rfl

 theorem input_ports_le_p
    (r : Nat) (hr : r < 3)
    (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r 4) c) :
    (inputPortWires c).length ≤ p c := by
  have hsub : ∀ i, i ∈ inputPortIndices c → i ∈ pPositions c := by
    intro i hi
    unfold inputPortIndices at hi
    simp only [List.mem_map] at hi
    obtain ⟨w, hw, hwi⟩ := hi
    have hwInput : isInputWireB w = true := (List.mem_filter.1 hw).2
    have hwPort : w ∈ portSet c := (List.mem_filter.1 hw).1
    have hwOrig : w ∈ nonlinearPortWires c := by
      simpa [portSet] using hwPort
    cases w with
    | inp j =>
        simp [inputIndex] at hwi
        subst j
        have hi4 := nonlinear_port_input_lt_four r hr c hmin hwOrig
        have hdirect := nonlinear_port_input_has_direct_and c hwOrig
        simp [pPositions, hi4, hdirect]
    | gate k => simp [isInputWireB] at hwInput
    | const b => simp [isInputWireB] at hwInput
  have hle := nodup_subset_length_le
    (inputPortIndices c) (pPositions c)
    (inputPortIndices_nodup c) hsub
  rw [inputPortIndices_length, pPositions_length] at hle
  exact hle

 theorem gate_port_positions_are_xor
    (c : Circuit) :
    ∀ k, k ∈ gatePortPositions c →
      ∃ a : Bool,
        k < c.length ∧
        (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a := by
  intro k hk
  unfold gatePortPositions at hk
  simp only [List.mem_map] at hk
  obtain ⟨w, hw, hwk⟩ := hk
  have hwPort : w ∈ portSet c := (List.mem_filter.1 hw).1
  have hwOrig : w ∈ nonlinearPortWires c := by
    simpa [portSet] using hwPort
  have hwNonInput := (List.mem_filter.1 hw).2
  cases w with
  | gate j =>
      simp [gateIndex] at hwk
      subst j
      obtain ⟨hj, ⟨a, hfn⟩⟩ := nonlinear_port_gate_is_xor c hwOrig
      exact ⟨a, hj, hfn⟩
  | inp i => simp [isInputWireB] at hwNonInput
  | const b =>
      exact False.elim (const_not_mem_nonlinearPortWires c b hwOrig)

/-- Core cardinality inequality for the gate-valued ports. -/
theorem gate_ports_plus_private_le_Xcount
    (c : Circuit)
    {root m : Nat}
    (ns : List Nat)
    (hcert :
      ns.Nodup ∧ ns.length + 1 = m ∧ root ∈ ns ∧
      (∀ k, k ∈ ns →
        ∃ a : Bool, k < c.length ∧
          (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a) ∧
      (∀ k, k ∈ ns → k ≠ root → gateOutDeg c k = 1) ∧
      (∀ k, k ∈ ns → k ≠ root →
        ∃ q : Nat, q < c.length ∧
          (∃ a : Bool,
            (c.getD q GATE_DEFAULT).fn = GateFn.xorLike a) ∧
          gateReads c q (.gate k))) :
    (gatePortWires c).length + (m - 2) ≤ Xcount c := by
  let priv := ns.erase root
  have hprivNodup : priv.Nodup := hcert.1.erase _
  have hprivLen : priv.length + 2 = m := by
    have herase : priv.length + 1 = ns.length := by
      rw [List.length_erase_of_mem hcert.2.2.1]
      have hpos := List.length_pos_of_mem hcert.2.2.1
      omega
    omega
  have hprivMem : ∀ k, k ∈ priv → k ∈ ns ∧ k ≠ root := by
    intro k hk
    refine ⟨List.mem_of_mem_erase hk, ?_⟩
    intro hkr
    subst k
    exact hcert.1.not_mem_erase hk
  have hdisj :
      ∀ k, k ∈ gatePortPositions c → k ∈ priv → False := by
    intro k hkPort hkPriv
    have hkWire : Wire.gate k ∈ nonlinearPortWires c := by
      unfold gatePortPositions at hkPort
      simp only [List.mem_map] at hkPort
      obtain ⟨w, hw, hwk⟩ := hkPort
      have hwPort : w ∈ portSet c := (List.mem_filter.1 hw).1
      have hwOrig : w ∈ nonlinearPortWires c := by simpa [portSet] using hwPort
      cases w with
      | gate j =>
          simp [gateIndex] at hwk
          simpa [hwk] using hwOrig
      | inp i =>
          have hwN := (List.mem_filter.1 hw).2
          simp [isInputWireB] at hwN
      | const b =>
          exact False.elim (const_not_mem_nonlinearPortWires c b hwOrig)
    have hkTree := hprivMem k hkPriv
    exact parityTree_nonroot_not_nonlinear_port
      c ns hcert hkTree.1 hkTree.2 hkWire
  let all := gatePortPositions c ++ priv
  have hallNodup : all.Nodup := by
    unfold all
    apply List.nodup_append.mpr
    refine ⟨gatePortPositions_nodup c, hprivNodup, ?_⟩
    intro a ha b hb hab
    subst b
    exact hdisj a ha hb
  have hallXor :
      ∀ k, k ∈ all →
        ∃ a : Bool, k < c.length ∧
          (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a := by
    intro k hk
    unfold all at hk
    rw [List.mem_append] at hk
    rcases hk with hk | hk
    · exact gate_port_positions_are_xor c k hk
    · have hkt := hprivMem k hk
      exact hcert.2.2.2.1 k hkt.1
  have hcount := nodup_xor_positions_length_le c all hallNodup hallXor
  unfold all at hcount
  rw [List.length_append, gatePortPositions_length] at hcount
  omega

/--
R9(2), now derived from the real minimal-circuit normalization and the
read-once certificate.  No extra read-once or no-self-XOR hypothesis remains.
-/
theorem r9ParityUpper_of_lengthMinimal_MOD3_4
    (r : Nat) (hr : r < 3)
    (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r 4) c) :
    R9ParityUpper c := by
  intro root m htree
  have hwf : WF c := by simpa [WF] using hmin.wf
  have hself := noSelfXor_of_lengthMinimal_MOD3_4 r hr c hmin
  obtain ⟨ns, hnodup, hlen, hrootMem, hxor, hprivate, hparent⟩ :=
    parityTree_certificate c hwf hself htree
  have hgate :=
    gate_ports_plus_private_le_Xcount c ns
      ⟨hnodup, hlen, hrootMem, hxor, hprivate, hparent⟩
  have hinput := input_ports_le_p r hr c hmin
  have hpart := portSet_partition_length c
  have hpA : p_A c = (portSet c).length := by rfl
  rw [hpA, hpart]
  omega

 theorem canonical40_R9ParityUpper
    (c : Circuit) (hcan : L4Canonical.Canonical40 c) :
    R9ParityUpper c := by
  let hmin : LengthMinimalFor (MOD 3 0 4) c :=
    L4SixGateActualSlack.lengthMinimalFor_of_sixGateMOD3_4
      0 (by omega) c hcan.1
  intro root m htree
  exact r9ParityUpper_of_lengthMinimal_MOD3_4 0 (by omega) c hmin htree

end L4R9ParityUpper
