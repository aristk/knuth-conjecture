import KnuthConjecture.Small.L4ActualGraphCounts
import KnuthConjecture.Small.L4R3OutputBypass

set_option autoImplicit false
namespace L4GraphReducedMinimal
open L4ActualGraphCounts
open L4R3OutputBypass
open L4R3ReplaceGateAt

structure LengthMinimalFor
    (f : (Nat → Bool) → Bool)
    (c : Circuit) : Prop where
  wf : WFFrom 0 c
  computes : ∀ x : Nat → Bool, circuitOutput c x = f x
  minimal :
    ∀ d : Circuit,
      WFFrom 0 d →
      (∀ x : Nat → Bool, circuitOutput d x = f x) →
      c.length ≤ d.length

structure GraphTargetProfile
    (n : Nat)
    (f : (Nat → Bool) → Bool) : Prop where
  not_const :
    ∀ b : Bool, ∃ x : Nat → Bool, f x ≠ b
  not_proj :
    ∀ i : Nat, ∀ s : Bool,
      ∃ x : Nat → Bool, f x ≠ xor (x i) s
  essential :
    ∀ i : Nat, i < n →
      ∃ x y : Nat → Bool,
        (∀ k, k ≠ i → x k = y k) ∧
        f x ≠ f y
  ignores_above :
    ∀ i : Nat, n ≤ i →
      ∀ x : Nat → Bool, ∀ b : Bool,
        f (upd x i b) = f x

theorem lengthMinimalFor_of_same_length
    {f : (Nat → Bool) → Bool}
    {c d : Circuit}
    (hmin : LengthMinimalFor f c)
    (hwfD : WFFrom 0 d)
    (hcompD : ∀ x : Nat → Bool, circuitOutput d x = f x)
    (hlen : d.length = c.length) :
    LengthMinimalFor f d := by
  refine
    { wf := hwfD
      computes := hcompD
      minimal := ?_ }
  intro e hwfE hcompE
  have hce : c.length ≤ e.length :=
    hmin.minimal e hwfE hcompE
  omega

theorem internal_degenerate_shortens
    {f : (Nat → Bool) → Bool}
    {c : Circuit}
    (hmin : LengthMinimalFor f c)
    {p : Nat}
    (hp : p < c.length)
    (hinternal : p + 1 < c.length)
    (hdeg : DegenAllX c p) :
    False := by
  obtain ⟨d, hwfD, _hmu, hrun, _hcontent⟩ :=
    eliminate_degenerate_full_allX
      c hmin.wf p hp hdeg
  have hlenRun :
      (runCircuitAux (fun _ : Nat => false) [] c).length =
        c.length :=
    runCircuitAux_length (fun _ : Nat => false) [] c
  have hpRun :
      p < (runCircuitAux (fun _ : Nat => false) [] c).length := by
    simpa [hlenRun] using hp
  have hlenEq :=
    congrArg List.length
      (hrun (fun _ : Nat => false))
  have hlenD :
      d.length + 1 = c.length := by
    rw [runCircuitAux_length,
        removeAt_length p
          (runCircuitAux (fun _ : Nat => false) [] c) hpRun,
        hlenRun] at hlenEq
    omega
  have hcompD :
      ∀ x : Nat → Bool,
        circuitOutput d x = f x := by
    intro x
    unfold circuitOutput
    rw [hrun x]
    rw [removeAt_getLastD_eq_of_ne_last
      (runCircuitAux x [] c) false p]
    · exact hmin.computes x
    · rw [runCircuitAux_length]
      exact hinternal
  have hle :=
    hmin.minimal d hwfD hcompD
  omega

theorem output_eq_getD_last
    (c : Circuit)
    (x : Nat → Bool)
    (hpos : 0 < c.length) :
    circuitOutput c x =
      (runCircuitAux x [] c).getD (c.length - 1) false := by
  unfold circuitOutput
  have hrunPos :
      0 < (runCircuitAux x [] c).length := by
    rw [runCircuitAux_length]
    exact hpos
  have hne :
      runCircuitAux x [] c ≠ [] := by
    intro h
    rw [h] at hrunPos
    simp at hrunPos
  rw [getLastD_eq_getD_last _ false hne]
  rw [runCircuitAux_length]

theorem output_degenerate_shortens
    {n : Nat}
    {f : (Nat → Bool) → Bool}
    {c : Circuit}
    (hmin : LengthMinimalFor f c)
    (hprofile : GraphTargetProfile n f)
    {p : Nat}
    (_hp : p < c.length)
    (hlast : p + 1 = c.length)
    (hdeg : DegenAllX c p) :
    False := by
  have hcpos : 0 < c.length := by omega
  have hpLast : p = c.length - 1 := by omega
  have hout :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          (runCircuitAux x [] c).getD p false := by
    intro x
    rw [hpLast]
    exact output_eq_getD_last c x hcpos
  rcases hdeg with hconst | haff
  · rcases hconst with ⟨b, hb⟩
    obtain ⟨x, hx⟩ := hprofile.not_const b
    apply hx
    calc
      f x = circuitOutput c x := (hmin.computes x).symm
      _ = (runCircuitAux x [] c).getD p false := hout x
      _ = b := hb x
  · rcases haff with ⟨z, s, hz, hzne, hval⟩
    cases hzw : z with
    | const b =>
        obtain ⟨x, hx⟩ :=
          hprofile.not_const (xor b s)
        apply hx
        calc
          f x = circuitOutput c x := (hmin.computes x).symm
          _ = (runCircuitAux x [] c).getD p false := hout x
          _ = xor
              (getWire x (runCircuitAux x [] c) z) s := hval x
          _ = xor b s := by simp [hzw, getWire]
    | inp i =>
        obtain ⟨x, hx⟩ :=
          hprofile.not_proj i s
        apply hx
        calc
          f x = circuitOutput c x := (hmin.computes x).symm
          _ = (runCircuitAux x [] c).getD p false := hout x
          _ = xor
              (getWire x (runCircuitAux x [] c) z) s := hval x
          _ = xor (x i) s := by simp [hzw, getWire]
    | gate k =>
        have hkLe : k ≤ p := hz k hzw
        have hkNe : k ≠ p := by
          intro hkp
          apply hzne
          rw [hzw, hkp]
        have hkP : k < p := by omega
        have hkC : k < c.length := by omega
        have hkProper : k + 1 < c.length := by omega
        have houtGate :
            ∀ x : Nat → Bool,
              circuitOutput c x =
                xor
                  (computedWireFrom x [] c (.gate k)) s := by
          intro x
          calc
            circuitOutput c x =
                (runCircuitAux x [] c).getD p false := hout x
            _ = xor
                (getWire x (runCircuitAux x [] c) z) s := hval x
            _ = xor
                (computedWireFrom x [] c (.gate k)) s := by
                  simp [computedWireFrom, hzw]
        obtain ⟨d, hwfD, houtD, hlenD⟩ :=
          delete_degenerate_output_gate
            c hmin.wf hkC hkProper s houtGate
        have hcompD :
            ∀ x : Nat → Bool,
              circuitOutput d x = f x := by
          intro x
          rw [houtD x]
          exact hmin.computes x
        have hle :=
          hmin.minimal d hwfD hcompD
        omega

theorem no_DegenAllX_of_lengthMinimal
    {n : Nat}
    {f : (Nat → Bool) → Bool}
    {c : Circuit}
    (hmin : LengthMinimalFor f c)
    (hprofile : GraphTargetProfile n f)
    {p : Nat}
    (hp : p < c.length) :
    ¬ DegenAllX c p := by
  intro hdeg
  by_cases hinternal : p + 1 < c.length
  · exact
      internal_degenerate_shortens
        hmin hp hinternal hdeg
  · have hlast : p + 1 = c.length := by omega
    exact
      output_degenerate_shortens
        hmin hprofile hp hlast hdeg

theorem wire_side_of_refOk
    {p : Nat} {w : Wire}
    (hw : wireRefOk p w) :
    (∀ k, w = Wire.gate k → k ≤ p) ∧
      w ≠ Wire.gate p := by
  cases w with
  | inp i =>
      simp
  | const b =>
      simp
  | gate k =>
      have hkp : k < p := by
        simpa [wireRefOk] using hw
      constructor
      · intro j hj
        injection hj with hjk
        omega
      · intro hk
        injection hk with hkp'
        omega

theorem evalGate_diagonal
    (fn : GateFn) :
    (∃ b : Bool,
        ∀ t : Bool, evalGate fn t t = b) ∨
    (∃ s : Bool,
        ∀ t : Bool, evalGate fn t t = xor t s) := by
  cases fn with
  | xorLike a =>
      left
      refine ⟨a, ?_⟩
      intro t
      cases a <;> cases t <;> rfl
  | andLike a b c =>
      cases a <;> cases b
      · right
        refine ⟨xor false c, ?_⟩
        intro t
        cases c <;> cases t <;> decide
      · left
        refine ⟨c, ?_⟩
        intro t
        cases c <;> cases t <;> decide
      · left
        refine ⟨c, ?_⟩
        intro t
        cases c <;> cases t <;> decide
      · right
        refine ⟨xor true c, ?_⟩
        intro t
        cases c <;> cases t <;> decide

theorem duplicate_operand_degenAllX
    {c : Circuit}
    (hwf : WFFrom 0 c)
    {p : Nat}
    (hp : p < c.length)
    (hdup :
      (c.get ⟨p, hp⟩).lhs =
        (c.get ⟨p, hp⟩).rhs) :
    DegenAllX c p := by
  obtain ⟨hl, hr⟩ :=
    WFFrom_get 0 c hwf p hp
  simp only [Nat.zero_add] at hl hr
  rcases evalGate_diagonal
      (c.get ⟨p, hp⟩).fn with
    hconst | haff
  · rcases hconst with ⟨b, hb⟩
    left
    refine ⟨b, ?_⟩
    intro x
    rw [runCircuitAux_getD_self x c hwf p hp]
    rw [hdup]
    apply hb
  · rcases haff with ⟨s, hs⟩
    right
    let z : Wire := (c.get ⟨p, hp⟩).lhs
    obtain ⟨hzLe, hzNe⟩ :=
      wire_side_of_refOk hl
    refine
      ⟨z, s, hzLe, hzNe, ?_⟩
    intro x
    rw [runCircuitAux_getD_self x c hwf p hp]
    change
      evalGate (c.get ⟨p, hp⟩).fn
          (getWire x (runCircuitAux x [] c) z)
          (getWire x (runCircuitAux x [] c)
            (c.get ⟨p, hp⟩).rhs) =
        xor
          (getWire x (runCircuitAux x [] c) z) s
    rw [← hdup]
    exact hs _

theorem no_const_operand_of_lengthMinimal
    {n : Nat}
    {f : (Nat → Bool) → Bool}
    {c : Circuit}
    (hmin : LengthMinimalFor f c)
    (hprofile : GraphTargetProfile n f)
    {p : Nat}
    (hp : p < c.length) :
    ¬ ((∃ b, (c.get ⟨p, hp⟩).lhs = Wire.const b) ∨
       (∃ b, (c.get ⟨p, hp⟩).rhs = Wire.const b)) := by
  intro hconst
  exact
    (no_DegenAllX_of_lengthMinimal
      hmin hprofile hp)
      (const_operand_degenAllX
        hmin.wf p hp hconst)

theorem no_duplicate_operand_of_lengthMinimal
    {n : Nat}
    {f : (Nat → Bool) → Bool}
    {c : Circuit}
    (hmin : LengthMinimalFor f c)
    (hprofile : GraphTargetProfile n f)
    {p : Nat}
    (hp : p < c.length) :
    (c.get ⟨p, hp⟩).lhs ≠
      (c.get ⟨p, hp⟩).rhs := by
  intro hdup
  exact
    (no_DegenAllX_of_lengthMinimal
      hmin hprofile hp)
      (duplicate_operand_degenAllX
        hmin.wf hp hdup)

theorem fixed_circuit_minimal
    {n : Nat}
    {f : (Nat → Bool) → Bool}
    {c : Circuit}
    (hmin : LengthMinimalFor f c)
    (hprofile : GraphTargetProfile n f)
    (i : Nat)
    (hi : n ≤ i)
    (b : Bool) :
    LengthMinimalFor f (fixInput i b c) := by
  apply
    lengthMinimalFor_of_same_length
      hmin
      (WFFrom_fixInput 0 i b c hmin.wf)
  · intro x
    rw [fixInput_correct_allX]
    rw [hmin.computes]
    exact hprofile.ignores_above i hi x b
  · exact fixInput_length i b c

private theorem input_operand_lt_of_lengthMinimal
    {n : Nat}
    {f : (Nat → Bool) → Bool}
    {c : Circuit}
    (hmin : LengthMinimalFor f c)
    (hprofile : GraphTargetProfile n f)
    {p : Nat}
    (hp : p < c.length)
    {i : Nat}
    (hiWire :
      (c.get ⟨p, hp⟩).lhs = Wire.inp i ∨
      (c.get ⟨p, hp⟩).rhs = Wire.inp i) :
    i < n := by
  by_cases hni : n ≤ i
  · let d := fixInput i false c
    have hminD :
        LengthMinimalFor f d :=
      fixed_circuit_minimal
        hmin hprofile i hni false
    have hpD : p < d.length := by
      simpa [d, fixInput_length] using hp
    have hdegD :
        DegenAllX d p :=
      fixInput_degenAllX
        i false c hmin.wf p hp hiWire
    have hfalse :=
      (no_DegenAllX_of_lengthMinimal
        hminD hprofile hpD) hdegD
    exact False.elim hfalse
  · omega

theorem no_extra_input_operand_of_lengthMinimal
    {n : Nat}
    {f : (Nat → Bool) → Bool}
    {c : Circuit}
    (hmin : LengthMinimalFor f c)
    (hprofile : GraphTargetProfile n f)
    {p : Nat}
    (hp : p < c.length) :
    (∀ i,
      (c.get ⟨p, hp⟩).lhs = Wire.inp i →
      i < n) ∧
    (∀ i,
      (c.get ⟨p, hp⟩).rhs = Wire.inp i →
      i < n) :=
  ⟨fun _i hiWire =>
      input_operand_lt_of_lengthMinimal hmin hprofile hp (Or.inl hiWire),
    fun _i hiWire =>
      input_operand_lt_of_lengthMinimal hmin hprofile hp (Or.inr hiWire)⟩

theorem refsInpB_false_of_outDeg_zero
    (c : Circuit) (i q : Nat)
    (hq : q < c.length)
    (hzero : inpOutDeg c i = 0) :
    refsInpB (c.getD q GATE_DEFAULT) i = false := by
  cases h : refsInpB (c.getD q GATE_DEFAULT) i with
  | false => rfl
  | true =>
      have hmem :
          q ∈
            (List.range c.length).filter
              (fun t =>
                refsInpB
                  (c.getD t GATE_DEFAULT) i) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hq, h⟩
      have hpos := List.length_pos_of_mem hmem
      unfold inpOutDeg at hzero
      omega

theorem getWire_eq_of_agree_except
    (i : Nat)
    (x y : Nat → Bool)
    (hagree : ∀ k, k ≠ i → x k = y k)
    (prior : List Bool)
    (w : Wire)
    (hne : w ≠ Wire.inp i) :
    getWire x prior w = getWire y prior w := by
  cases w with
  | inp k =>
      apply hagree k
      intro hki
      apply hne
      cases hki
      rfl
  | gate k =>
      rfl
  | const b =>
      rfl

theorem wire_ne_input_of_refsInpB_false_left
    (gd : GateDef) (i : Nat)
    (h : refsInpB gd i = false) :
    gd.lhs ≠ Wire.inp i := by
  intro heq
  unfold refsInpB at h
  rw [heq] at h
  simp at h

theorem wire_ne_input_of_refsInpB_false_right
    (gd : GateDef) (i : Nat)
    (h : refsInpB gd i = false) :
    gd.rhs ≠ Wire.inp i := by
  intro heq
  unfold refsInpB at h
  rw [heq] at h
  simp at h

theorem runCircuitAux_eq_of_no_input_refs
    (i : Nat)
    (x y : Nat → Bool)
    (hagree : ∀ k, k ≠ i → x k = y k) :
    ∀ (c : Circuit) (prior : List Bool),
      (∀ q, q < c.length →
        refsInpB (c.getD q GATE_DEFAULT) i = false) →
      runCircuitAux x prior c =
        runCircuitAux y prior c := by
  intro c
  induction c with
  | nil =>
      intro prior hno
      rfl
  | cons gd rest ih =>
      intro prior hno
      have hhead :
          refsInpB gd i = false := by
        simpa using hno 0 (by simp)
      have hl :
          getWire x prior gd.lhs =
            getWire y prior gd.lhs :=
        getWire_eq_of_agree_except
          i x y hagree prior gd.lhs
          (wire_ne_input_of_refsInpB_false_left
            gd i hhead)
      have hr :
          getWire x prior gd.rhs =
            getWire y prior gd.rhs :=
        getWire_eq_of_agree_except
          i x y hagree prior gd.rhs
          (wire_ne_input_of_refsInpB_false_right
            gd i hhead)
      let v :=
        evalGate gd.fn
          (getWire x prior gd.lhs)
          (getWire x prior gd.rhs)
      have hv :
          evalGate gd.fn
              (getWire y prior gd.lhs)
              (getWire y prior gd.rhs) = v := by
        simp [v, ← hl, ← hr]
      have htail :
          ∀ q, q < rest.length →
            refsInpB
              (rest.getD q GATE_DEFAULT) i = false := by
        intro q hq
        have h :=
          hno (q + 1) (by simp; omega)
        simpa using h
      have hih :=
        ih (prior := prior ++ [v]) htail
      simp [runCircuitAux, v, hv, hih]

theorem inputs_live_of_lengthMinimal
    {n : Nat}
    {f : (Nat → Bool) → Bool}
    {c : Circuit}
    (hmin : LengthMinimalFor f c)
    (hprofile : GraphTargetProfile n f) :
    ∀ i, i < n → 0 < inpOutDeg c i := by
  intro i hi
  by_cases hzero : inpOutDeg c i = 0
  · obtain ⟨x, y, hagree, hdiff⟩ :=
      hprofile.essential i hi
    have hno :
        ∀ q, q < c.length →
          refsInpB (c.getD q GATE_DEFAULT) i = false := by
      intro q hq
      exact
        refsInpB_false_of_outDeg_zero
          c i q hq hzero
    have hrun :
        runCircuitAux x [] c =
          runCircuitAux y [] c :=
      runCircuitAux_eq_of_no_input_refs
        i x y hagree c [] hno
    have hfalse : False := by
      apply hdiff
      calc
        f x = circuitOutput c x := (hmin.computes x).symm
        _ = circuitOutput c y := by
          unfold circuitOutput
          rw [hrun]
        _ = f y := hmin.computes y
    exact False.elim hfalse
  · omega

private theorem wire_ne_gate_of_refsGateB_eq_false
    (gd : GateDef) (p : Nat) (h : refsGateB gd p = false)
    {w : Wire} (hw : w = gd.lhs ∨ w = gd.rhs) : w ≠ Wire.gate p := by
  rcases hw with rfl | rfl <;>
    (intro heq; unfold refsGateB at h; rw [heq] at h; simp at h)

theorem noRefTo_of_gateOutDeg_zero
    (c : Circuit) (p : Nat)
    (hzero : gateOutDeg c p = 0) :
    noRefTo p c := by
  induction c with
  | nil =>
      trivial
  | cons gd rest ih =>
      have hhead :
          refsGateB gd p = false := by
        cases h : refsGateB gd p with
        | false => rfl
        | true =>
            have hmem :
                0 ∈
                  (List.range (gd :: rest).length).filter
                    (fun q =>
                      refsGateB
                        ((gd :: rest).getD q GATE_DEFAULT) p) :=
              List.mem_filter.mpr ⟨by simp, by simpa using h⟩
            have hpos := List.length_pos_of_mem hmem
            unfold gateOutDeg at hzero
            omega
      refine
        ⟨wire_ne_gate_of_refsGateB_eq_false gd p hhead (Or.inl rfl),
          wire_ne_gate_of_refsGateB_eq_false gd p hhead (Or.inr rfl), ?_⟩
      apply ih
      unfold gateOutDeg at hzero ⊢
      by_cases htail :
          ((List.range rest.length).filter
            (fun q => refsGateB (rest.getD q GATE_DEFAULT) p)).length = 0
      · exact htail
      · have hpos := Nat.pos_of_ne_zero htail
        obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos hpos
        have hqRange : q < rest.length :=
          List.mem_range.mp (List.mem_filter.mp hq).1
        have href : refsGateB (rest.getD q GATE_DEFAULT) p = true :=
          (List.mem_filter.mp hq).2
        have hmemWhole :
            q + 1 ∈
              (List.range (gd :: rest).length).filter
                (fun t =>
                  refsGateB
                    ((gd :: rest).getD t GATE_DEFAULT) p) :=
          List.mem_filter.mpr
            ⟨by simp [hqRange], by simpa [href] using href⟩
        have hposWhole := List.length_pos_of_mem hmemWhole
        exact False.elim (by omega)

theorem gates_live_of_lengthMinimal
    {f : (Nat → Bool) → Bool}
    {c : Circuit}
    (hmin : LengthMinimalFor f c) :
    ∀ p, p + 1 < c.length → 0 < gateOutDeg c p := by
  intro p hpInternal
  by_cases hzero : gateOutDeg c p = 0
  · have hp : p < c.length := by omega
    have hnoref :
        noRefTo p c :=
      noRefTo_of_gateOutDeg_zero c p hzero
    let d := deleteGate p c
    have hwfD :
        WFFrom 0 d := by
      exact WFFrom_deleteGate p c hp hmin.wf hnoref
    have hcompD :
        ∀ x : Nat → Bool,
          circuitOutput d x = f x := by
      intro x
      unfold d circuitOutput
      rw [deleteGate_correct p x c hp hnoref]
      rw [removeAt_getLastD_eq_of_ne_last
        (runCircuitAux x [] c) false p]
      · exact hmin.computes x
      · rw [runCircuitAux_length]
        exact hpInternal
    have hlenD :
        d.length + 1 = c.length := by
      unfold d
      rw [deleteGate_length p c hp]
      omega
    have hle :=
      hmin.minimal d hwfD hcompD
    exact False.elim (by omega)
  · omega

theorem sourceWires_nodup
    (n : Nat) (c : Circuit) :
    (sourceWires n c).Nodup := by
  have map_nodup :
      ∀ {α β : Type} (f : α → β) (xs : List α),
        xs.Nodup →
        (∀ a b, f a = f b → a = b) →
        (xs.map f).Nodup := by
    intro α β f xs
    induction xs with
    | nil =>
        intro hxs hinj
        simp
    | cons a xs ih =>
        intro hxs hinj
        have hparts := List.nodup_cons.mp hxs
        apply List.nodup_cons.mpr
        constructor
        · intro hz
          obtain ⟨b, hb, heq⟩ := List.mem_map.mp hz
          have hba : b = a := hinj _ _ heq
          have hbaMem : a ∈ xs := by
            rw [← hba]
            exact hb
          exact hparts.1 hbaMem
        · exact ih hparts.2 hinj
  unfold sourceWires
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact map_nodup Wire.inp (List.range n) List.nodup_range
      (by intro i j h; cases h; rfl)
  · exact map_nodup Wire.gate (List.range c.length) List.nodup_range
      (by intro i j h; cases h; rfl)
  · intro a ha b hb hab
    obtain ⟨i, hi, hia⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, hjb⟩ := List.mem_map.mp hb
    rw [← hia, ← hjb] at hab
    cases hab

/--
A list with no duplicates contains exactly two elements satisfying
`w == a || w == b` when it contains distinct `a` and `b`.
-/
theorem filter_eq_pair_length
    (xs : List Wire)
    (hnd : xs.Nodup)
    {a b : Wire}
    (ha : a ∈ xs)
    (hb : b ∈ xs)
    (hne : a ≠ b) :
    (xs.filter (fun w => a == w || b == w)).length = 2 := by
  have beq_symm :
      ∀ u v : Wire, (u == v) = (v == u) := by
    intro u v
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro huv
      have huv' : u = v := (beq_iff_eq).mp huv
      subst v
      simp
    · intro hvu
      have hvu' : v = u := (beq_iff_eq).mp hvu
      subst u
      simp
  have count_single :
      ∀ (ys : List Wire) (z : Wire),
        ys.Nodup → z ∈ ys →
          (ys.filter (fun w => w == z)).length = 1 := by
    intro ys
    induction ys with
    | nil =>
        intro z hys hz
        simp at hz
    | cons y ys ih =>
        intro z hys hz
        have hparts := List.nodup_cons.mp hys
        by_cases hyz : y = z
        · subst y
          have hznot : z ∉ ys := hparts.1
          have hneAll : ∀ w ∈ ys, w ≠ z := by
            intro w hw hwz
            apply hznot
            rw [← hwz]
            exact hw
          have hfilter :
              ys.filter (fun w => w == z) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro w hw hp
            apply hneAll w hw
            simpa using hp
          simp [hfilter]
        · have hzys : z ∈ ys := by
            have hzy : z ≠ y := by
              intro h
              exact hyz h.symm
            simpa [hzy] using hz
          have htail := ih z hparts.2 hzys
          simp [hyz, htail]
  have pair_count :
      ∀ (ys : List Wire), ys.Nodup → a ∈ ys → b ∈ ys → a ≠ b →
        (ys.filter (fun w => w == a || w == b)).length = 2 := by
    intro ys
    induction ys with
    | nil =>
        intro hys hays hbys hab
        simp at hays
    | cons y ys ih =>
        intro hys hays hbys hab
        have hparts := List.nodup_cons.mp hys
        by_cases hya : y = a
        · subst y
          have hbys : b ∈ ys := by
            have hba : b ≠ a := hab.symm
            simpa [hba] using hbys
          have htail :
              (ys.filter (fun w => w == a || w == b)).length = 1 := by
            rw [show ys.filter (fun w => w == a || w == b) =
                ys.filter (fun w => w == b) by
                  apply List.filter_congr
                  intro w hw
                  have hwa : w ≠ a := by
                    intro h
                    subst w
                    exact hparts.1 hw
                  simp [hwa]]
            exact count_single ys b hparts.2 hbys
          simp [htail]
        · by_cases hyb : y = b
          · subst y
            have hays : a ∈ ys := by
              have hay : a ≠ b := hab
              simpa [hay] using hays
            have htail :
                (ys.filter (fun w => w == a || w == b)).length = 1 := by
              rw [show ys.filter (fun w => w == a || w == b) =
                  ys.filter (fun w => w == a) by
                    apply List.filter_congr
                    intro w hw
                    have hwb : w ≠ b := by
                      intro h
                      subst w
                      exact hparts.1 hw
                    simp [hwb]]
              exact count_single ys a hparts.2 hays
            simp [htail]
          · have hays : a ∈ ys := by
              have hay : a ≠ y := by
                intro h
                exact hya h.symm
              simpa [hay] using hays
            have hbys : b ∈ ys := by
              have hby : b ≠ y := by
                intro h
                exact hyb h.symm
              simpa [hby] using hbys
            have htail := ih hparts.2 hays hbys hab
            simp [hya, hyb, htail]
  rw [show xs.filter (fun w => a == w || b == w) =
      xs.filter (fun w => w == a || w == b) by
        apply List.filter_congr
        intro w hw
        rw [beq_symm a w, beq_symm b w]]
  exact pair_count xs hnd ha hb hne

theorem sourceReadCount_eq_two_of_operands
    (n : Nat) (c : Circuit)
    {p : Nat} (hp : p < c.length)
    (hlmem :
      (c.get ⟨p, hp⟩).lhs ∈ sourceWires n c)
    (hrmem :
      (c.get ⟨p, hp⟩).rhs ∈ sourceWires n c)
    (hne :
      (c.get ⟨p, hp⟩).lhs ≠
        (c.get ⟨p, hp⟩).rhs) :
    sourceReadCount n c p = 2 := by
  unfold sourceReadCount refsWireB
  rw [getD_eq_get_of_lt c p hp GATE_DEFAULT]
  exact
    filter_eq_pair_length
      (sourceWires n c)
      (sourceWires_nodup n c)
      hlmem hrmem hne

theorem operand_mem_sourceWires
    {n : Nat}
    {f : (Nat → Bool) → Bool}
    {c : Circuit}
    (hmin : LengthMinimalFor f c)
    (hprofile : GraphTargetProfile n f)
    {p : Nat}
    (hp : p < c.length) :
    (c.get ⟨p, hp⟩).lhs ∈ sourceWires n c ∧
    (c.get ⟨p, hp⟩).rhs ∈ sourceWires n c := by
  obtain ⟨hl, hr⟩ :=
    WFFrom_get 0 c hmin.wf p hp
  simp only [Nat.zero_add] at hl hr
  have hextra :=
    no_extra_input_operand_of_lengthMinimal
      hmin hprofile hp
  have hconst :=
    no_const_operand_of_lengthMinimal
      hmin hprofile hp
  constructor
  · cases hw : (c.get ⟨p, hp⟩).lhs with
    | inp i =>
        have hi : i < n :=
          hextra.1 i hw
        simp [sourceWires, hi]
    | gate k =>
        have hk : k < p := by
          rw [hw] at hl
          simpa [wireRefOk] using hl
        simp [sourceWires, Nat.lt_trans hk hp]
    | const b =>
        exact False.elim
          (hconst (Or.inl ⟨b, hw⟩))
  · cases hw : (c.get ⟨p, hp⟩).rhs with
    | inp i =>
        have hi : i < n :=
          hextra.2 i hw
        simp [sourceWires, hi]
    | gate k =>
        have hk : k < p := by
          rw [hw] at hr
          simpa [wireRefOk] using hr
        simp [sourceWires, Nat.lt_trans hk hp]
    | const b =>
        exact False.elim
          (hconst (Or.inr ⟨b, hw⟩))

theorem two_sources_of_lengthMinimal
    {n : Nat}
    {f : (Nat → Bool) → Bool}
    {c : Circuit}
    (hmin : LengthMinimalFor f c)
    (hprofile : GraphTargetProfile n f) :
    ∀ p, p < c.length →
      sourceReadCount n c p = 2 := by
  intro p hp
  obtain ⟨hl, hr⟩ :=
    operand_mem_sourceWires hmin hprofile hp
  exact
    sourceReadCount_eq_two_of_operands
      n c hp hl hr
      (no_duplicate_operand_of_lengthMinimal
        hmin hprofile hp)

theorem graphReduced_of_lengthMinimal
    {n : Nat}
    {f : (Nat → Bool) → Bool}
    {c : Circuit}
    (hmin : LengthMinimalFor f c)
    (hprofile : GraphTargetProfile n f) :
    GraphReduced n c := by
  exact
    { two_sources :=
        two_sources_of_lengthMinimal
          hmin hprofile
      inputs_live :=
        inputs_live_of_lengthMinimal
          hmin hprofile
      gates_live :=
        gates_live_of_lengthMinimal
          hmin }

end L4GraphReducedMinimal
