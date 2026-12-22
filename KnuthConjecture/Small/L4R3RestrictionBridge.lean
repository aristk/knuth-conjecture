import KnuthConjecture.Small.L3StructuralLower
import KnuthConjecture.Small.L4R3CascadeLength

set_option autoImplicit false
namespace L4R3RestrictionBridge
open L4Canonical
open L4R3Antichain
open L4R3CascadeLength
open L4SixGateActualSlack

def dropMap4 (i k : Nat) : Nat :=
  if k < i then k
  else if k = i then 0
  else k - 1

def dropWire4 (i : Nat) : Wire → Wire
  | .inp k => .inp (dropMap4 i k)
  | .gate k => .gate k
  | .const b => .const b

def dropGate4 (i : Nat) (gd : GateDef) : GateDef :=
  { gd with
    lhs := dropWire4 i gd.lhs
    rhs := dropWire4 i gd.rhs }

def dropCircuit4 (i : Nat) (c : Circuit) : Circuit :=
  c.map (dropGate4 i)

def restrictCircuit4
    (i : Nat) (b : Bool) (c : Circuit) : Circuit :=
  dropCircuit4 i (fixInput i b c)

theorem dropCircuit4_length
    (i : Nat) (c : Circuit) :
    (dropCircuit4 i c).length = c.length := by
  simp [dropCircuit4]

theorem restrictCircuit4_length
    (i : Nat) (b : Bool) (c : Circuit) :
    (restrictCircuit4 i b c).length = c.length := by
  simp [restrictCircuit4, dropCircuit4_length,
    fixInput_length]

theorem wireRefOk_dropWire4
    (off i : Nat) (w : Wire)
    (h : wireRefOk off w) :
    wireRefOk off (dropWire4 i w) := by
  cases w with
  | inp k =>
      trivial
  | gate k =>
      exact h
  | const b =>
      trivial

theorem WFFrom_dropCircuit4
    (off i : Nat) (c : Circuit)
    (hwf : WFFrom off c) :
    WFFrom off (dropCircuit4 i c) := by
  induction c generalizing off with
  | nil =>
      trivial
  | cons gd rest ih =>
      rcases hwf with ⟨hl, hr, hrest⟩
      exact
        ⟨wireRefOk_dropWire4 off i gd.lhs hl,
          wireRefOk_dropWire4 off i gd.rhs hr,
          ih (off := off + 1) hrest⟩

theorem WFFrom_restrictCircuit4
    (off i : Nat) (b : Bool) (c : Circuit)
    (hwf : WFFrom off c) :
    WFFrom off (restrictCircuit4 i b c) := by
  exact
    WFFrom_dropCircuit4 off i
      (fixInput i b c)
      (WFFrom_fixInput off i b c hwf)

theorem getWire_dropWire4
    (i : Nat)
    (x : Nat → Bool)
    (prior : List Bool)
    (w : Wire) :
    getWire x prior (dropWire4 i w) =
      getWire (fun k => x (dropMap4 i k))
        prior w := by
  cases w <;> rfl

theorem runCircuitAux_dropCircuit4
    (i : Nat)
    (x : Nat → Bool)
    (prior : List Bool)
    (c : Circuit) :
    runCircuitAux x prior (dropCircuit4 i c) =
      runCircuitAux
        (fun k => x (dropMap4 i k))
        prior c := by
  induction c generalizing prior with
  | nil =>
      rfl
  | cons gd rest ih =>
      simp only [dropCircuit4, List.map_cons,
        runCircuitAux, dropGate4]
      rw [getWire_dropWire4, getWire_dropWire4]
      congr 1
      exact ih _

theorem circuitOutput_dropCircuit4
    (i : Nat)
    (c : Circuit)
    (x : Nat → Bool) :
    circuitOutput (dropCircuit4 i c) x =
      circuitOutput c
        (fun k => x (dropMap4 i k)) := by
  unfold circuitOutput
  rw [runCircuitAux_dropCircuit4]

theorem circuitOutput_restrictCircuit4
    (i : Nat) (b : Bool)
    (c : Circuit)
    (x : Nat → Bool) :
    circuitOutput (restrictCircuit4 i b c) x =
      circuitOutput c
        (upd
          (fun k => x (dropMap4 i k))
          i b) := by
  unfold restrictCircuit4
  rw [circuitOutput_dropCircuit4]
  exact
    fixInput_correct_allX
      i b c
      (fun k => x (dropMap4 i k))

/-- Inserting a fixed bit adds its weight. -/
private theorem count_insert (x : Nat → Bool) (i : Nat) (b : Bool) {n : Nat} (hi : i ≤ n) :
    popcountBelow (n+1) (upd (fun k => x (dropMap4 i k)) i b) =
      popcountBelow n x + (if b then 1 else 0) := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    rw [popcountBelow_succ]
    rfl
  | succ n ih =>
    rw [popcountBelow_succ]
    by_cases h : i = n + 1
    · subst i
      have at_top : upd (fun k => x (dropMap4 (n+1) k)) (n+1) b (n+1) = b := by simp [upd]
      rw [at_top, popcountBelow_upd_ge _ _ (by omega)]
      congr 1
      unfold popcountBelow
      apply List.countP_congr
      intro k hk
      simp only [List.mem_range] at hk
      simp [dropMap4,hk]
    have v : upd (fun k => x (dropMap4 i k)) i b (n+1) = x n := by
      simp [upd,dropMap4, Ne.symm h, Nat.not_lt_of_ge hi]
    rw [ih (by omega), v, popcountBelow_succ]
    omega

theorem MOD3_4_drop_false
    (i : Nat) (hi : i < 4)
    (x : Nat → Bool) :
    MOD 3 0 4
        (upd
          (fun k => x (dropMap4 i k))
          i false) =
      MOD 3 0 3 x := by
  unfold MOD
  rw [count_insert _ _ _ (n := 3) (by omega)]
  simp

theorem MOD3_4_drop_true
    (i : Nat) (hi : i < 4)
    (x : Nat → Bool) :
    MOD 3 0 4
        (upd
          (fun k => x (dropMap4 i k))
          i true) =
      MOD 3 2 3 x := by
  unfold MOD
  rw [count_insert _ _ _ (n := 3) (by omega)]
  apply decide_eq_decide.mpr
  simp only [ite_true]
  omega

theorem restrictCircuit4_false_computes_r0
    (c : Circuit)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x = MOD 3 0 4 x)
    {i : Nat} (hi : i < 4) :
    ∀ x : Nat → Bool,
      circuitOutput
          (restrictCircuit4 i false c) x =
        MOD 3 0 3 x := by
  intro x
  rw [circuitOutput_restrictCircuit4, hcomp]
  exact MOD3_4_drop_false i hi x

theorem restrictCircuit4_true_computes_r2
    (c : Circuit)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x = MOD 3 0 4 x)
    {i : Nat} (hi : i < 4) :
    ∀ x : Nat → Bool,
      circuitOutput
          (restrictCircuit4 i true c) x =
        MOD 3 2 3 x := by
  intro x
  rw [circuitOutput_restrictCircuit4, hcomp]
  exact MOD3_4_drop_true i hi x

theorem dropCircuit4_preserves_output_eq
    (i : Nat)
    {c d : Circuit}
    (hout :
      ∀ x : Nat → Bool,
        circuitOutput d x =
          circuitOutput c x) :
    ∀ x : Nat → Bool,
      circuitOutput (dropCircuit4 i d) x =
        circuitOutput (dropCircuit4 i c) x := by
  intro x
  rw [circuitOutput_dropCircuit4,
      circuitOutput_dropCircuit4]
  exact hout _

/-- Shared absurdity for both `lhs`/`rhs` branches of
    `canonical40_direct_and_not_output`: a blocked direct-AND gate sitting
    at the very last position forces `restrictCircuit4` to compute a
    constant, contradicting `MOD 3 0 3`/`MOD 3 2 3`'s nondegeneracy. -/
private theorem canonical40_direct_and_not_output_case
    (c : Circuit)
    (hcan : Canonical40 c)
    {i p : Nat}
    (hi : i < 4)
    {block : Bool}
    (hblock : BlockedDirectAndAt c i p block)
    (hlast : p + 1 = c.length) :
    False := by
  obtain ⟨out, hout⟩ :=
    blockedDirectAnd_constant_after_fix
      c hcan.1.1 hblock
  have hfixedLen :
      (fixInput i block c).length =
        c.length :=
    fixInput_length i block c
  have hpLastFixed :
      p = (fixInput i block c).length - 1 := by
    rw [hfixedLen]
    omega
  have hconstOut :
      ∀ x : Nat → Bool,
        circuitOutput
            (fixInput i block c) x = out := by
    intro x
    unfold circuitOutput
    have hrunPos :
        0 <
          (runCircuitAux x []
            (fixInput i block c)).length := by
      rw [runCircuitAux_length, hfixedLen,
          hcan.1.2.2]
      omega
    have hne :
        runCircuitAux x []
          (fixInput i block c) ≠ [] := by
      intro hz
      rw [hz] at hrunPos
      simp at hrunPos
    rw [getLastD_eq_getD_last
          _ false hne,
        runCircuitAux_length,
        ← hpLastFixed]
    exact hout x
  have hdropConst :
      ∀ x : Nat → Bool,
        circuitOutput
            (restrictCircuit4 i block c) x =
          out := by
    intro x
    unfold restrictCircuit4
    rw [circuitOutput_dropCircuit4]
    exact hconstOut _
  cases hb : block with
  | false =>
      obtain ⟨x, hx⟩ :=
        (mod3_3_not_const_nor_proj
          0 (by omega)).1 out
      apply hx
      calc
        MOD 3 0 3 x =
            circuitOutput
              (restrictCircuit4 i block c) x := by
          rw [hb]
          exact
            (restrictCircuit4_false_computes_r0
              c hcan.1.2.1 hi x).symm
        _ = out := hdropConst x
  | true =>
      obtain ⟨x, hx⟩ :=
        (mod3_3_not_const_nor_proj
          2 (by omega)).1 out
      apply hx
      calc
        MOD 3 2 3 x =
            circuitOutput
              (restrictCircuit4 i block c) x := by
          rw [hb]
          exact
            (restrictCircuit4_true_computes_r2
              c hcan.1.2.1 hi x).symm
        _ = out := hdropConst x

theorem canonical40_direct_and_not_output
    (c : Circuit)
    (hcan : Canonical40 c)
    {i p : Nat}
    (hi : i < 4)
    (hp : IsDirectAndConsumerAt c i p) :
    p + 1 < c.length := by
  rcases hp with
    ⟨hpLt, a, b, cc, hfn, hside⟩
  apply Classical.byContradiction
  intro hnot
  have hlast : p + 1 = c.length := by omega
  rcases hside with hleft | hright
  · exact canonical40_direct_and_not_output_case
      c hcan hi
      ⟨hpLt, a, b, cc, hfn, Or.inl ⟨hleft, rfl⟩⟩
      hlast
  · exact canonical40_direct_and_not_output_case
      c hcan hi
      ⟨hpLt, a, b, cc, hfn, Or.inr ⟨hright, rfl⟩⟩
      hlast

theorem true_blocked_internal_cascade_impossible
    (c : Circuit)
    (hcan : Canonical40 c)
    {i posQ posP posR : Nat}
    (hi : i < 4)
    (hQ :
      BlockedDirectAndAt c i posQ true)
    (hP :
      IsDirectAndConsumerAt c i posP)
    (hneQP : posQ ≠ posP)
    (hRlt : posR < c.length)
    (hRread : ReadsGateAt c posR posQ)
    (hRinternal : posR + 1 < c.length) :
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
  have hwfFixed :
      WFFrom 0 fixed :=
    WFFrom_fixInput 0 i true c hcan.1.1
  obtain ⟨outQ, houtQ⟩ :=
    blockedDirectAnd_constant_after_fix
      c hcan.1.1 hQ
  have hdegP :
      DegenAllX fixed posP :=
    directAnd_degen_after_fix
      c hcan.1.1 hP
  have hRreadFixed :
      ReadsGateAt fixed posR posQ :=
    fixInput_preserves_gate_read
      c i true hRlt hRread
  have hlenFixed :
      fixed.length = c.length :=
    fixInput_length i true c
  obtain
    ⟨d, hwfD, houtD, hlenD⟩ :=
    elimination_step_cascade_length
      fixed hwfFixed
      posQ posP posR
      (by
        simpa [hlenFixed] using hQ.1)
      (by
        simpa [hlenFixed] using hP.1)
      (by
        simpa [hlenFixed] using hRlt)
      hneQP
      (by
        intro hEq
        subst posR
        have hanti :=
          canonical40_direct_and_antichain
            c hcan hQdirect hP
        exact hanti hRread)
      (by
        simpa [hlenFixed] using hQinternal)
      (by
        simpa [hlenFixed] using hPinternal)
      (by
        simpa [hlenFixed] using hRinternal)
      outQ houtQ hdegP hRreadFixed
  let d3 := dropCircuit4 i d
  have hwfD3 :
      WFFrom 0 d3 :=
    WFFrom_dropCircuit4 0 i d hwfD
  have hcompD3 :
      ∀ x : Nat → Bool,
        circuitOutput d3 x =
          MOD 3 2 3 x := by
    intro x
    unfold d3
    rw [circuitOutput_dropCircuit4]
    rw [houtD]
    unfold fixed
    rw [fixInput_correct_allX]
    rw [hcan.1.2.1]
    exact MOD3_4_drop_true i hi x
  have hlower :
      4 ≤ d3.length :=
    L3StructuralLower.lower_r2_wf hwfD3 hcompD3
  have hlenD3 :
      d3.length = d.length :=
    dropCircuit4_length i d
  rw [hlenD3] at hlower
  rw [hlenFixed] at hlenD
  rw [hcan.1.2.2] at hlenD
  omega

theorem canonical40_true_blocked_consumer_is_output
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
    ∃ posR : Nat,
      posR + 1 = c.length ∧
      ReadsGateAt c posR posQ := by
  have hQinternal :=
    canonical40_direct_and_not_output
      c hcan hi
      (BlockedDirectAndAt.isDirect hQ)
  obtain
    ⟨posR, hRlt, hRread, _huniq⟩ :=
    canonical40_internal_and_has_unique_consumer
      c hcan hQinternal hQfn
  have hRout :
      posR + 1 = c.length := by
    apply Classical.byContradiction
    intro hne
    have hRinternal :
        posR + 1 < c.length := by omega
    exact
      true_blocked_internal_cascade_impossible
        c hcan hi hQ hP hneQP
        hRlt hRread hRinternal
  exact ⟨posR, hRout, hRread⟩

end L4R3RestrictionBridge
