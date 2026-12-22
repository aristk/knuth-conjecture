import KnuthConjecture.Small.L4R1Paths

set_option autoImplicit false
namespace L4R1Extraction
open R1Star
open CircuitTwoBadBridge
open L4R1PairView
open L4R1Paths
open L4GraphReducedMinimal
open L4ActualGraphCounts
open L4MODGraphProfile
open L4Canonical

def IsNonlinearAt (c : Circuit) (p : Nat) : Prop :=
  ∃ a b cc : Bool,
    (c.getD p GATE_DEFAULT).fn =
      GateFn.andLike a b cc

def HasGoodBranch (c : Circuit) (i : Nat) : Prop :=
  ∃ p : Nat, ∃ bias : Bool,
    ∃ _P : PrivateXorInto c i p,
      p < c.length ∧
      (c.getD p GATE_DEFAULT).fn =
        GateFn.xorLike bias ∧
      2 ≤ gateOutDeg c p

structure FirstNonlinear
    (c : Circuit) (i : Nat) where
  first : Nat
  first_lt : first < c.length
  first_nonlinear : IsNonlinearAt c first
  depends : SynDepends c i (.gate first)
  first_min :
    ∀ q, q < c.length →
      IsNonlinearAt c q →
      SynDepends c i (.gate q) →
      first ≤ q

theorem pairView_upd_i
    {c : Circuit}
    {i j : Nat}
    {Z : Type}
    {kind : Z → SliceKind}
    (V : PairView c i j kind)
    (x y b : Bool)
    (z : Z) :
    upd (V.embed x y z) i b =
      V.embed b y z := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [upd, V.at_i]
  · by_cases hkj : k = j
    · subst k
      simp [upd, hki, V.at_j]
    · have hoff :=
        V.off_pair x y b y z k hki hkj
      simp [upd, hki, hoff]

theorem evalGate_xor_flip
    (bias l0 l1 r0 r1 : Bool) :
    xor
        (evalGate (.xorLike bias) l0 r0)
        (evalGate (.xorLike bias) l1 r1) =
      xor (xor l0 l1) (xor r0 r1) := by
  cases bias <;>
    cases l0 <;> cases l1 <;>
    cases r0 <;> cases r1 <;> rfl

def WireHasConstFlip
    (c : Circuit) (i : Nat) (w : Wire) : Prop :=
  ∃ d : Bool,
    ∀ x : Nat → Bool,
      xor
          (computedWire c (upd x i false) w)
          (computedWire c (upd x i true) w) =
        d

theorem wire_has_const_flip_of_dependent_xor
    (c : Circuit) (hwf : WF c)
    (i : Nat)
    (hxor :
      ∀ q, q < c.length →
        SynDepends c i (.gate q) →
        ∃ bias : Bool,
          (c.getD q GATE_DEFAULT).fn =
            GateFn.xorLike bias) :
    ∀ bound : Nat,
      bound ≤ c.length →
      ∀ w : Wire,
        wireRefOk bound w →
        WireHasConstFlip c i w := by
  intro bound
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
      intro hbound w href
      cases w with
      | inp k =>
          by_cases hki : k = i
          · subst k
            refine ⟨true, ?_⟩
            intro x
            simp [computedWire,
              getWire, upd]
          · refine ⟨false, ?_⟩
            intro x
            simp [computedWire,
              getWire, upd, hki]
      | const b =>
          refine ⟨false, ?_⟩
          intro x
          simp [computedWire,
            getWire]
      | gate q =>
          have hqBound : q < bound := by
            simpa [wireRefOk] using href
          have hqC : q < c.length :=
            Nat.lt_of_lt_of_le hqBound hbound
          by_cases hdep :
              SynDepends c i (.gate q)
          · obtain ⟨bias, hfn⟩ :=
              hxor q hqC hdep
            have href0 :=
              WFFrom_getD 0 c
                (by simpa [WF] using hwf)
                q hqC
            have hrefq :
                wireRefOk q
                    (c.getD q GATE_DEFAULT).lhs ∧
                  wireRefOk q
                    (c.getD q GATE_DEFAULT).rhs := by
              simpa [Nat.zero_add] using href0
            obtain ⟨dl, hdl⟩ :=
              ih q hqBound
                (Nat.le_of_lt hqC)
                (c.getD q GATE_DEFAULT).lhs
                hrefq.1
            obtain ⟨dr, hdr⟩ :=
              ih q hqBound
                (Nat.le_of_lt hqC)
                (c.getD q GATE_DEFAULT).rhs
                hrefq.2
            refine ⟨xor dl dr, ?_⟩
            intro x
            rw [R1Star.computedWire_gate,
                R1Star.computedWire_gate,
                gateValue_eval c hwf
                  (upd x i false) hqC,
                gateValue_eval c hwf
                  (upd x i true) hqC,
                hfn,
                evalGate_xor_flip,
                hdl x, hdr x]
          · refine ⟨false, ?_⟩
            intro x
            have hagree :
                ∀ k, k ≠ i →
                  upd x i false k =
                    upd x i true k := by
              intro k hki
              simp [upd, hki]
            have heq :=
              gateValue_eq_of_not_synDepends
                c hwf hqC hdep
                (upd x i false)
                (upd x i true)
                hagree
            rw [R1Star.computedWire_gate,
                R1Star.computedWire_gate,
                heq]
            cases gateValue c (upd x i true) q <;>
              rfl

theorem output_has_const_flip_of_dependent_xor
    (c : Circuit) (hwf : WF c)
    (i : Nat)
    (hinput : inpOutDeg c i = 1)
    (hxor :
      ∀ q, q < c.length →
        SynDepends c i (.gate q) →
        ∃ bias : Bool,
          (c.getD q GATE_DEFAULT).fn =
            GateFn.xorLike bias) :
    ∃ d : Bool,
      ∀ x : Nat → Bool,
        xor
            (circuitOutput c (upd x i false))
            (circuitOutput c (upd x i true)) =
          d := by
  have hpos : 0 < c.length := by
    by_cases hp : 0 < c.length
    · exact hp
    · have hzero : c.length = 0 := by omega
      unfold inpOutDeg at hinput
      simp [hzero] at hinput
  let last := c.length - 1
  have hlast : last < c.length := by
    dsimp [last]
    omega
  have href :
      wireRefOk c.length (.gate last) := by
    simpa [wireRefOk] using hlast
  obtain ⟨d, hd⟩ :=
    wire_has_const_flip_of_dependent_xor
      c hwf i hxor
      c.length (Nat.le_refl _)
      (.gate last) href
  refine ⟨d, ?_⟩
  intro x
  have hx := hd x
  rw [R1Star.computedWire_gate,
      R1Star.computedWire_gate] at hx
  rw [circuitOutput_eq_gateValue_last
        c (upd x i false) hpos,
      circuitOutput_eq_gateValue_last
        c (upd x i true) hpos]
  exact hx

def otherInput4 (i : Nat) : Nat :=
  if i = 0 then 1 else 0

theorem otherInput4_lt
    (i : Nat) (_hi : i < 4) :
    otherInput4 i < 4 := by
  unfold otherInput4
  split <;> omega

theorem otherInput4_ne
    (i : Nat) :
    i ≠ otherInput4 i := by
  unfold otherInput4
  split <;> omega

theorem exists_nonlinear_dep_of_pairView
    (c : Circuit) (hwf : WF c)
    {i j : Nat} {Z : Type} {kind : Z → SliceKind}
    (V : PairView c i j kind) {zL : Z} (hL : kind zL = .left)
    (hinput : inpOutDeg c i = 1) :
    ∃ q : Nat,
      q < c.length ∧
      IsNonlinearAt c q ∧
      SynDepends c i (.gate q) := by
  apply Classical.byContradiction
  intro hnone
  have hxor :
      ∀ q, q < c.length →
        SynDepends c i (.gate q) →
        ∃ bias : Bool,
          (c.getD q GATE_DEFAULT).fn =
            GateFn.xorLike bias := by
    intro q hq hdep
    cases hfn :
        (c.getD q GATE_DEFAULT).fn with
    | xorLike bias =>
        exact ⟨bias, rfl⟩
    | andLike a b cc =>
        exfalso
        exact hnone
          ⟨q, hq, ⟨a, b, cc, hfn⟩, hdep⟩
  obtain ⟨d, hd⟩ :=
    output_has_const_flip_of_dependent_xor
      c hwf i hinput hxor
  have h0 :=
    hd (V.embed false false zL)
  have h1 :=
    hd (V.embed false true zL)
  rw [pairView_upd_i
        V false false false zL,
      pairView_upd_i
        V false false true zL,
      V.computes,
      V.computes] at h0
  rw [pairView_upd_i
        V false true false zL,
      pairView_upd_i
        V false true true zL,
      V.computes,
      V.computes] at h1
  have hdTrue : d = true := by
    simpa [target, sliceF, hL] using h0.symm
  have hdFalse : d = false := by
    simpa [target, sliceF, hL] using h1.symm
  rw [hdTrue] at hdFalse
  contradiction

theorem exists_nonlinear_dep_MOD3_4
    (r : Nat) (hr : r < 3) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r 4) c)
    {i : Nat} (hi : i < 4) (hinput : inpOutDeg c i = 1) :
    ∃ q, q < c.length ∧ IsNonlinearAt c q ∧ SynDepends c i (.gate q) := by
  let D := MOD3PairViewData.of_computes r hr c hmin.computes
    hi (otherInput4_lt i hi) (otherInput4_ne i)
  exact exists_nonlinear_dep_of_pairView c hmin.wf D.view D.left hinput

theorem exists_first_nonlinear_MOD3_4
    (r : Nat) (hr : r < 3)
    (c : Circuit)
    (hmin :
      LengthMinimalFor (MOD 3 r 4) c)
    {i : Nat}
    (hi : i < 4)
    (hinput : inpOutDeg c i = 1) :
    Nonempty (FirstNonlinear c i) := by
  obtain ⟨q, hq, hnl, hdep⟩ :=
    exists_nonlinear_dep_MOD3_4
      r hr c hmin hi hinput
  obtain ⟨m, hm, hminimal⟩ :=
    exists_min_of_witness
      (fun p =>
        p < c.length ∧
        IsNonlinearAt c p ∧
        SynDepends c i (.gate p))
      q ⟨hq, hnl, hdep⟩
  exact
    ⟨{
      first := m
      first_lt := hm.1
      first_nonlinear := hm.2.1
      depends := hm.2.2
      first_min := by
        intro p hp hpn hpd
        exact hminimal p ⟨hp, hpn, hpd⟩
    }⟩

theorem privatePath_before_first_nonlinear
    (c : Circuit) (hwf : WF c)
    {n : Nat} (hred : GraphReduced n c)
    {i : Nat}
    (hinput : inpOutDeg c i = 1)
    (hnoGood : ¬ HasGoodBranch c i)
    (F : FirstNonlinear c i) :
    ∀ bound : Nat,
      bound ≤ F.first →
      ∀ w : Wire,
        wireRefOk bound w →
        SynDepends c i w →
        PrivateXorPath c i w := by
  intro bound
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
      intro hbound w href hdep
      cases w with
      | inp k =>
          cases hdep
          exact .input
      | const b =>
          cases hdep
      | gate q =>
          have hqBound : q < bound := by
            simpa [wireRefOk] using href
          have hqFirst : q < F.first :=
            Nat.lt_of_lt_of_le hqBound hbound
          have hqC : q < c.length :=
            Nat.lt_trans hqFirst F.first_lt
          cases hfn :
              (c.getD q GATE_DEFAULT).fn with
          | andLike a b cc =>
              have hle :=
                F.first_min q hqC
                  ⟨a, b, cc, hfn⟩ hdep
              omega
          | xorLike bias =>
              have href0 :=
                WFFrom_getD 0 c
                  (by simpa [WF] using hwf)
                  q hqC
              have hrefq :
                  wireRefOk q
                      (c.getD q GATE_DEFAULT).lhs ∧
                    wireRefOk q
                      (c.getD q GATE_DEFAULT).rhs := by
                simpa [Nat.zero_add] using href0
              cases hdep with
              | gate_l p hsub =>
                  have Psub :=
                    ih q hqBound
                      (Nat.le_of_lt hqFirst)
                      (c.getD q GATE_DEFAULT).lhs
                      hrefq.1 hsub
                  by_cases hprivate :
                      gateOutDeg c q = 1
                  · exact
                      .gate_l q bias hfn
                        hprivate Psub
                  · have hqInternal :
                      q + 1 < c.length := by
                      have hqSucc : Nat.succ q ≤ F.first :=
                        Nat.succ_le_of_lt hqFirst
                      exact
                        Nat.lt_of_le_of_lt
                          hqSucc F.first_lt
                    have hpos :
                        0 < gateOutDeg c q :=
                      hred.gates_live q hqInternal
                    have hbranch :
                        2 ≤ gateOutDeg c q := by omega
                    exfalso
                    apply hnoGood
                    exact
                      ⟨q, bias,
                        {
                          carrier :=
                            (c.getD q
                              GATE_DEFAULT).lhs
                          carrier_path := Psub
                          carrier_operand :=
                            Or.inl rfl
                          input_deg1 := hinput
                        },
                        hqC, hfn, hbranch⟩
              | gate_r p hsub =>
                  have Psub :=
                    ih q hqBound
                      (Nat.le_of_lt hqFirst)
                      (c.getD q GATE_DEFAULT).rhs
                      hrefq.2 hsub
                  by_cases hprivate :
                      gateOutDeg c q = 1
                  · exact
                      .gate_r q bias hfn
                        hprivate Psub
                  · have hqInternal :
                      q + 1 < c.length := by
                      have hqSucc : Nat.succ q ≤ F.first :=
                        Nat.succ_le_of_lt hqFirst
                      exact
                        Nat.lt_of_le_of_lt
                          hqSucc F.first_lt
                    have hpos :
                        0 < gateOutDeg c q :=
                      hred.gates_live q hqInternal
                    have hbranch :
                        2 ≤ gateOutDeg c q := by omega
                    exfalso
                    apply hnoGood
                    exact
                      ⟨q, bias,
                        {
                          carrier :=
                            (c.getD q
                              GATE_DEFAULT).rhs
                          carrier_path := Psub
                          carrier_operand :=
                            Or.inr rfl
                          input_deg1 := hinput
                        },
                        hqC, hfn, hbranch⟩

theorem first_nonlinear_private_into
    (c : Circuit) (hwf : WF c)
    {n : Nat} (hred : GraphReduced n c)
    {i : Nat}
    (hinput : inpOutDeg c i = 1)
    (hnoGood : ¬ HasGoodBranch c i)
    (F : FirstNonlinear c i) :
    Nonempty (PrivateXorInto c i F.first) := by
  have href0 :=
    WFFrom_getD 0 c
      (by simpa [WF] using hwf)
      F.first F.first_lt
  have href :
      wireRefOk F.first
          (c.getD F.first GATE_DEFAULT).lhs ∧
        wireRefOk F.first
          (c.getD F.first GATE_DEFAULT).rhs := by
    simpa [Nat.zero_add] using href0
  cases F.depends with
  | gate_l p hsub =>
      have P :=
        privatePath_before_first_nonlinear
          c hwf hred hinput hnoGood F
          F.first (Nat.le_refl _)
          (c.getD F.first GATE_DEFAULT).lhs
          href.1 hsub
      exact
        ⟨{
          carrier :=
            (c.getD F.first
              GATE_DEFAULT).lhs
          carrier_path := P
          carrier_operand := Or.inl rfl
          input_deg1 := hinput
        }⟩
  | gate_r p hsub =>
      have P :=
        privatePath_before_first_nonlinear
          c hwf hred hinput hnoGood F
          F.first (Nat.le_refl _)
          (c.getD F.first GATE_DEFAULT).rhs
          href.2 hsub
      exact
        ⟨{
          carrier :=
            (c.getD F.first
              GATE_DEFAULT).rhs
          carrier_path := P
          carrier_operand := Or.inr rfl
          input_deg1 := hinput
        }⟩

theorem bool_eq_not_of_ne
    (u b : Bool)
    (h : u ≠ b) :
    u = !b := by
  cases u <;> cases b <;> simp_all

theorem first_nonlinear_bad_witness_of_profile
    {n : Nat} {f : (Nat → Bool) → Bool}
    (c : Circuit)
    (hmin : LengthMinimalFor f c)
    (profile : GraphTargetProfile n f)
    (hred : GraphReduced n c)
    {i : Nat}
    (hinput : inpOutDeg c i = 1)
    (hnoGood : ¬ HasGoodBranch c i)
    (F : FirstNonlinear c i) :
    Nonempty (BadWitness c i) := by
  have hwf : WF c := by
    simpa [WF] using hmin.wf
  obtain ⟨P⟩ :=
    first_nonlinear_private_into
      c hwf hred hinput hnoGood F
  obtain ⟨a, b, cc, hfn⟩ :=
    F.first_nonlinear
  have href0 :=
    WFFrom_getD 0 c hmin.wf
      F.first F.first_lt
  have href :
      wireRefOk F.first
          (c.getD F.first GATE_DEFAULT).lhs ∧
        wireRefOk F.first
          (c.getD F.first GATE_DEFAULT).rhs := by
    simpa [Nat.zero_add] using href0
  have hnodup :
      (c.getD F.first GATE_DEFAULT).lhs ≠
        (c.getD F.first GATE_DEFAULT).rhs := by
    have h :=
      no_duplicate_operand_of_lengthMinimal
        hmin profile F.first_lt
    rw [getD_eq_get_of_lt
      c F.first F.first_lt GATE_DEFAULT]
    exact h
  rcases P.carrier_operand with hleft | hright
  · let blocker :=
      (c.getD F.first GATE_DEFAULT).rhs
    have hblockerNoSelf :
        ¬ SynDepends c i blocker := by
      intro hdep
      have Q :=
        privatePath_before_first_nonlinear
          c hwf hred hinput hnoGood F
          F.first (Nat.le_refl _)
          blocker href.2 hdep
      have hcar :=
        private_carriers_eq_of_same_boundary
          c hwf F.first_lt hinput
          P.carrier_path Q
          (Or.inl hleft)
          (Or.inr rfl)
      apply hnodup
      rw [hleft]
      exact hcar
    have hside :=
      wire_side_of_refOk href.1
    have hsideP :
        (∀ k, P.carrier = Wire.gate k → k ≤ F.first) ∧
          P.carrier ≠ Wire.gate F.first := by
      rw [← hleft]
      exact hside
    have hattain :
        ∃ x : Nat → Bool,
          computedWire c x blocker = b := by
      apply Classical.byContradiction
      intro hnone
      have hopp :
          ∀ x : Nat → Bool,
            computedWire c x blocker = !b := by
        intro x
        apply bool_eq_not_of_ne
        intro heq
        exact hnone ⟨x, heq⟩
      have hdeg :
          DegenAllX c F.first := by
        right
        refine
          ⟨P.carrier, xor a cc,
            hsideP.1, hsideP.2, ?_⟩
        intro x
        change
          gateValue c x F.first =
            xor
              (computedWire c x P.carrier)
              (xor a cc)
        rw [gateValue_eval
              c hwf x F.first_lt,
            hfn, hleft]
        change
          evalGate
              (.andLike a b cc)
              (computedWire c x P.carrier)
              (computedWire c x blocker) =
            xor
              (computedWire c x P.carrier)
              (xor a cc)
        rw [hopp x]
        cases a <;> cases b <;>
          cases cc <;>
          cases computedWire c x P.carrier <;>
          rfl
      exact
        (no_DegenAllX_of_lengthMinimal
          hmin profile F.first_lt) hdeg
    refine
      ⟨{
        first := F.first
        first_lt := F.first_lt
        prefixPath := P
        first_nonlinear :=
          ⟨a, b, cc, hfn⟩
        first_min := by
          intro q hq hqnl hqdep
          exact F.first_min q hq hqnl hqdep
        blocker := blocker
        blocker_operand :=
          Or.inl ⟨hleft, rfl⟩
        blocker_no_self := hblockerNoSelf
        blockValue := b
        block_kills := by
          intro _ v hv
          subst v
          rw [ite_eq_left hleft, hfn]
          cases a <;> cases b <;> cases cc <;> rfl
        blocker_attains := hattain
      }⟩
  · let blocker :=
      (c.getD F.first GATE_DEFAULT).lhs
    have hnotLeft :
        (c.getD F.first GATE_DEFAULT).lhs ≠
          P.carrier := by
      intro heq
      apply hnodup
      exact heq.trans hright.symm
    have hblockerNoSelf :
        ¬ SynDepends c i blocker := by
      intro hdep
      have Q :=
        privatePath_before_first_nonlinear
          c hwf hred hinput hnoGood F
          F.first (Nat.le_refl _)
          blocker href.1 hdep
      have hcar :=
        private_carriers_eq_of_same_boundary
          c hwf F.first_lt hinput
          P.carrier_path Q
          (Or.inr hright)
          (Or.inl rfl)
      apply hnodup
      exact hcar.symm.trans hright.symm
    have hside :=
      wire_side_of_refOk href.2
    have hsideP :
        (∀ k, P.carrier = Wire.gate k → k ≤ F.first) ∧
          P.carrier ≠ Wire.gate F.first := by
      rw [← hright]
      exact hside
    have hattain :
        ∃ x : Nat → Bool,
          computedWire c x blocker = a := by
      apply Classical.byContradiction
      intro hnone
      have hopp :
          ∀ x : Nat → Bool,
            computedWire c x blocker = !a := by
        intro x
        apply bool_eq_not_of_ne
        intro heq
        exact hnone ⟨x, heq⟩
      have hdeg :
          DegenAllX c F.first := by
        right
        refine
          ⟨P.carrier, xor b cc,
            hsideP.1, hsideP.2, ?_⟩
        intro x
        change
          gateValue c x F.first =
            xor
              (computedWire c x P.carrier)
              (xor b cc)
        rw [gateValue_eval
              c hwf x F.first_lt,
            hfn, hright]
        change
          evalGate
              (.andLike a b cc)
              (computedWire c x blocker)
              (computedWire c x P.carrier) =
            xor
              (computedWire c x P.carrier)
              (xor b cc)
        rw [hopp x]
        cases a <;> cases b <;>
          cases cc <;>
          cases computedWire c x P.carrier <;>
          rfl
      exact
        (no_DegenAllX_of_lengthMinimal
          hmin profile F.first_lt) hdeg
    refine
      ⟨{
        first := F.first
        first_lt := F.first_lt
        prefixPath := P
        first_nonlinear :=
          ⟨a, b, cc, hfn⟩
        first_min := by
          intro q hq hqnl hqdep
          exact F.first_min q hq hqnl hqdep
        blocker := blocker
        blocker_operand :=
          Or.inr ⟨hright, rfl⟩
        blocker_no_self := hblockerNoSelf
        blockValue := a
        block_kills := by
          intro _ v hv
          subst v
          rw [ite_eq_right hnotLeft, hfn]
          cases a <;> cases b <;> cases cc <;> rfl
        blocker_attains := hattain
      }⟩

theorem first_nonlinear_bad_witness
    (r : Nat) (hr : r < 3) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r 4) c)
    (hred : GraphReduced 4 c) {i : Nat} (_hi : i < 4)
    (hinput : inpOutDeg c i = 1) (hnoGood : ¬ HasGoodBranch c i)
    (F : FirstNonlinear c i) : Nonempty (BadWitness c i) :=
  first_nonlinear_bad_witness_of_profile c hmin
    (MOD3_4_graphTargetProfile r hr) hred hinput hnoGood F

theorem degree_one_good_or_bad
    (r : Nat) (hr : r < 3)
    (c : Circuit)
    (hmin :
      LengthMinimalFor (MOD 3 r 4) c)
    {i : Nat}
    (hi : i < 4)
    (hinput : inpOutDeg c i = 1) :
    HasGoodBranch c i ∨
      Nonempty (BadWitness c i) := by
  by_cases hgood : HasGoodBranch c i
  · exact Or.inl hgood
  · have hred :
        GraphReduced 4 c :=
      graphReduced_of_lengthMinimal_MOD3_4
        r hr c hmin
    obtain ⟨F⟩ :=
      exists_first_nonlinear_MOD3_4
        r hr c hmin hi hinput
    exact
      Or.inr
        (first_nonlinear_bad_witness
          r hr c hmin hred
          hi hinput hgood F)

end L4R1Extraction
