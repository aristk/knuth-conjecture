import KnuthConjecture.Foundations.BooleanRing
import KnuthConjecture.Small.L4R1Extraction

set_option autoImplicit false
namespace L4R1GoodCollision
open R1Star
open CircuitTwoBadBridge
open L4R1PairView
open L4R1Paths
open L4R1Extraction
open L4GraphReducedMinimal

theorem private_pair_dominator
    (c : Circuit) (hwf : WF c)
    {i j p : Nat}
    {Z : Type} {kind : Z → SliceKind}
    (V : PairView c i j kind)
    (Pi : PrivateXorInto c i p)
    (Pj : PrivateXorInto c j p)
    (hp : p < c.length) :
    ∀ x y x' y' z,
      gateValue c (V.embed x y z) p =
        gateValue c (V.embed x' y' z) p →
      target kind x y z =
        target kind x' y' z := by
  intro x y x' y' z hgate
  have hagree :
      ∀ k, k ≠ i → k ≠ j →
        V.embed x y z k =
          V.embed x' y' z k :=
    V.off_pair x y x' y' z
  have hGateAll :=
    two_private_prefix_gate_eq
      c hwf Pi Pj hp
      (V.embed x y z)
      (V.embed x' y' z)
      hagree hgate
  have hpos : 0 < c.length :=
    Nat.zero_lt_of_lt hp
  let last := c.length - 1
  have hlast : last < c.length := by
    dsimp [last]
    omega
  by_cases hlastP : last = p
  · rw [← V.computes x y z,
        ← V.computes x' y' z,
        circuitOutput_eq_gateValue_last
          c (V.embed x y z) hpos,
        circuitOutput_eq_gateValue_last
          c (V.embed x' y' z) hpos]
    change
      gateValue c (V.embed x y z) last =
        gateValue c (V.embed x' y' z) last
    simpa [hlastP] using hgate
  · have hiRead :
        gateReads c p Pi.carrier :=
      Pi.carrier_operand
    have hjRead :
        gateReads c p Pj.carrier :=
      Pj.carrier_operand
    have hnotI :
        ¬ CircuitTwoBadBridge.PrivateXorPath.HasGate
            Pi.carrier_path last := by
      intro h
      have hlt :=
        CircuitTwoBadBridge.PrivateXorPath.hasGate_lt_boundary
          c hwf
          (P := Pi.carrier_path)
          hp hiRead h
      have hle : p ≤ last := by
        dsimp [last]
        omega
      exact
        (Nat.not_lt_of_ge hle) hlt
    have hnotJ :
        ¬ CircuitTwoBadBridge.PrivateXorPath.HasGate
            Pj.carrier_path last := by
      intro h
      have hlt :=
        CircuitTwoBadBridge.PrivateXorPath.hasGate_lt_boundary
          c hwf
          (P := Pj.carrier_path)
          hp hjRead h
      have hle : p ≤ last := by
        dsimp [last]
        omega
      exact
        (Nat.not_lt_of_ge hle) hlt
    have hlastEq :=
      hGateAll
        c.length (Nat.le_refl _)
        last hlast
        hnotI hnotJ hlastP
    rw [← V.computes x y z,
        ← V.computes x' y' z,
        circuitOutput_eq_gateValue_last
          c (V.embed x y z) hpos,
        circuitOutput_eq_gateValue_last
          c (V.embed x' y' z) hpos]
    exact hlastEq

/-- Shared shape of `hnotI`/`hnotJ` inside `pairAffine_gate_before_private_pair`:
    an `andLike` gate before a private XOR carrier's position cannot be
    synthetically depended on by that carrier's own input. -/
private theorem not_synDepends_of_private_xor_before
    (c : Circuit) (hwf : WF c) {k p bound : Nat}
    (P : PrivateXorInto c k p) (hp : p < c.length)
    (hboundP : bound < p)
    {a b cc : Bool}
    (hfn : (c.getD bound GATE_DEFAULT).fn = GateFn.andLike a b cc) :
    ¬ SynDepends c k (.gate bound) := by
  intro hdep
  have hmem :=
    synDepends_before_boundary_hasGate
      c hwf P.carrier_path hp P.carrier_operand
      P.input_deg1 hboundP hdep
  obtain ⟨bias, hx, _⟩ := hasGate_is_private_xor hmem
  rw [hfn] at hx
  contradiction

theorem pairAffine_gate_before_private_pair
    (c : Circuit) (hwf : WF c)
    {i j p : Nat}
    {Z : Type} {kind : Z → SliceKind}
    (V : PairView c i j kind)
    (Pi : PrivateXorInto c i p)
    (Pj : PrivateXorInto c j p)
    (hp : p < c.length) :
    ∀ bound : Nat,
      bound ≤ p →
      ∀ q : Nat, q < bound →
        PairAffineWire c V (.gate q) := by
  intro bound
  induction bound with
  | zero =>
      intro hbound q hq
      simp at hq
  | succ bound ih =>
      intro hbound q hq
      by_cases hqb : q < bound
      · exact
          ih
            (Nat.le_trans
              (Nat.le_succ bound) hbound)
            q hqb
      · have hqle : q ≤ bound :=
          Nat.le_of_lt_succ hq
        have hble : bound ≤ q :=
          Nat.le_of_not_gt hqb
        have hqe : q = bound :=
          Nat.le_antisymm hqle hble
        subst q
        have hboundP : bound < p :=
          Nat.lt_of_lt_of_le
            (Nat.lt_succ_self bound) hbound
        have hboundC : bound < c.length :=
          Nat.lt_trans hboundP hp
        have href0 :=
          WFFrom_getD 0 c
            (by simpa [WF] using hwf)
            bound hboundC
        have href :
            wireRefOk bound
                (c.getD bound GATE_DEFAULT).lhs ∧
              wireRefOk bound
                (c.getD bound GATE_DEFAULT).rhs := by
          simpa [Nat.zero_add] using href0
        have wire_form :
            ∀ w : Wire,
              wireRefOk bound w →
              PairAffineWire c V w := by
          intro w hrefw
          cases w with
          | inp k =>
              exact pairAffine_input c V
          | const b =>
              exact pairAffine_const c V b
          | gate r =>
              exact
                ih
                  (Nat.le_trans
                    (Nat.le_succ bound) hbound)
                  r hrefw
        cases hfn :
            (c.getD bound GATE_DEFAULT).fn with
        | xorLike bias =>
            obtain ⟨ax, ay, u, hu⟩ :=
              wire_form
                (c.getD bound GATE_DEFAULT).lhs
                href.1
            obtain ⟨bx, byc, v, hv⟩ :=
              wire_form
                (c.getD bound GATE_DEFAULT).rhs
                href.2
            refine
              ⟨xor ax bx, xor ay byc,
                (fun z =>
                  xor (xor (u z) (v z))
                    bias), ?_⟩
            intro x y z
            rw [R1Star.computedWire_gate,
                gateValue_eval
                  c hwf (V.embed x y z)
                  hboundC,
                hfn, hu, hv]
            exact
              pairLin_xor_eval
                bias ax ay bx byc
                (u z) (v z) x y
        | andLike a b cc =>
            have hnotI :
                ¬ SynDepends c i
                    (.gate bound) :=
              not_synDepends_of_private_xor_before
                c hwf Pi hp hboundP hfn
            have hnotJ :
                ¬ SynDepends c j
                    (.gate bound) :=
              not_synDepends_of_private_xor_before
                c hwf Pj hp hboundP hfn
            refine
              ⟨false, false,
                (fun z =>
                  gateValue c
                    (V.embed false false z)
                    bound), ?_⟩
            intro x y z
            have hagreeI :
                ∀ k, k ≠ i →
                  V.embed x y z k =
                    V.embed false y z k := by
              intro k hki
              by_cases hkj : k = j
              · subst k
                rw [V.at_j, V.at_j]
              · exact
                  V.off_pair
                    x y false y z
                    k hki hkj
            have hxyI :=
              gateValue_eq_of_not_synDepends
                c hwf hboundC hnotI
                (V.embed x y z)
                (V.embed false y z)
                hagreeI
            have hagreeJ :
                ∀ k, k ≠ j →
                  V.embed false y z k =
                    V.embed false false z k := by
              intro k hkj
              by_cases hki : k = i
              · subst k
                rw [V.at_i, V.at_i]
              · exact
                  V.off_pair
                    false y false false z
                    k hki hkj
            have hyJ :=
              gateValue_eq_of_not_synDepends
                c hwf hboundC hnotJ
                (V.embed false y z)
                (V.embed false false z)
                hagreeJ
            rw [R1Star.computedWire_gate]
            simpa [pairLin] using
              hxyI.trans hyJ

theorem pairAffine_good_branch
    (c : Circuit) (hwf : WF c)
    {i j p : Nat}
    {Z : Type} {kind : Z → SliceKind}
    (V : PairView c i j kind)
    (Pi : PrivateXorInto c i p)
    (Pj : PrivateXorInto c j p)
    (hp : p < c.length)
    (bias : Bool)
    (hfn :
      (c.getD p GATE_DEFAULT).fn =
        GateFn.xorLike bias) :
    PairAffineWire c V (.gate p) := by
  have href0 :=
    WFFrom_getD 0 c
      (by simpa [WF] using hwf)
      p hp
  have href :
      wireRefOk p
          (c.getD p GATE_DEFAULT).lhs ∧
        wireRefOk p
          (c.getD p GATE_DEFAULT).rhs := by
    simpa [Nat.zero_add] using href0
  have wire_form :
      ∀ w : Wire,
        wireRefOk p w →
        PairAffineWire c V w := by
    intro w hrefw
    cases w with
    | inp k =>
        exact pairAffine_input c V
    | const b =>
        exact pairAffine_const c V b
    | gate q =>
        exact
          pairAffine_gate_before_private_pair
            c hwf V Pi Pj hp
            p (Nat.le_refl _)
            q hrefw
  obtain ⟨ax, ay, u, hu⟩ :=
    wire_form
      (c.getD p GATE_DEFAULT).lhs
      href.1
  obtain ⟨bx, byc, v, hv⟩ :=
    wire_form
      (c.getD p GATE_DEFAULT).rhs
      href.2
  refine
    ⟨xor ax bx, xor ay byc,
      (fun z =>
        xor (xor (u z) (v z))
          bias), ?_⟩
  intro x y z
  rw [R1Star.computedWire_gate,
      gateValue_eval
        c hwf (V.embed x y z) hp,
      hfn, hu, hv]
  exact
    pairLin_xor_eval
      bias ax ay bx byc
      (u z) (v z) x y

theorem pairAffineWire_gate_dxy_false
    (c : Circuit)
    {i j p : Nat}
    {Z : Type} {kind : Z → SliceKind}
    (V : PairView c i j kind)
    (hform :
      PairAffineWire c V (.gate p)) :
    ∀ z : Z,
      dxy
        (fun x y z =>
          gateValue c (V.embed x y z) p)
        z = false := by
  rcases hform with
    ⟨ax, ay, off, hform⟩
  intro z
  have hm :
      ∀ x y,
        gateValue c (V.embed x y z) p =
          pairLin ax ay (off z) x y := by
    intro x y
    have h := hform x y z
    simpa only [R1Star.computedWire_gate] using h
  simp only [dxy, dx, hm, pairLin]
  bool_ring

theorem two_private_good_same_branch_impossible
    (c : Circuit) (hwf : WF c)
    {i j p : Nat}
    {Z : Type} {kind : Z → SliceKind}
    (V : PairView c i j kind)
    (Pi : PrivateXorInto c i p)
    (Pj : PrivateXorInto c j p)
    (hp : p < c.length)
    (bias : Bool)
    (hfn :
      (c.getD p GATE_DEFAULT).fn =
        GateFn.xorLike bias)
    {zL : Z}
    (hL : kind zL = .left) :
    False := by
  let m : Bool → Bool → Z → Bool :=
    fun x y z =>
      gateValue c (V.embed x y z) p
  have hdom :
      ∀ x y x' y' z,
        m x y z = m x' y' z →
        target kind x y z =
          target kind x' y' z := by
    simpa [m] using
      private_pair_dominator
        c hwf V Pi Pj hp
  let H : Bool → Z → Bool :=
    factorPost kind m
  have hfactor :
      ∀ x y z,
        target kind x y z =
          H (m x y z) z := by
    intro x y z
    exact factorPost_correct
      kind m hdom x y z
  have hpres :=
    dominator_preserves_dxy
      kind m H hfactor
  have hform :=
    pairAffine_good_branch
      c hwf V Pi Pj hp bias hfn
  have hmFalse :
      dxy m zL = false := by
    simpa [m] using
      pairAffineWire_gate_dxy_false
        c V hform zL
  have ht :
      dxy (target kind) zL = true :=
    dxy_left kind hL
  have hpEq := hpres zL
  rw [hmFalse, ht] at hpEq
  contradiction

theorem good_branch_positions_distinct
    (r : Nat) (hr : r < 3)
    (c : Circuit)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          MOD 3 r 4 x)
    (hwf : WF c)
    {i j p q : Nat}
    (hi : i < 4)
    (hj : j < 4)
    (hij : i ≠ j)
    (Gi :
      ∃ bi : Bool,
        ∃ _Pi : PrivateXorInto c i p,
          p < c.length ∧
          (c.getD p GATE_DEFAULT).fn =
            GateFn.xorLike bi ∧
          2 ≤ gateOutDeg c p)
    (Gj :
      ∃ bj : Bool,
        ∃ _Pj : PrivateXorInto c j q,
          q < c.length ∧
          (c.getD q GATE_DEFAULT).fn =
            GateFn.xorLike bj ∧
          2 ≤ gateOutDeg c q) :
    p ≠ q := by
  intro hpq
  subst q
  rcases Gi with
    ⟨bi, Pi, hp, hfni, hdegi⟩
  rcases Gj with
    ⟨bj, Pj, _hpj, hfnj, hdegj⟩
  let D :=
    MOD3PairViewData.of_computes
      r hr c hcomp hi hj hij
  exact
    two_private_good_same_branch_impossible
      c hwf D.view
      Pi Pj hp bi hfni
      D.left

end L4R1GoodCollision
