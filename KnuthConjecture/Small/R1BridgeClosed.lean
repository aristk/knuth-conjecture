import KnuthConjecture.Small.R1Star

set_option autoImplicit false
namespace R1Star
namespace PrivateXorPath

end PrivateXorPath
end R1Star
namespace CircuitTwoBadBridge
open R1Star

theorem list_getD_append_left_of_lt
    {α : Type} (xs ys : List α) (i : Nat) (d : α)
    (h : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  induction xs generalizing i with
  | nil =>
      simp at h
  | cons a xs ih =>
      cases i with
      | zero =>
          rfl
      | succ i =>
          apply ih
          exact Nat.lt_of_succ_lt_succ h

theorem getWire_append_of_refOk
    (x : Nat → Bool) (prior tail : List Bool)
    (w : Wire) (h : wireRefOk prior.length w) :
    getWire x (prior ++ tail) w = getWire x prior w := by
  cases w with
  | inp i =>
      rfl
  | const b =>
      rfl
  | gate j =>
      exact list_getD_append_left_of_lt prior tail j false h

theorem runCircuitAux_length
    (x : Nat → Bool) (prior : List Bool) (c : Circuit) :
    (runCircuitAux x prior c).length = c.length := by
  induction c generalizing prior with
  | nil =>
      rfl
  | cons gd rest ih =>
      simp [runCircuitAux, ih]

theorem WFFrom_getD
    (off : Nat) (c : Circuit) (hwf : WFFrom off c)
    (k : Nat) (hk : k < c.length) :
    wireRefOk (off + k) (c.getD k GATE_DEFAULT).lhs ∧
    wireRefOk (off + k) (c.getD k GATE_DEFAULT).rhs := by
  induction c generalizing off k with
  | nil =>
      simp at hk
  | cons gd rest ih =>
      rcases hwf with ⟨hl, hr, hrest⟩
      cases k with
      | zero =>
          simpa using And.intro hl hr
      | succ k =>
          have hk' : k < rest.length := by
            exact Nat.lt_of_succ_lt_succ hk
          have hrest' := ih (off + 1) hrest k hk'
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrest'

theorem runCircuitAux_getD
    (x : Nat → Bool) (prior : List Bool)
    (c : Circuit) (hwf : WFFrom prior.length c)
    {p : Nat} (hp : p < c.length) :
    (runCircuitAux x prior c).getD p false =
      let gd := c.getD p GATE_DEFAULT
      evalGate gd.fn
        (getWire x (prior ++ runCircuitAux x prior c) gd.lhs)
        (getWire x (prior ++ runCircuitAux x prior c) gd.rhs) := by
  induction c generalizing prior p with
  | nil =>
      simp at hp
  | cons gd rest ih =>
      rcases hwf with ⟨hl, hr, hrest⟩
      let v :=
        evalGate gd.fn
          (getWire x prior gd.lhs)
          (getWire x prior gd.rhs)
      cases p with
      | zero =>
          change
            v =
              evalGate gd.fn
                (getWire x
                  (prior ++
                    (v :: runCircuitAux x (prior ++ [v]) rest))
                  gd.lhs)
                (getWire x
                  (prior ++
                    (v :: runCircuitAux x (prior ++ [v]) rest))
                  gd.rhs)
          rw [getWire_append_of_refOk
                x prior
                (v :: runCircuitAux x (prior ++ [v]) rest)
                gd.lhs hl]
          rw [getWire_append_of_refOk
                x prior
                (v :: runCircuitAux x (prior ++ [v]) rest)
                gd.rhs hr]
      | succ p =>
          have hp' : p < rest.length := by
            exact Nat.lt_of_succ_lt_succ hp
          have hrest' :
              WFFrom (prior ++ [v]).length rest := by
            simpa [v] using hrest
          have hih :=
            ih (prior ++ [v]) hrest' hp'
          simpa [runCircuitAux, v, List.append_assoc] using hih

theorem gateValue_eval
    (c : Circuit) (hwf : WF c)
    (x : Nat → Bool) {p : Nat} (hp : p < c.length) :
    gateValue c x p =
      evalGate
        (c.getD p GATE_DEFAULT).fn
        (computedWire c x (c.getD p GATE_DEFAULT).lhs)
        (computedWire c x (c.getD p GATE_DEFAULT).rhs) := by
  have h :=
    runCircuitAux_getD x [] c
      (by simpa [WF] using hwf) hp
  simpa [gateValue, computedWire] using h

theorem computedWire_gate
    (c : Circuit) (x : Nat → Bool) (p : Nat) :
    computedWire c x (.gate p) = gateValue c x p := by
  symm
  exact gateValue_eq_getWire c x p

theorem list_getLastD_eq_getD_last
    {α : Type} (xs : List α) (d : α)
    (hpos : 0 < xs.length) :
    xs.getLastD d = xs.getD (xs.length - 1) d := by
  induction xs with
  | nil =>
      simp at hpos
  | cons a tail ih =>
      cases tail with
      | nil =>
          rfl
      | cons b rest =>
          have ht : 0 < (b :: rest).length := by
            simp
          simpa using ih ht

theorem circuitOutput_eq_gateValue_last
    (c : Circuit) (x : Nat → Bool)
    (hpos : 0 < c.length) :
    circuitOutput c x = gateValue c x (c.length - 1) := by
  have hlen :
      (runCircuitAux x [] c).length = c.length :=
    runCircuitAux_length x [] c
  have hrpos : 0 < (runCircuitAux x [] c).length := by
    simpa [hlen] using hpos
  unfold circuitOutput gateValue
  calc
    (runCircuitAux x [] c).getLastD false =
        (runCircuitAux x [] c).getD
          ((runCircuitAux x [] c).length - 1) false :=
      list_getLastD_eq_getD_last
        (runCircuitAux x [] c) false hrpos
    _ =
        (runCircuitAux x [] c).getD (c.length - 1) false := by
      rw [hlen]

def gateReads (c : Circuit) (q : Nat) (w : Wire) : Prop :=
  (c.getD q GATE_DEFAULT).lhs = w ∨
  (c.getD q GATE_DEFAULT).rhs = w

theorem lt_of_gateReads_gate
    (c : Circuit) (hwf : WF c)
    {q r : Nat} (hq : q < c.length)
    (hread : gateReads c q (.gate r)) :
    r < q := by
  have href0 :=
    WFFrom_getD 0 c (by simpa [WF] using hwf) q hq
  have href :
      wireRefOk q (c.getD q GATE_DEFAULT).lhs ∧
      wireRefOk q (c.getD q GATE_DEFAULT).rhs := by
    simpa [Nat.zero_add] using href0
  rcases hread with hl | hr
  · have h := href.1
    rw [hl] at h
    simpa [wireRefOk] using h
  · have h := href.2
    rw [hr] at h
    simpa [wireRefOk] using h

theorem gateValue_ne_implies_synDepends
    (c : Circuit) (hwf : WF c) (i : Nat) :
    ∀ bound : Nat,
      bound ≤ c.length →
      ∀ p : Nat, p < bound →
      ∀ x y : Nat → Bool,
        (∀ k, k ≠ i → x k = y k) →
        gateValue c x p ≠ gateValue c y p →
        SynDepends c i (.gate p) := by
  intro bound
  induction bound with
  | zero =>
      intro hbound p hp
      simp at hp
  | succ bound ih =>
      intro hbound p hp x y hagree hne
      by_cases hpb : p < bound
      · exact
          ih
            (Nat.le_trans (Nat.le_succ bound) hbound)
            p hpb x y hagree hne
      · have hp_le : p ≤ bound := Nat.le_of_lt_succ hp
        have hb_le : bound ≤ p := Nat.le_of_not_gt hpb
        have hpeq : p = bound := Nat.le_antisymm hp_le hb_le
        subst p
        have hq : bound < c.length :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self bound) hbound
        have href0 :=
          WFFrom_getD 0 c
            (by simpa [WF] using hwf)
            bound hq
        have href :
            wireRefOk bound (c.getD bound GATE_DEFAULT).lhs ∧
            wireRefOk bound (c.getD bound GATE_DEFAULT).rhs := by
          simpa [Nat.zero_add] using href0
        have hevalx :=
          gateValue_eval c hwf x hq
        have hevaly :=
          gateValue_eval c hwf y hq
        let gd := c.getD bound GATE_DEFAULT
        have hopen :
            computedWire c x gd.lhs ≠ computedWire c y gd.lhs ∨
            computedWire c x gd.rhs ≠ computedWire c y gd.rhs := by
          apply Classical.byContradiction
          intro hnot
          have hl :
              computedWire c x gd.lhs =
                computedWire c y gd.lhs :=
            Classical.byContradiction (fun h => hnot (Or.inl h))
          have hr :
              computedWire c x gd.rhs =
                computedWire c y gd.rhs :=
            Classical.byContradiction (fun h => hnot (Or.inr h))
          apply hne
          rw [hevalx, hevaly, hl, hr]
        have operand_dep :
            ∀ w : Wire,
              wireRefOk bound w →
              computedWire c x w ≠ computedWire c y w →
              SynDepends c i w := by
          intro w hrefw hdiff
          cases w with
          | inp k =>
              by_cases hki : k = i
              · subst k
                exact SynDepends.inp
              · exact False.elim (hdiff (hagree k hki))
          | const b =>
              exact False.elim (hdiff rfl)
          | gate r =>
              have hrb : r < bound := hrefw
              have hrc : r < c.length :=
                Nat.lt_trans hrb hq
              have hgv :
                  gateValue c x r ≠ gateValue c y r := by
                simpa [computedWire_gate] using hdiff
              exact
                ih
                  (Nat.le_trans (Nat.le_succ bound) hbound)
                  r hrb x y hagree hgv
        rcases hopen with hl | hr
        · apply SynDepends.gate_l bound
          exact operand_dep gd.lhs href.1 hl
        · apply SynDepends.gate_r bound
          exact operand_dep gd.rhs href.2 hr

theorem gateValue_eq_of_not_synDepends
    (c : Circuit) (hwf : WF c)
    {i p : Nat} (hp : p < c.length)
    (hnot : ¬ SynDepends c i (.gate p))
    (x y : Nat → Bool)
    (hagree : ∀ k, k ≠ i → x k = y k) :
    gateValue c x p = gateValue c y p := by
  apply Classical.byContradiction
  intro hne
  exact hnot
    (gateValue_ne_implies_synDepends c hwf i
      c.length (Nat.le_refl _)
      p hp x y hagree hne)

namespace PrivateXorPath

inductive HasGate
    {c : Circuit} {i : Nat} :
    {w : Wire} → PrivateXorPath c i w → Nat → Prop
  | gate_l_here
      (p : Nat) (b : Bool)
      (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.xorLike b)
      (hprivate : gateOutDeg c p = 1)
      (P : PrivateXorPath c i (c.getD p GATE_DEFAULT).lhs) :
      HasGate (.gate_l p b hfn hprivate P) p
  | gate_l_tail
      (p : Nat) (b : Bool)
      (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.xorLike b)
      (hprivate : gateOutDeg c p = 1)
      (P : PrivateXorPath c i (c.getD p GATE_DEFAULT).lhs)
      {q : Nat}
      (hq : HasGate P q) :
      HasGate (.gate_l p b hfn hprivate P) q
  | gate_r_here
      (p : Nat) (b : Bool)
      (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.xorLike b)
      (hprivate : gateOutDeg c p = 1)
      (P : PrivateXorPath c i (c.getD p GATE_DEFAULT).rhs) :
      HasGate (.gate_r p b hfn hprivate P) p
  | gate_r_tail
      (p : Nat) (b : Bool)
      (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.xorLike b)
      (hprivate : gateOutDeg c p = 1)
      (P : PrivateXorPath c i (c.getD p GATE_DEFAULT).rhs)
      {q : Nat}
      (hq : HasGate P q) :
      HasGate (.gate_r p b hfn hprivate P) q

theorem synDepends
    {c : Circuit} {i : Nat} {w : Wire}
    (P : PrivateXorPath c i w) :
    SynDepends c i w := by
  induction P with
  | input =>
      exact SynDepends.inp
  | gate_l p b hfn hprivate P ih =>
      exact SynDepends.gate_l p ih
  | gate_r p b hfn hprivate P ih =>
      exact SynDepends.gate_r p ih

theorem hasGate_lt_boundary
    (c : Circuit) (hwf : WF c)
    {i : Nat} {w : Wire}
    {P : PrivateXorPath c i w}
    {boundary q : Nat}
    (hboundary : boundary < c.length)
    (hread : gateReads c boundary w)
    (hq : HasGate P q) :
    q < boundary := by
  induction hq generalizing boundary with
  | gate_l_here p b hfn hprivate P =>
      exact lt_of_gateReads_gate c hwf hboundary hread
  | gate_l_tail p b hfn hprivate P hq ih =>
      rename_i q
      have hpbound : p < boundary :=
        lt_of_gateReads_gate c hwf hboundary hread
      have hpC : p < c.length :=
        Nat.lt_trans hpbound hboundary
      have htail : q < p :=
        ih hpC (Or.inl rfl)
      exact Nat.lt_trans htail hpbound
  | gate_r_here p b hfn hprivate P =>
      exact lt_of_gateReads_gate c hwf hboundary hread
  | gate_r_tail p b hfn hprivate P hq ih =>
      rename_i q
      have hpbound : p < boundary :=
        lt_of_gateReads_gate c hwf hboundary hread
      have hpC : p < c.length :=
        Nat.lt_trans hpbound hboundary
      have htail : q < p :=
        ih hpC (Or.inr rfl)
      exact Nat.lt_trans htail hpbound

theorem input_reader_closed
    (c : Circuit) (hwf : WF c)
    {i : Nat} {w : Wire}
    (P : PrivateXorPath c i w)
    {boundary q : Nat}
    (hboundary : boundary < c.length)
    (hread : gateReads c boundary w)
    (hinputDeg : inpOutDeg c i = 1)
    (hq : q < c.length)
    (hqread : gateReads c q (.inp i)) :
    q = boundary ∨ HasGate P q := by
  induction P generalizing boundary with
  | input =>
      exact Or.inl
        (inp_reader_unique_of_outDeg_one
          c i q boundary hinputDeg
          hq hboundary hqread hread)
  | gate_l p b hfn hprivate P ih =>
      have hpbound : p < boundary :=
        lt_of_gateReads_gate c hwf hboundary hread
      have hpC : p < c.length :=
        Nat.lt_trans hpbound hboundary
      have h := ih hpC (Or.inl rfl)
      rcases h with hqp | htail
      · subst q
        exact Or.inr (.gate_l_here p b hfn hprivate P)
      · exact Or.inr (.gate_l_tail p b hfn hprivate P htail)
  | gate_r p b hfn hprivate P ih =>
      have hpbound : p < boundary :=
        lt_of_gateReads_gate c hwf hboundary hread
      have hpC : p < c.length :=
        Nat.lt_trans hpbound hboundary
      have h := ih hpC (Or.inr rfl)
      rcases h with hqp | htail
      · subst q
        exact Or.inr (.gate_r_here p b hfn hprivate P)
      · exact Or.inr (.gate_r_tail p b hfn hprivate P htail)

theorem gate_reader_closed
    (c : Circuit) (hwf : WF c)
    {i : Nat} {w : Wire}
    {P : PrivateXorPath c i w}
    {boundary r q : Nat}
    (hboundary : boundary < c.length)
    (hread : gateReads c boundary w)
    (hrpath : HasGate P r)
    (hq : q < c.length)
    (hqread : gateReads c q (.gate r)) :
    q = boundary ∨ HasGate P q := by
  induction hrpath generalizing boundary q with
  | gate_l_here p b hfn hprivate P =>
      exact Or.inl
        (gate_reader_unique_of_outDeg_one
          c p q boundary hprivate
          hq hboundary hqread hread)
  | gate_l_tail p b hfn hprivate P hrpath ih =>
      rename_i r
      have hpbound : p < boundary :=
        lt_of_gateReads_gate c hwf hboundary hread
      have hpC : p < c.length :=
        Nat.lt_trans hpbound hboundary
      have h := ih hpC (Or.inl rfl) hq hqread
      rcases h with hqp | htail
      · subst q
        exact Or.inr (.gate_l_here p b hfn hprivate P)
      · exact Or.inr (.gate_l_tail p b hfn hprivate P htail)
  | gate_r_here p b hfn hprivate P =>
      exact Or.inl
        (gate_reader_unique_of_outDeg_one
          c p q boundary hprivate
          hq hboundary hqread hread)
  | gate_r_tail p b hfn hprivate P hrpath ih =>
      rename_i r
      have hpbound : p < boundary :=
        lt_of_gateReads_gate c hwf hboundary hread
      have hpC : p < c.length :=
        Nat.lt_trans hpbound hboundary
      have h := ih hpC (Or.inr rfl) hq hqread
      rcases h with hqp | htail
      · subst q
        exact Or.inr (.gate_r_here p b hfn hprivate P)
      · exact Or.inr (.gate_r_tail p b hfn hprivate P htail)

end PrivateXorPath

theorem private_prefix_gate_eq
    (c : Circuit) (hwf : WF c) {i : Nat}
    (B : BadWitness c i)
    (x y : Nat → Bool)
    (hagree : ∀ k, k ≠ i → x k = y k)
    (hfirst :
      gateValue c x B.first = gateValue c y B.first) :
    ∀ bound : Nat,
      bound ≤ c.length →
      ∀ q : Nat, q < bound →
      ¬ PrivateXorPath.HasGate B.prefixPath.carrier_path q →
      q ≠ B.first →
      gateValue c x q = gateValue c y q := by
  intro bound
  induction bound with
  | zero =>
      intro hbound q hq
      simp at hq
  | succ bound ih =>
      intro hbound q hq hnotPath hnotFirst
      by_cases hqb : q < bound
      · exact
          ih
            (Nat.le_trans (Nat.le_succ bound) hbound)
            q hqb hnotPath hnotFirst
      · have hqle : q ≤ bound := Nat.le_of_lt_succ hq
        have hble : bound ≤ q := Nat.le_of_not_gt hqb
        have hqe : q = bound := Nat.le_antisymm hqle hble
        subst q
        have hqC : bound < c.length :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self bound) hbound
        have href0 :=
          WFFrom_getD 0 c
            (by simpa [WF] using hwf)
            bound hqC
        have href :
            wireRefOk bound (c.getD bound GATE_DEFAULT).lhs ∧
            wireRefOk bound (c.getD bound GATE_DEFAULT).rhs := by
          simpa [Nat.zero_add] using href0
        have hcarrierRead :
            gateReads c B.first B.prefixPath.carrier :=
          B.prefixPath.carrier_operand
        have operand_eq :
            ∀ w : Wire,
              wireRefOk bound w →
              gateReads c bound w →
              computedWire c x w = computedWire c y w := by
          intro w hrefw hreadw
          cases w with
          | inp k =>
              by_cases hki : k = i
              · subst k
                have hclosed :=
                  PrivateXorPath.input_reader_closed
                    c hwf B.prefixPath.carrier_path
                    (boundary := B.first) (q := bound)
                    B.first_lt hcarrierRead
                    B.prefixPath.input_deg1
                    hqC hreadw
                rcases hclosed with heq | hpath
                · exact False.elim (hnotFirst heq)
                · exact False.elim (hnotPath hpath)
              · exact hagree k hki
          | const b =>
              rfl
          | gate r =>
              have hrq : r < bound := hrefw
              have hrC : r < c.length :=
                Nat.lt_trans hrq hqC
              by_cases hrPath :
                  PrivateXorPath.HasGate
                    B.prefixPath.carrier_path r
              · have hclosed :=
                  PrivateXorPath.gate_reader_closed
                    c hwf (P := B.prefixPath.carrier_path)
                    (boundary := B.first) (r := r) (q := bound)
                    B.first_lt hcarrierRead
                    hrPath hqC hreadw
                rcases hclosed with heq | hpath
                · exact False.elim (hnotFirst heq)
                · exact False.elim (hnotPath hpath)
              · by_cases hrFirst : r = B.first
                · subst r
                  simpa [computedWire_gate] using hfirst
                · have hgv :=
                    ih
                      (Nat.le_trans
                        (Nat.le_succ bound) hbound)
                      r hrq hrPath hrFirst
                  simpa [computedWire_gate] using hgv
        have hl :=
          operand_eq
            (c.getD bound GATE_DEFAULT).lhs
            href.1 (Or.inl rfl)
        have hr :=
          operand_eq
            (c.getD bound GATE_DEFAULT).rhs
            href.2 (Or.inr rfl)
        rw [gateValue_eval c hwf x hqC,
            gateValue_eval c hwf y hqC,
            hl, hr]

theorem output_eq_of_private_prefix_gate_eq
    (c : Circuit) (hwf : WF c) {i : Nat}
    (B : BadWitness c i)
    (x y : Nat → Bool)
    (hagree : ∀ k, k ≠ i → x k = y k)
    (hgate :
      gateValue c x B.first =
      gateValue c y B.first) :
    circuitOutput c x = circuitOutput c y := by
  have hpos : 0 < c.length :=
    Nat.zero_lt_of_lt B.first_lt
  let last := c.length - 1
  have hlast : last < c.length := by
    dsimp [last]
    exact Nat.sub_lt hpos (Nat.zero_lt_succ 0)
  by_cases hlastFirst : last = B.first
  · rw [circuitOutput_eq_gateValue_last c x hpos,
        circuitOutput_eq_gateValue_last c y hpos]
    change gateValue c x last = gateValue c y last
    simpa [hlastFirst] using hgate
  · have hcarrierRead :
        gateReads c B.first B.prefixPath.carrier :=
      B.prefixPath.carrier_operand
    have hnotPath :
        ¬ PrivateXorPath.HasGate
          B.prefixPath.carrier_path last := by
      intro hp
      have hlt :=
        PrivateXorPath.hasGate_lt_boundary
          c hwf (P := B.prefixPath.carrier_path)
          B.first_lt hcarrierRead hp
      have hfirstLast : B.first ≤ last := by
        exact Nat.le_pred_of_lt B.first_lt
      exact (Nat.not_lt_of_ge hfirstLast) hlt
    have hlastEq :=
      private_prefix_gate_eq
        c hwf B x y hagree hgate
        c.length (Nat.le_refl _)
        last hlast hnotPath hlastFirst
    rw [circuitOutput_eq_gateValue_last c x hpos,
        circuitOutput_eq_gateValue_last c y hpos]
    change gateValue c x last = gateValue c y last
    exact hlastEq

theorem blocker_refOk
    (c : Circuit) (hwf : WF c)
    {i : Nat} (B : BadWitness c i) :
    wireRefOk B.first B.blocker := by
  have href0 :=
    WFFrom_getD 0 c
      (by simpa [WF] using hwf)
      B.first B.first_lt
  have href :
      wireRefOk B.first (c.getD B.first GATE_DEFAULT).lhs ∧
      wireRefOk B.first (c.getD B.first GATE_DEFAULT).rhs := by
    simpa [Nat.zero_add] using href0
  rcases B.blocker_operand with h | h
  · rw [h.2] at href
    exact href.2
  · rw [h.2] at href
    exact href.1

theorem computedWire_ne_implies_synDepends
    (c : Circuit) (hwf : WF c)
    {i bound : Nat} {w : Wire}
    (href : wireRefOk bound w)
    (hbound : bound ≤ c.length)
    (x y : Nat → Bool)
    (hagree : ∀ k, k ≠ i → x k = y k)
    (hne : computedWire c x w ≠ computedWire c y w) :
    SynDepends c i w := by
  cases w with
  | inp k =>
      by_cases hki : k = i
      · subst k
        exact SynDepends.inp
      · exact False.elim (hne (hagree k hki))
  | const b =>
      exact False.elim (hne rfl)
  | gate p =>
      have hpBound : p < bound := href
      have hpC : p < c.length :=
        Nat.lt_of_lt_of_le hpBound hbound
      have hgate :
          gateValue c x p ≠ gateValue c y p := by
        simpa [computedWire_gate] using hne
      exact
        gateValue_ne_implies_synDepends
          c hwf i c.length (Nat.le_refl _)
          p hpC x y hagree hgate

theorem computedWire_blocker_independent
    (c : Circuit) (hwf : WF c)
    {i : Nat} (B : BadWitness c i)
    (x y : Nat → Bool)
    (hagree : ∀ k, k ≠ i → x k = y k) :
    computedWire c x B.blocker =
      computedWire c y B.blocker := by
  apply Classical.byContradiction
  intro hne
  exact B.blocker_no_self
    (computedWire_ne_implies_synDepends
      c hwf (blocker_refOk c hwf B)
      (Nat.le_of_lt B.first_lt) x y hagree hne)

theorem blocker_guards_output
    (c : Circuit) (hwf : WF c) {i : Nat}
    (B : BadWitness c i)
    (x y : Nat → Bool)
    (hagree : ∀ k, k ≠ i → x k = y k)
    (hbx : computedWire c x B.blocker = B.blockValue)
    (hby : computedWire c y B.blocker = B.blockValue) :
    circuitOutput c x = circuitOutput c y := by
  have hevalx :=
    gateValue_eval c hwf x B.first_lt
  have hevaly :=
    gateValue_eval c hwf y B.first_lt
  have hkill :=
    B.block_kills false B.blockValue rfl
  have hfirst :
      gateValue c x B.first =
        gateValue c y B.first := by
    rcases B.blocker_operand with h | h
    · have hL : (c.getD B.first GATE_DEFAULT).lhs =
          B.prefixPath.carrier := h.1
      have hR : (c.getD B.first GATE_DEFAULT).rhs =
          B.blocker := h.2
      have hk :
          evalGate
              (c.getD B.first GATE_DEFAULT).fn
              false B.blockValue =
            evalGate
              (c.getD B.first GATE_DEFAULT).fn
              true B.blockValue := by
        have hkill' := hkill
        simp only [List.getD] at hkill' hL
        simpa [hL] using hkill'
      rw [hevalx, hevaly, hL, hR, hbx, hby]
      cases hx :
          computedWire c x B.prefixPath.carrier <;>
        cases hy :
          computedWire c y B.prefixPath.carrier <;>
        simp only [List.getD] at hk ⊢ <;>
        simp [hk]
    · have hR : (c.getD B.first GATE_DEFAULT).rhs =
          B.prefixPath.carrier := h.1
      have hL : (c.getD B.first GATE_DEFAULT).lhs =
          B.blocker := h.2
      have hnotLeft :
          (c.getD B.first GATE_DEFAULT).lhs ≠
            B.prefixPath.carrier := by
        intro heq
        apply B.blocker_no_self
        have hbc :
            B.blocker = B.prefixPath.carrier := by
          calc
            B.blocker =
                (c.getD B.first GATE_DEFAULT).lhs := hL.symm
            _ = B.prefixPath.carrier := heq
        rw [hbc]
        exact PrivateXorPath.synDepends
          B.prefixPath.carrier_path
      have hk :
          evalGate
              (c.getD B.first GATE_DEFAULT).fn
              B.blockValue false =
            evalGate
              (c.getD B.first GATE_DEFAULT).fn
              B.blockValue true := by
        have hkill' := hkill
        simp only [List.getD] at hkill' hnotLeft
        simpa [hnotLeft] using hkill'
      rw [hevalx, hevaly, hL, hR, hbx, hby]
      cases hx :
          computedWire c x B.prefixPath.carrier <;>
        cases hy :
          computedWire c y B.prefixPath.carrier <;>
        simp only [List.getD] at hk ⊢ <;>
        simp [hk]
  exact
    output_eq_of_private_prefix_gate_eq
      c hwf B x y hagree hfirst

theorem two_private_prefix_gate_eq
    (c : Circuit) (hwf : WF c)
    {i j p : Nat}
    (Pi : PrivateXorInto c i p)
    (Pj : PrivateXorInto c j p)
    (hp : p < c.length)
    (x y : Nat → Bool)
    (hagree :
      ∀ k, k ≠ i → k ≠ j → x k = y k)
    (hgate : gateValue c x p = gateValue c y p) :
    ∀ bound : Nat,
      bound ≤ c.length →
      ∀ q : Nat, q < bound →
      ¬ PrivateXorPath.HasGate Pi.carrier_path q →
      ¬ PrivateXorPath.HasGate Pj.carrier_path q →
      q ≠ p →
      gateValue c x q = gateValue c y q := by
  intro bound
  induction bound with
  | zero =>
      intro hbound q hq
      simp at hq
  | succ bound ih =>
      intro hbound q hq hnotI hnotJ hnotP
      by_cases hqb : q < bound
      · exact
          ih
            (Nat.le_trans (Nat.le_succ bound) hbound)
            q hqb hnotI hnotJ hnotP
      · have hqle : q ≤ bound := Nat.le_of_lt_succ hq
        have hble : bound ≤ q := Nat.le_of_not_gt hqb
        have hqe : q = bound := Nat.le_antisymm hqle hble
        subst q
        have hqC : bound < c.length :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self bound) hbound
        have href0 :=
          WFFrom_getD 0 c
            (by simpa [WF] using hwf)
            bound hqC
        have href :
            wireRefOk bound (c.getD bound GATE_DEFAULT).lhs ∧
            wireRefOk bound (c.getD bound GATE_DEFAULT).rhs := by
          simpa [Nat.zero_add] using href0
        have hiRead : gateReads c p Pi.carrier :=
          Pi.carrier_operand
        have hjRead : gateReads c p Pj.carrier :=
          Pj.carrier_operand
        have operand_eq :
            ∀ w : Wire,
              wireRefOk bound w →
              gateReads c bound w →
              computedWire c x w = computedWire c y w := by
          intro w hrefw hreadw
          cases w with
          | inp k =>
              by_cases hki : k = i
              · subst k
                have hclosed :=
                  PrivateXorPath.input_reader_closed
                    c hwf Pi.carrier_path
                    (boundary := p) (q := bound) hp hiRead
                    Pi.input_deg1 hqC hreadw
                rcases hclosed with heq | hpath
                · exact False.elim (hnotP heq)
                · exact False.elim (hnotI hpath)
              · by_cases hkj : k = j
                · subst k
                  have hclosed :=
                    PrivateXorPath.input_reader_closed
                      c hwf Pj.carrier_path
                      (boundary := p) (q := bound) hp hjRead
                      Pj.input_deg1 hqC hreadw
                  rcases hclosed with heq | hpath
                  · exact False.elim (hnotP heq)
                  · exact False.elim (hnotJ hpath)
                · exact hagree k hki hkj
          | const b =>
              rfl
          | gate r =>
              have hrq : r < bound := hrefw
              have hrC : r < c.length :=
                Nat.lt_trans hrq hqC
              by_cases hrI :
                  PrivateXorPath.HasGate Pi.carrier_path r
              · have hclosed :=
                  PrivateXorPath.gate_reader_closed
                    c hwf (P := Pi.carrier_path)
                    (boundary := p) (r := r) (q := bound) hp hiRead
                    hrI hqC hreadw
                rcases hclosed with heq | hpath
                · exact False.elim (hnotP heq)
                · exact False.elim (hnotI hpath)
              · by_cases hrJ :
                    PrivateXorPath.HasGate Pj.carrier_path r
                · have hclosed :=
                    PrivateXorPath.gate_reader_closed
                      c hwf (P := Pj.carrier_path)
                      (boundary := p) (r := r) (q := bound) hp hjRead
                      hrJ hqC hreadw
                  rcases hclosed with heq | hpath
                  · exact False.elim (hnotP heq)
                  · exact False.elim (hnotJ hpath)
                · by_cases hrP : r = p
                  · subst r
                    simpa [computedWire_gate] using hgate
                  · have hgv :=
                      ih
                        (Nat.le_trans
                          (Nat.le_succ bound) hbound)
                        r hrq hrI hrJ hrP
                    simpa [computedWire_gate] using hgv
        have hl :=
          operand_eq
            (c.getD bound GATE_DEFAULT).lhs
            href.1 (Or.inl rfl)
        have hr :=
          operand_eq
            (c.getD bound GATE_DEFAULT).rhs
            href.2 (Or.inr rfl)
        rw [gateValue_eval c hwf x hqC,
            gateValue_eval c hwf y hqC,
            hl, hr]

theorem common_first_pair_dominator
    (c : Circuit) (hwf : WF c)
    {i j : Nat} {Z : Type} {kind : Z → SliceKind}
    (V : PairView c i j kind)
    (Bi : BadWitness c i) (Bj : BadWitness c j)
    (heq : Bi.first = Bj.first) :
    ∀ x y x' y' z,
      gateValue c (V.embed x y z) Bi.first =
      gateValue c (V.embed x' y' z) Bi.first →
      target kind x y z = target kind x' y' z := by
  intro x y x' y' z hfirst
  have hagree :
      ∀ k, k ≠ i → k ≠ j →
        V.embed x y z k = V.embed x' y' z k :=
    V.off_pair x y x' y' z
  have hPj :
      PrivateXorInto c j Bi.first := by
    simpa [heq] using Bj.prefixPath
  have hGateAll :=
    two_private_prefix_gate_eq
      c hwf
      Bi.prefixPath hPj Bi.first_lt
      (V.embed x y z) (V.embed x' y' z)
      hagree hfirst
  have hpos : 0 < c.length :=
    Nat.zero_lt_of_lt Bi.first_lt
  let last := c.length - 1
  have hlast : last < c.length := by
    dsimp [last]
    exact Nat.sub_lt hpos (Nat.zero_lt_succ 0)
  by_cases hlastFirst : last = Bi.first
  · rw [← V.computes x y z,
        ← V.computes x' y' z,
        circuitOutput_eq_gateValue_last c (V.embed x y z) hpos,
        circuitOutput_eq_gateValue_last c (V.embed x' y' z) hpos]
    change gateValue c (V.embed x y z) last =
      gateValue c (V.embed x' y' z) last
    simpa [hlastFirst] using hfirst
  · have hiRead :
        gateReads c Bi.first Bi.prefixPath.carrier :=
      Bi.prefixPath.carrier_operand
    have hjRead :
        gateReads c Bi.first hPj.carrier :=
      hPj.carrier_operand
    have hnotI :
        ¬ PrivateXorPath.HasGate
          Bi.prefixPath.carrier_path last := by
      intro h
      have hlt :=
        PrivateXorPath.hasGate_lt_boundary
          c hwf (P := Bi.prefixPath.carrier_path)
          Bi.first_lt hiRead h
      have hle : Bi.first ≤ last :=
        Nat.le_pred_of_lt Bi.first_lt
      exact (Nat.not_lt_of_ge hle) hlt
    have hnotJ :
        ¬ PrivateXorPath.HasGate
          hPj.carrier_path last := by
      intro h
      have hlt :=
        PrivateXorPath.hasGate_lt_boundary
          c hwf (P := hPj.carrier_path)
          Bi.first_lt hjRead h
      have hle : Bi.first ≤ last :=
        Nat.le_pred_of_lt Bi.first_lt
      exact (Nat.not_lt_of_ge hle) hlt
    have hlastEq :=
      hGateAll
        c.length (Nat.le_refl _)
        last hlast hnotI hnotJ hlastFirst
    rw [← V.computes x y z,
        ← V.computes x' y' z,
        circuitOutput_eq_gateValue_last c (V.embed x y z) hpos,
        circuitOutput_eq_gateValue_last c (V.embed x' y' z) hpos]
    exact hlastEq

def PairAffineWire
    (c : Circuit)
    {i j : Nat} {Z : Type} {kind : Z → SliceKind}
    (V : PairView c i j kind) (w : Wire) : Prop :=
  ∃ ax ay : Bool, ∃ off : Z → Bool,
    ∀ x y z,
      computedWire c (V.embed x y z) w =
        pairLin ax ay (off z) x y

theorem pairLin_xor_eval
    (bias ax ay bx bY u v x y : Bool) :
    evalGate (.xorLike bias)
      (pairLin ax ay u x y)
      (pairLin bx bY v x y) =
    pairLin
      (xor ax bx)
      (xor ay bY)
      (xor (xor u v) bias)
      x y := by
  cases bias <;>
    cases ax <;>
    cases ay <;>
    cases bx <;>
    cases bY <;>
    cases u <;>
    cases v <;>
    cases x <;>
    cases y <;>
    rfl

theorem pairAffine_input
    (c : Circuit)
    {i j k : Nat}
    {Z : Type} {kind : Z → SliceKind}
    (V : PairView c i j kind) :
    PairAffineWire c V (.inp k) := by
  by_cases hki : k = i
  · subst k
    refine ⟨true, false, (fun _ => false), ?_⟩
    intro x y z
    simp [computedWire, getWire, pairLin, V.at_i]
  · by_cases hkj : k = j
    · subst k
      refine ⟨false, true, (fun _ => false), ?_⟩
      intro x y z
      simp [computedWire, getWire, pairLin, V.at_j]
    · refine
        ⟨false, false,
          (fun z => V.embed false false z k), ?_⟩
      intro x y z
      have hoff :=
        V.off_pair x y false false z k hki hkj
      simpa [PairAffineWire, computedWire, getWire, pairLin] using hoff

theorem pairAffine_const
    (c : Circuit)
    {i j : Nat}
    {Z : Type} {kind : Z → SliceKind}
    (V : PairView c i j kind) (b : Bool) :
    PairAffineWire c V (.const b) := by
  refine ⟨false, false, (fun _ => b), ?_⟩
  intro x y z
  simp [computedWire, getWire, pairLin]

theorem common_first_pair_affine_form
    (c : Circuit) (hwf : WF c)
    {i j : Nat}
    {Z : Type} {kind : Z → SliceKind}
    (V : PairView c i j kind)
    (Bi : BadWitness c i) (Bj : BadWitness c j)
    (heq : Bi.first = Bj.first) :
    PairAffineGateForm
      (fun x y z =>
        gateValue c (V.embed x y z) Bi.first) := by
  have gates_before :
      ∀ bound : Nat,
        bound ≤ Bi.first →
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
              (Nat.le_trans (Nat.le_succ bound) hbound)
              q hqb
        · have hqle : q ≤ bound := Nat.le_of_lt_succ hq
          have hble : bound ≤ q := Nat.le_of_not_gt hqb
          have hqe : q = bound := Nat.le_antisymm hqle hble
          subst q
          have hboundFirst : bound < Bi.first :=
            Nat.lt_of_lt_of_le
              (Nat.lt_succ_self bound) hbound
          have hboundC : bound < c.length :=
            Nat.lt_trans hboundFirst Bi.first_lt
          have href0 :=
            WFFrom_getD 0 c
              (by simpa [WF] using hwf)
              bound hboundC
          have href :
              wireRefOk bound (c.getD bound GATE_DEFAULT).lhs ∧
              wireRefOk bound (c.getD bound GATE_DEFAULT).rhs := by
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
              rcases wire_form
                (c.getD bound GATE_DEFAULT).lhs href.1 with
                ⟨ax, ay, u, hu⟩
              rcases wire_form
                (c.getD bound GATE_DEFAULT).rhs href.2 with
                ⟨bx, bY, v, hv⟩
              refine
                ⟨xor ax bx, xor ay bY,
                  (fun z => xor (xor (u z) (v z)) bias), ?_⟩
              intro x y z
              rw [computedWire_gate,
                  gateValue_eval c hwf
                    (V.embed x y z) hboundC,
                  hfn, hu, hv]
              exact
                pairLin_xor_eval
                  bias ax ay bx bY
                  (u z) (v z) x y
          | andLike a b cc =>
              have hnotI :
                  ¬ SynDepends c i (.gate bound) := by
                intro hdep
                have hle :=
                  Bi.first_min
                    bound hboundC
                    ⟨a, b, cc, hfn⟩
                    hdep
                exact
                  (Nat.not_le_of_lt hboundFirst) hle
              have hnotJ :
                  ¬ SynDepends c j (.gate bound) := by
                intro hdep
                have hle :=
                  Bj.first_min
                    bound hboundC
                    ⟨a, b, cc, hfn⟩
                    hdep
                have hle' : Bi.first ≤ bound := by
                  simpa [heq] using hle
                exact
                  (Nat.not_le_of_lt hboundFirst) hle'
              refine
                ⟨false, false,
                  (fun z =>
                    gateValue c
                      (V.embed false false z) bound), ?_⟩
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
                      x y false y z k hki hkj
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
                      false y false false z k
                      hki hkj
              have hyJ :=
                gateValue_eq_of_not_synDepends
                  c hwf hboundC hnotJ
                  (V.embed false y z)
                  (V.embed false false z)
                  hagreeJ
              rw [computedWire_gate]
              simpa [pairLin] using hxyI.trans hyJ
  have href0 :=
    WFFrom_getD 0 c
      (by simpa [WF] using hwf)
      Bi.first Bi.first_lt
  have href :
      wireRefOk Bi.first (c.getD Bi.first GATE_DEFAULT).lhs ∧
      wireRefOk Bi.first (c.getD Bi.first GATE_DEFAULT).rhs := by
    simpa [Nat.zero_add] using href0
  have wire_at_first :
      ∀ w : Wire,
        wireRefOk Bi.first w →
        PairAffineWire c V w := by
    intro w hrefw
    cases w with
    | inp k =>
        exact pairAffine_input c V
    | const b =>
        exact pairAffine_const c V b
    | gate r =>
        exact
          gates_before
            Bi.first (Nat.le_refl _)
            r hrefw
  rcases wire_at_first
      (c.getD Bi.first GATE_DEFAULT).lhs href.1 with
    ⟨ax, ay, u, hu⟩
  rcases wire_at_first
      (c.getD Bi.first GATE_DEFAULT).rhs href.2 with
    ⟨bx, bY, v, hv⟩
  refine
    ⟨(fun a b =>
        evalGate
          (c.getD Bi.first GATE_DEFAULT).fn a b),
      ax, ay, bx, bY, u, v, ?_⟩
  intro x y z
  dsimp
  rw [gateValue_eval c hwf
        (V.embed x y z) Bi.first_lt,
      hu, hv]

def factorPost
    {Z : Type} (kind : Z → SliceKind)
    (m : Bool → Bool → Z → Bool)
    (b : Bool) (z : Z) : Bool :=
  if m false false z = b then
    target kind false false z
  else if m false true z = b then
    target kind false true z
  else if m true false z = b then
    target kind true false z
  else
    target kind true true z

theorem factorPost_correct
    {Z : Type} (kind : Z → SliceKind)
    (m : Bool → Bool → Z → Bool)
    (hdom :
      ∀ x y x' y' z,
        m x y z = m x' y' z →
        target kind x y z =
          target kind x' y' z) :
    ∀ x y z,
      target kind x y z =
        factorPost kind m (m x y z) z := by
  intro x y z
  cases x <;> cases y
  · simp [factorPost]
  · by_cases h00 :
        m false false z = m false true z
    · have ht :=
        hdom false false false true z h00
      simp [factorPost, h00, ht]
    · simp [factorPost, h00]
  · by_cases h00 :
        m false false z = m true false z
    · have ht :=
        hdom false false true false z h00
      simp [factorPost, h00, ht]
    · by_cases h01 :
          m false true z = m true false z
      · have ht :=
          hdom false true true false z h01
        simp [factorPost, h00, h01, ht]
      · simp [factorPost, h00, h01]
  · by_cases h00 :
        m false false z = m true true z
    · have ht :=
        hdom false false true true z h00
      simp [factorPost, h00, ht]
    · by_cases h01 :
          m false true z = m true true z
      · have ht :=
          hdom false true true true z h01
        simp [factorPost, h00, h01, ht]
      · by_cases h10 :
            m true false z = m true true z
        · have ht :=
            hdom true false true true z h10
          simp [factorPost, h00, h01, h10, ht]
        · simp [factorPost, h00, h01, h10]

theorem common_first_gate
    (c : Circuit) (hwf : WF c)
    {i j : Nat}
    {Z : Type} {kind : Z → SliceKind}
    (V : PairView c i j kind)
    (Bi : BadWitness c i) (Bj : BadWitness c j)
    (heq : Bi.first = Bj.first) :
    ∃ (m : Bool → Bool → Z → Bool) (H : Bool → Z → Bool),
      (∀ x y z,
        target kind x y z = H (m x y z) z) ∧
      PairAffineGateForm m := by
  let m : Bool → Bool → Z → Bool :=
    fun x y z =>
      gateValue c (V.embed x y z) Bi.first
  have hdom :
      ∀ x y x' y' z,
        m x y z = m x' y' z →
        target kind x y z =
          target kind x' y' z := by
    simpa [m] using
      common_first_pair_dominator
        c hwf V Bi Bj heq
  have hform : PairAffineGateForm m := by
    simpa [m] using
      common_first_pair_affine_form
        c hwf V Bi Bj heq
  refine
    ⟨m, factorPost kind m, ?_, hform⟩
  exact factorPost_correct kind m hdom

theorem first_le_of_blocker_dep
    (c : Circuit)
    {i j : Nat}
    (Bi : BadWitness c i)
    (Bj : BadWitness c j)
    (hdep : SynDepends c j Bi.blocker) :
    Bj.first ≤ Bi.first := by
  rcases Bi.first_nonlinear with ⟨a, b, cc, hfn⟩
  apply
    Bj.first_min
      Bi.first Bi.first_lt
      ⟨a, b, cc, hfn⟩
  rcases Bi.blocker_operand with h | h
  · apply SynDepends.gate_r Bi.first
    rw [← h.2] at hdep
    exact hdep
  · apply SynDepends.gate_l Bi.first
    rw [← h.2] at hdep
    exact hdep

def pair_data
    (c : Circuit) (hwf : WF c)
    {i j : Nat} (_hij : i ≠ j)
    {Z : Type} {kind : Z → SliceKind}
    (V : PairView c i j kind)
    (Bi : BadWitness c i)
    (Bj : BadWitness c j) :
    TwoBadData kind := by
  let wx : Bool → Z → Bool :=
    blockerFun c V Bi
  let Vj : PairView c j i kind :=
    {
      embed := fun y x z => V.embed x y z
      at_i := by
        intro y x z
        exact V.at_j x y z
      at_j := by
        intro y x z
        exact V.at_i x y z
      off_pair := by
        intro y x y' x' z k hkj hki
        exact
          V.off_pair x y x' y' z k hki hkj
      computes := by
        intro y x z
        rw [V.computes x y z]
        cases hk : kind z <;> cases x <;> cases y <;>
          simp [target, sliceF, hk]
      complete := by
        intro a
        rcases V.complete a with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        intro k hkj hki
        exact hz k hki hkj
    }
  let wy : Bool → Z → Bool :=
    blockerFun c Vj Bj
  refine
    {
      wx := wx
      wy := wy
      wx_has_zero := ?_
      wy_has_zero := ?_
      wx_blocks := ?_
      wy_blocks := ?_
      tx := Bi.first
      ty := Bj.first
      y_before_x := ?_
      x_before_y := ?_
      common_gate := ?_
    }
  · rcases Bi.blocker_attains with ⟨a, ha⟩
    rcases V.complete a with ⟨z, hz⟩
    have hagree :
        ∀ k, k ≠ i →
          a k = V.embed false (a j) z k := by
      intro k hki
      by_cases hkj : k = j
      · subst k
        rw [V.at_j]
      · symm
        exact
          (V.off_pair false (a j) (a i) (a j) z k hki hkj).trans
            (hz k hki hkj)
    have hval :=
      computedWire_blocker_independent
        c hwf Bi a
        (V.embed false (a j) z)
        hagree
    refine ⟨a j, z, ?_⟩
    apply
      (blockerFun_eq_false_iff
        c V Bi (a j) z).2
    rw [← hval]
    exact ha
  · rcases Bj.blocker_attains with ⟨a, ha⟩
    rcases V.complete a with ⟨z, hz⟩
    have hagree :
        ∀ k, k ≠ j →
          a k = V.embed (a i) false z k := by
      intro k hkj
      by_cases hki : k = i
      · subst k
        rw [V.at_i]
      · symm
        exact
          (V.off_pair (a i) false (a i) (a j) z k hki hkj).trans
            (hz k hki hkj)
    have hval :=
      computedWire_blocker_independent
        c hwf Bj a
        (V.embed (a i) false z)
        hagree
    refine ⟨a i, z, ?_⟩
    apply
      (blockerFun_eq_false_iff
        c Vj Bj (a i) z).2
    rw [← hval]
    exact ha
  · intro y z hzero
    have hb0 :
        computedWire c (V.embed false y z) Bi.blocker =
          Bi.blockValue :=
      (blockerFun_eq_false_iff
        c V Bi y z).1 hzero
    have hagree :
        ∀ k, k ≠ i →
          V.embed false y z k =
          V.embed true y z k := by
      intro k hki
      by_cases hkj : k = j
      · subst k
        rw [V.at_j, V.at_j]
      · exact
          V.off_pair false y true y z
            k hki hkj
    have hb1 :
        computedWire c (V.embed true y z) Bi.blocker =
          Bi.blockValue := by
      rw [← hb0]
      exact
        (computedWire_blocker_independent
          c hwf Bi
          (V.embed false y z)
          (V.embed true y z)
          hagree).symm
    have hout :=
      blocker_guards_output
        c hwf Bi
        (V.embed false y z)
        (V.embed true y z)
        hagree hb0 hb1
    rw [V.computes false y z,
        V.computes true y z] at hout
    unfold dx
    rw [hout]
    simp
  · intro x z hzero
    have hb0 :
        computedWire c (V.embed x false z) Bj.blocker =
          Bj.blockValue :=
      (blockerFun_eq_false_iff
        c Vj Bj x z).1 hzero
    have hagree :
        ∀ k, k ≠ j →
          V.embed x false z k =
          V.embed x true z k := by
      intro k hkj
      by_cases hki : k = i
      · subst k
        rw [V.at_i, V.at_i]
      · exact
          V.off_pair x false x true z
            k hki hkj
    have hb1 :
        computedWire c (V.embed x true z) Bj.blocker =
          Bj.blockValue := by
      rw [← hb0]
      exact
        (computedWire_blocker_independent
          c hwf Bj
          (V.embed x false z)
          (V.embed x true z)
          hagree).symm
    have hout :=
      blocker_guards_output
        c hwf Bj
        (V.embed x false z)
        (V.embed x true z)
        hagree hb0 hb1
    rw [V.computes x false z,
        V.computes x true z] at hout
    unfold dy
    rw [hout]
    simp
  · intro hdep
    rcases hdep with ⟨z, hne⟩
    have hval :
        computedWire c (V.embed false false z) Bi.blocker ≠
          computedWire c (V.embed false true z) Bi.blocker := by
      intro heq
      apply hne
      unfold wx blockerFun
      rw [heq]
    have hagree :
        ∀ k, k ≠ j →
          V.embed false false z k =
          V.embed false true z k := by
      intro k hkj
      by_cases hki : k = i
      · subst k
        rw [V.at_i, V.at_i]
      · exact
          V.off_pair
            false false false true z
            k hki hkj
    have hsyn :=
      computedWire_ne_implies_synDepends
        c hwf (blocker_refOk c hwf Bi)
        (Nat.le_of_lt Bi.first_lt)
        (V.embed false false z)
        (V.embed false true z)
        hagree hval
    exact first_le_of_blocker_dep
      c Bi Bj hsyn
  · intro hdep
    rcases hdep with ⟨z, hne⟩
    have hval :
        computedWire c (V.embed false false z) Bj.blocker ≠
          computedWire c (V.embed true false z) Bj.blocker := by
      intro heq
      apply hne
      unfold wy blockerFun Vj
      rw [heq]
    have hagree :
        ∀ k, k ≠ i →
          V.embed false false z k =
          V.embed true false z k := by
      intro k hki
      by_cases hkj : k = j
      · subst k
        rw [V.at_j, V.at_j]
      · exact
          V.off_pair
            false false true false z
            k hki hkj
    have hsyn :=
      computedWire_ne_implies_synDepends
        c hwf (blocker_refOk c hwf Bj)
        (Nat.le_of_lt Bj.first_lt)
        (V.embed false false z)
        (V.embed true false z)
        hagree hval
    exact first_le_of_blocker_dep
      c Bj Bi hsyn
  · intro heq
    exact common_first_gate
      c hwf V Bi Bj heq

theorem two_bad_impossible_from_circuit
    (c : Circuit) (hwf : WF c)
    {i j : Nat} (hij : i ≠ j)
    {Z : Type} {kind : Z → SliceKind}
    (V : PairView c i j kind)
    (Bi : BadWitness c i)
    (Bj : BadWitness c j)
    {zL zM : Z}
    (hL : kind zL = SliceKind.left)
    (hM : kind zM = SliceKind.middle) :
    False := by
  exact
    two_bad_impossible kind hL hM
      (pair_data c hwf hij V Bi Bj)

end CircuitTwoBadBridge
