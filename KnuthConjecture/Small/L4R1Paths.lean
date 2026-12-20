import KnuthConjecture.Small.L4Canonical
import KnuthConjecture.Small.L4R1PairView

set_option autoImplicit false
namespace L4R1Paths
open R1Star
open CircuitTwoBadBridge
open L4GraphReducedMinimal
open L4ActualGraphCounts

def SourceUnique (c : Circuit) : Wire → Prop
  | .inp i => inpOutDeg c i = 1
  | .gate p => gateOutDeg c p = 1
  | .const _ => False

theorem source_reader_unique
    (c : Circuit) (_hwf : WF c)
    {w : Wire}
    {q r : Nat}
    (huniq : SourceUnique c w)
    (hq : q < c.length)
    (hr : r < c.length)
    (hqread : gateReads c q w)
    (hrread : gateReads c r w) :
    q = r := by
  cases w with
  | inp i =>
      exact
        inp_reader_unique_of_outDeg_one
          c i q r huniq
          hq hr hqread hrread
  | gate p =>
      exact
        gate_reader_unique_of_outDeg_one
          c p q r huniq
          hq hr hqread hrread
  | const b =>
      exact False.elim huniq

inductive ConsumerChain
    (c : Circuit) (boundary : Nat) :
    Wire → List Nat → Prop
  | nil {w : Wire}
      (hread : gateReads c boundary w) :
      ConsumerChain c boundary w []
  | cons {w : Wire} {q : Nat} {qs : List Nat}
      (hq : q < boundary)
      (hread : gateReads c q w)
      (hprivate : gateOutDeg c q = 1)
      (tail :
        ConsumerChain c boundary (.gate q) qs) :
      ConsumerChain c boundary w (q :: qs)

theorem ConsumerChain.unique
    (c : Circuit) (hwf : WF c)
    {boundary : Nat}
    (hboundary : boundary < c.length)
    {w : Wire} {xs : List Nat}
    (hx : ConsumerChain c boundary w xs) :
    ∀ (ys : List Nat),
      SourceUnique c w →
      ConsumerChain c boundary w ys →
      xs = ys := by
  induction hx with
  | nil hreadX =>
      intro ys huniq hy
      cases hy with
      | nil =>
          rfl
      | cons hq hreadQ hprivate tail =>
          have hqC : _ < c.length :=
            Nat.lt_trans hq hboundary
          have heq :=
            source_reader_unique
              c hwf huniq
              hboundary hqC
              hreadX hreadQ
          omega
  | cons hq hreadQ hprivate tail ih =>
      rename_i q qs
      intro ys huniq hy
      cases hy with
      | nil hreadY =>
          have hqC : _ < c.length :=
            Nat.lt_trans hq hboundary
          have heq :=
            source_reader_unique
              c hwf huniq
              hqC hboundary
              hreadQ hreadY
          omega
      | cons hr hreadR hrprivate tailR =>
          rename_i r rs
          have hqC : _ < c.length :=
            Nat.lt_trans hq hboundary
          have hrC : _ < c.length :=
            Nat.lt_trans hr hboundary
          have hqr :
              _ = _ :=
            source_reader_unique
              c hwf huniq
              hqC hrC
              hreadQ hreadR
          cases hqr
          have htail :=
            ih _ hprivate tailR
          exact
            congrArg (fun zs => q :: zs) htail

theorem ConsumerChain.extend
    {c : Circuit}
    {oldBoundary newBoundary : Nat}
    {w : Wire} {xs : List Nat}
    (hchain :
      ConsumerChain c oldBoundary w xs)
    (hbound : oldBoundary < newBoundary)
    (hread :
      gateReads c newBoundary
        (.gate oldBoundary))
    (hprivate :
      gateOutDeg c oldBoundary = 1) :
    ConsumerChain c newBoundary w
      (xs ++ [oldBoundary]) := by
  induction hchain with
  | nil hreadOld =>
      exact
        .cons hbound hreadOld hprivate
          (.nil hread)
  | cons hq hreadQ hqprivate tail ih =>
      exact
        .cons
          (Nat.lt_trans hq hbound)
          hreadQ hqprivate ih

inductive PrivateRev
    {c : Circuit} {i : Nat} :
    {w : Wire} → PrivateXorPath c i w → List Nat → Prop
  | input :
      PrivateRev (.input) []
  | gate_l
      (p : Nat) (b : Bool)
      (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.xorLike b)
      (hprivate : gateOutDeg c p = 1)
      {P : PrivateXorPath c i (c.getD p GATE_DEFAULT).lhs}
      {xs : List Nat}
      (hpath : PrivateRev P xs) :
      PrivateRev
        (.gate_l p b hfn hprivate P)
        (p :: xs)
  | gate_r
      (p : Nat) (b : Bool)
      (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.xorLike b)
      (hprivate : gateOutDeg c p = 1)
      {P : PrivateXorPath c i (c.getD p GATE_DEFAULT).rhs}
      {xs : List Nat}
      (hpath : PrivateRev P xs) :
      PrivateRev
        (.gate_r p b hfn hprivate P)
        (p :: xs)

theorem privateRev_carrier_eq
    {c : Circuit} {i : Nat}
    {u v : Wire} {xs : List Nat}
    {P : PrivateXorPath c i u}
    {Q : PrivateXorPath c i v}
    (hP : PrivateRev P xs)
    (hQ : PrivateRev Q xs) :
    u = v := by
  cases hP with
  | input =>
      cases hQ with
      | input =>
          rfl
  | gate_l p b hfn hprivate hpath =>
      cases hQ with
      | gate_l q bq hfnq hprivateq hpathQ =>
          rfl
      | gate_r q bq hfnq hprivateq hpathQ =>
          rfl
  | gate_r p b hfn hprivate hpath =>
      cases hQ with
      | gate_l q bq hfnq hprivateq hpathQ =>
          rfl
      | gate_r q bq hfnq hprivateq hpathQ =>
          rfl

theorem privatePath_chain
    (c : Circuit) (hwf : WF c) :
    ∀ {i : Nat} {w : Wire}
      (P : PrivateXorPath c i w)
      {boundary : Nat},
      boundary < c.length →
      gateReads c boundary w →
      ∃ xs, PrivateRev P xs ∧
        ConsumerChain c boundary (.inp i) xs.reverse := by
  intro i w P
  induction P with
  | input =>
      intro boundary hboundary hread
      exact ⟨[], .input, .nil hread⟩
  | gate_l p b hfn hprivate P ih =>
      intro boundary hboundary hread
      have hpBound :
          p < boundary :=
        lt_of_gateReads_gate
          c hwf hboundary hread
      have hpC :
          p < c.length :=
        Nat.lt_trans hpBound hboundary
      have hsub :
          ∃ xs, PrivateRev P xs ∧
            ConsumerChain c p (.inp i) xs.reverse :=
        ih hpC (Or.inl rfl)
      rcases hsub with ⟨xs, hxs, hchain⟩
      have hext :=
        ConsumerChain.extend
          hchain hpBound hread hprivate
      exact
        ⟨p :: xs, .gate_l p b hfn hprivate hxs, by
          simpa using hext⟩
  | gate_r p b hfn hprivate P ih =>
      intro boundary hboundary hread
      have hpBound :
          p < boundary :=
        lt_of_gateReads_gate
          c hwf hboundary hread
      have hpC :
          p < c.length :=
        Nat.lt_trans hpBound hboundary
      have hsub :
          ∃ xs, PrivateRev P xs ∧
            ConsumerChain c p (.inp i) xs.reverse :=
        ih hpC (Or.inr rfl)
      rcases hsub with ⟨xs, hxs, hchain⟩
      have hext :=
        ConsumerChain.extend
          hchain hpBound hread hprivate
      exact
        ⟨p :: xs, .gate_r p b hfn hprivate hxs, by
          simpa using hext⟩

theorem private_carriers_eq_of_same_boundary
    (c : Circuit) (hwf : WF c)
    {i boundary : Nat}
    (hboundary : boundary < c.length)
    (hinput : inpOutDeg c i = 1)
    {u v : Wire}
    (P : PrivateXorPath c i u)
    (Q : PrivateXorPath c i v)
    (hu : gateReads c boundary u)
    (hv : gateReads c boundary v) :
    u = v := by
  obtain ⟨xs, hPx, hP⟩ :=
    privatePath_chain c hwf
      P hboundary hu
  obtain ⟨ys, hQy, hQ⟩ :=
    privatePath_chain c hwf
      Q hboundary hv
  have hrev :
      xs.reverse = ys.reverse :=
    ConsumerChain.unique
      c hwf hboundary hP
      ys.reverse
      hinput hQ
  have hxy : xs = ys := by
    have h := congrArg List.reverse hrev
    simpa using h
  subst ys
  exact privateRev_carrier_eq hPx hQy

theorem hasGate_is_private_xor
    {c : Circuit} {i : Nat}
    {w : Wire}
    {P : PrivateXorPath c i w}
    {q : Nat}
    (h :
      CircuitTwoBadBridge.PrivateXorPath.HasGate
        P q) :
    ∃ b : Bool,
      (c.getD q GATE_DEFAULT).fn =
        GateFn.xorLike b ∧
      gateOutDeg c q = 1 := by
  induction h with
  | gate_l_here p b hfn hprivate P =>
      exact ⟨b, hfn, hprivate⟩
  | gate_l_tail p b hfn hprivate P h ih =>
      exact ih
  | gate_r_here p b hfn hprivate P =>
      exact ⟨b, hfn, hprivate⟩
  | gate_r_tail p b hfn hprivate P h ih =>
      exact ih

theorem synDepends_shape
    {c : Circuit} {i : Nat} {w : Wire}
    (hdep : SynDepends c i w) :
    w = .inp i ∨
      ∃ p,
        w = .gate p ∧
          (SynDepends c i
              (c.getD p GATE_DEFAULT).lhs ∨
            SynDepends c i
              (c.getD p GATE_DEFAULT).rhs) := by
  cases hdep with
  | inp =>
      exact Or.inl rfl
  | gate_l p hsub =>
      exact Or.inr ⟨p, rfl, Or.inl hsub⟩
  | gate_r p hsub =>
      exact Or.inr ⟨p, rfl, Or.inr hsub⟩

theorem synDepends_before_boundary_hasGate
    (c : Circuit) (hwf : WF c)
    {i : Nat} {w : Wire}
    (P : PrivateXorPath c i w)
    {boundary q : Nat}
    (hboundary : boundary < c.length)
    (hread : gateReads c boundary w)
    (hinput : inpOutDeg c i = 1)
    (hq : q < boundary)
    (hdep : SynDepends c i (.gate q)) :
    CircuitTwoBadBridge.PrivateXorPath.HasGate
      P q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
      rcases synDepends_shape hdep with hinputShape | ⟨p, hp, hsub⟩
      · cases hinputShape
      · have hpq : q = p := by
          cases hp
          rfl
        cases hpq
        rcases hsub with hsub | hsub
        · rcases synDepends_shape hsub with hinputShape | ⟨r, hr, hsub⟩
          · have hclosed :=
              CircuitTwoBadBridge.PrivateXorPath.input_reader_closed
                c hwf P hboundary hread
                hinput
                (Nat.lt_trans hq hboundary)
                (Or.inl hinputShape)
            rcases hclosed with heq | hmem
            · omega
            · exact hmem
          · have hqC :
                q < c.length :=
              Nat.lt_trans hq hboundary
            have hrq :
                r < q :=
              lt_of_gateReads_gate
                c hwf hqC (Or.inl hr)
            have hrdep :
                SynDepends c i (.gate r) := by
              rcases hsub with hl | hr'
              · exact SynDepends.gate_l r hl
              · exact SynDepends.gate_r r hr'
            have hrmem :=
              ih r hrq
                (Nat.lt_trans hrq hq)
                hrdep
            have hclosed :=
              CircuitTwoBadBridge.PrivateXorPath.gate_reader_closed
                c hwf
                (P := P)
                hboundary hread
                hrmem
                hqC (Or.inl hr)
            rcases hclosed with heq | hmem
            · omega
            · exact hmem
        · rcases synDepends_shape hsub with hinputShape | ⟨r, hr, hsub⟩
          · have hclosed :=
              CircuitTwoBadBridge.PrivateXorPath.input_reader_closed
                c hwf P hboundary hread
                hinput
                (Nat.lt_trans hq hboundary)
                (Or.inr hinputShape)
            rcases hclosed with heq | hmem
            · omega
            · exact hmem
          · have hqC :
                q < c.length :=
              Nat.lt_trans hq hboundary
            have hrq :
                r < q :=
              lt_of_gateReads_gate
                c hwf hqC (Or.inr hr)
            have hrdep :
                SynDepends c i (.gate r) := by
              rcases hsub with hl | hr'
              · exact SynDepends.gate_l r hl
              · exact SynDepends.gate_r r hr'
            have hrmem :=
              ih r hrq
                (Nat.lt_trans hrq hq)
                hrdep
            have hclosed :=
              CircuitTwoBadBridge.PrivateXorPath.gate_reader_closed
                c hwf
                (P := P)
                hboundary hread
                hrmem
                hqC (Or.inr hr)
            rcases hclosed with heq | hmem
            · omega
            · exact hmem

end L4R1Paths
