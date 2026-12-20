import KnuthConjecture.Small.L4InputANDXorConsumerForcedThird
import KnuthConjecture.Small.L4R3Eliminate3Counts
import KnuthConjecture.Small.L4R3RestrictionFullCounts

set_option autoImplicit false
namespace L4InputANDXorConsumerFalseInternalCounts
open L4Canonical
open L4Structural
open L4R3CascadeLength
open L4R3Antichain
open L4R3RestrictionBridge
open L4InputANDXorConsumerForcedThird
open L4R3Eliminate3Counts
open L4R3RestrictionCounts
open L4R3RestrictionFullCounts
open L4ActualGraphCounts

/--
`fixInput` rewrites only primary-input wires, so the gate function at every
existing position is unchanged.
-/
theorem fixInput_gateFn_preserved
    (c : Circuit) (i : Nat) (b : Bool)
    {p : Nat} (hp : p < c.length) :
    let hp' : p < (fixInput i b c).length := by
      simpa [fixInput_length] using hp
    ((fixInput i b c).get ⟨p, hp'⟩).fn =
      (c.get ⟨p, hp⟩).fn := by
  dsimp
  have hget :=
    L4R3CascadeLength.fixInput_get_of_lt c i b hp
  have hfn :=
    congrArg (fun gd : GateDef => gd.fn) hget
  simpa [fixInputGate] using hfn

/--
Exact-count version of the already established internal FALSE branch.

If the blocked input-AND `p`, its named XOR consumer `q`, and the distinct
raw-input XOR reader `r` are all internal, then fixing the blocking input to
`false` makes all three gates degenerate.  Eliminating exactly those gates
removes one AND and two XORs.  Dropping the fixed fourth input only relabels
input wires, hence preserves both gate counts.

The returned witness already has the exact shape required by
`InputANDThreeGateCut`.
-/
theorem false_blocked_three_distinct_internal_gives_r0_counts
    (c : Circuit) (hcan : Canonical40 c)
    {t p q r : Nat}
    {aq ar : Bool}
    (ht : t < 4)
    (hblock : BlockedDirectAndAt c t p false)
    (hpq : p < q)
    (hq : q < c.length)
    (hqfn :
      (c.getD q GATE_DEFAULT).fn =
        GateFn.xorLike aq)
    (hreadQ : ReadsGateAt c q p)
    (hr : r < c.length)
    (hrp : r ≠ p)
    (hrq : r ≠ q)
    (hrfn :
      (c.getD r GATE_DEFAULT).fn =
        GateFn.xorLike ar)
    (hreadR :
      (c.getD r GATE_DEFAULT).lhs = .inp t ∨
      (c.getD r GATE_DEFAULT).rhs = .inp t)
    (hpInternal : p + 1 < c.length)
    (hqInternal : q + 1 < c.length)
    (hrInternal : r + 1 < c.length) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x = MOD 3 0 3 x) ∧
      d.length = 3 ∧
      Acount c = Acount d + 1 ∧
      Xcount c = Xcount d + 2 := by
  have hblock0 := hblock
  rcases hblock with
    ⟨hp, a, b, cc, hpfnD, hside⟩

  let fixed := fixInput t false c

  have hwfFixed : WFFrom 0 fixed :=
    WFFrom_fixInput 0 t false c hcan.1.1

  have hlenFixed :
      fixed.length = c.length := by
    dsimp [fixed]
    exact fixInput_length t false c

  have hpFixed : p < fixed.length := by
    rw [hlenFixed]
    exact hp

  have hqFixed : q < fixed.length := by
    rw [hlenFixed]
    exact hq

  have hrFixed : r < fixed.length := by
    rw [hlenFixed]
    exact hr

  obtain ⟨out, hout⟩ :=
    blockedDirectAnd_constant_after_fix
      c hcan.1.1 hblock0

  have hdegP : DegenAllX fixed p :=
    Or.inl ⟨out, hout⟩

  have hreadQFixed :
      ReadsGateAt fixed q p := by
    dsimp [fixed]
    exact
      fixInput_preserves_gate_read
        c t false hq hreadQ

  have hreadQGet :
      (fixed.get ⟨q, hqFixed⟩).lhs = .gate p ∨
      (fixed.get ⟨q, hqFixed⟩).rhs = .gate p := by
    unfold ReadsGateAt at hreadQFixed
    rw [
      L4ActualGraphCounts.getD_eq_get_of_lt
        fixed q hqFixed GATE_DEFAULT]
      at hreadQFixed
    exact hreadQFixed

  have hdegQ : DegenAllX fixed q :=
    cascade_degenAllX
      fixed hwfFixed p out hout
      q hqFixed hreadQGet

  have hreadRGet :
      (c.get ⟨r, hr⟩).lhs = .inp t ∨
      (c.get ⟨r, hr⟩).rhs = .inp t := by
    rw [
      ← L4ActualGraphCounts.getD_eq_get_of_lt
        c r hr GATE_DEFAULT]
    exact hreadR

  have hdegR : DegenAllX fixed r := by
    dsimp [fixed]
    exact
      fixInput_degenAllX
        t false c hcan.1.1 r hr hreadRGet

  have hpfn :
      (c.get ⟨p, hp⟩).fn =
        GateFn.andLike a b cc := by
    rw [
      ← L4ActualGraphCounts.getD_eq_get_of_lt
        c p hp GATE_DEFAULT]
    exact hpfnD

  have hqfnGet :
      (c.get ⟨q, hq⟩).fn =
        GateFn.xorLike aq := by
    rw [
      ← L4ActualGraphCounts.getD_eq_get_of_lt
        c q hq GATE_DEFAULT]
    exact hqfn

  have hrfnGet :
      (c.get ⟨r, hr⟩).fn =
        GateFn.xorLike ar := by
    rw [
      ← L4ActualGraphCounts.getD_eq_get_of_lt
        c r hr GATE_DEFAULT]
    exact hrfn

  have hpfnFixed :
      (fixed.get ⟨p, hpFixed⟩).fn =
        GateFn.andLike a b cc := by
    have hpres :
        (fixed.get ⟨p, hpFixed⟩).fn =
          (c.get ⟨p, hp⟩).fn := by
      dsimp [fixed]
      exact fixInput_gateFn_preserved c t false hp
    rw [hpres]
    exact hpfn

  have hqfnFixed :
      (fixed.get ⟨q, hqFixed⟩).fn =
        GateFn.xorLike aq := by
    have hpres :
        (fixed.get ⟨q, hqFixed⟩).fn =
          (c.get ⟨q, hq⟩).fn := by
      dsimp [fixed]
      exact fixInput_gateFn_preserved c t false hq
    rw [hpres]
    exact hqfnGet

  have hrfnFixed :
      (fixed.get ⟨r, hrFixed⟩).fn =
        GateFn.xorLike ar := by
    have hpres :
        (fixed.get ⟨r, hrFixed⟩).fn =
          (c.get ⟨r, hr⟩).fn := by
      dsimp [fixed]
      exact fixInput_gateFn_preserved c t false hr
    rw [hpres]
    exact hrfnGet

  have hpInternalFixed :
      p + 1 < fixed.length := by
    rw [hlenFixed]
    exact hpInternal

  have hqInternalFixed :
      q + 1 < fixed.length := by
    rw [hlenFixed]
    exact hqInternal

  have hrInternalFixed :
      r + 1 < fixed.length := by
    rw [hlenFixed]
    exact hrInternal

  obtain
    ⟨e, heWF, heOut, heLen,
      heA, heX⟩ :=
    eliminate3_allX_oneAnd_twoXor_counts
      fixed hwfFixed
      p r q
      hpq
      hpFixed hrFixed hqFixed
      (by
        intro h
        exact hrp h.symm)
      hrq
      hpInternalFixed
      hrInternalFixed
      hqInternalFixed
      hdegP hdegR hdegQ
      a b cc ar aq
      hpfnFixed hrfnFixed hqfnFixed

  let d := dropCircuit4 t e

  have hdWF : WFFrom 0 d := by
    dsimp [d]
    exact
      WFFrom_dropCircuit4 0 t e heWF

  have heLen3 : e.length = 3 := by
    rw [hlenFixed, hcan.1.2.2] at heLen
    omega

  have hdLen : d.length = 3 := by
    dsimp [d]
    rw [dropCircuit4_length]
    exact heLen3

  have hdComp :
      ∀ x : Nat → Bool,
        circuitOutput d x =
          MOD 3 0 3 x := by
    intro x
    calc
      circuitOutput d x =
          circuitOutput e
            (fun k => x (dropMap4 t k)) := by
        dsimp [d]
        exact circuitOutput_dropCircuit4 t e x
      _ =
          circuitOutput fixed
            (fun k => x (dropMap4 t k)) :=
        heOut _
      _ =
          circuitOutput
            (restrictCircuit4 t false c) x := by
        dsimp [fixed]
        exact
          (circuitOutput_dropCircuit4
            t (fixInput t false c) x).symm
      _ = MOD 3 0 3 x :=
        restrictCircuit4_false_computes_r0
          c hcan.1.2.1 ht x

  have hAfix :
      Acount fixed = Acount c := by
    dsimp [fixed]
    exact Acount_fixInput t false c

  have hXfix :
      Xcount fixed = Xcount c := by
    dsimp [fixed]
    exact Xcount_fixInput t false c

  have hAdrop :
      Acount d = Acount e := by
    dsimp [d]
    exact Acount_dropCircuit4 t e

  have hXdrop :
      Xcount d = Xcount e := by
    dsimp [d]
    exact Xcount_dropCircuit4 t e

  refine
    ⟨d, hdWF, hdComp, hdLen, ?_, ?_⟩
  · omega
  · omega

end L4InputANDXorConsumerFalseInternalCounts
