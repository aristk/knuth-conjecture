import KnuthConjecture.Small.L4InputANDXorConsumerOutputBoundary2
import KnuthConjecture.Small.L4OutputDegenR2GateSource

set_option autoImplicit false
namespace L4OutputBypassR2Closure
open L4R3OutputBypass
open L4R3RestrictionBridge
open L4GraphReducedMinimal
open L4OutputBypassCounts
open L4OutputBypassLong
open L4OutputDegenR2GateSource
open L4InputANDXorConsumerOutputBoundary2

/--
A five-gate circuit whose dropped version computes `MOD(3,2,3)` cannot
simultaneously have a degenerate output and a distinct internal degenerate
gate.

The proof bypasses the output first.  A long bypass immediately yields a
circuit of length at most three after dropping the fixed input.  In the
tight bypass case the result has length four; the surviving internal
degeneracy is then either internal, contradicting minimality, or is exactly
the new output, contradicting output non-degeneracy of a minimal four-gate
`MOD(3,2,3)` circuit.
-/
theorem length5_r2_output_degenerate_with_internal_impossible
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hlen5 : c.length = 5)
    (i : Nat)
    (hcompDrop :
      ∀ x : Nat → Bool,
        circuitOutput (dropCircuit4 i c) x =
          MOD 3 2 3 x)
    {q r : Nat}
    (hq : q < c.length)
    (hqOut : q + 1 = c.length)
    (hrInternal : r + 1 < c.length)
    (hrq : r ≠ q)
    (hdegQ : DegenAllX c q)
    (hdegR : DegenAllX c r) :
    False := by
  obtain ⟨k, bias, hkq, hout⟩ :=
    output_degen_r2_has_gate_source
      c i q hq hqOut hcompDrop hdegQ

  have hk : k < c.length := by omega
  have hkProper : k + 1 < c.length := by omega

  by_cases hlong : k + 2 < c.length
  · let e := truncBiasGate c k bias
    let d := dropCircuit4 i e

    have heWF : WFFrom 0 e :=
      WFFrom_truncBiasGate c hwf k bias
    have heOut :
        ∀ x : Nat → Bool,
          circuitOutput e x =
            circuitOutput c x := by
      intro x
      dsimp [e]
      rw [circuitOutput_truncBiasGate c x hk bias]
      exact (hout x).symm

    have hdWF : WFFrom 0 d := by
      dsimp [d]
      exact WFFrom_dropCircuit4 0 i e heWF

    have hdComp :
        ∀ x : Nat → Bool,
          circuitOutput d x =
            MOD 3 2 3 x := by
      intro x
      dsimp [d]
      calc
        circuitOutput (dropCircuit4 i e) x =
            circuitOutput (dropCircuit4 i c) x :=
          dropCircuit4_preserves_output_eq i heOut x
        _ = MOD 3 2 3 x :=
          hcompDrop x

    have heLen :
        e.length = k + 1 := by
      dsimp [e]
      exact truncBiasGate_length c hk bias
    have hdLen :
        d.length = k + 1 := by
      dsimp [d]
      rw [dropCircuit4_length]
      exact heLen

    have hlow : 4 ≤ d.length :=
      L3StructuralLower.lower_r2_wf hdWF hdComp
    rw [hdLen] at hlow
    rw [hlen5] at hlong
    omega

  · have himmediate :
        k + 2 = c.length := by omega
    have hk3 : k = 3 := by
      rw [hlen5] at himmediate
      omega

    let e := truncBiasGate c k bias
    let d := dropCircuit4 i e

    have heWF : WFFrom 0 e :=
      WFFrom_truncBiasGate c hwf k bias
    have heOut :
        ∀ x : Nat → Bool,
          circuitOutput e x =
            circuitOutput c x := by
      intro x
      dsimp [e]
      rw [circuitOutput_truncBiasGate c x hk bias]
      exact (hout x).symm
    have heLen :
        e.length = 4 := by
      dsimp [e]
      rw [truncBiasGate_length c hk bias, hk3]

    have hdWF : WFFrom 0 d := by
      dsimp [d]
      exact WFFrom_dropCircuit4 0 i e heWF
    have hdComp :
        ∀ x : Nat → Bool,
          circuitOutput d x =
            MOD 3 2 3 x := by
      intro x
      dsimp [d]
      calc
        circuitOutput (dropCircuit4 i e) x =
            circuitOutput (dropCircuit4 i c) x :=
          dropCircuit4_preserves_output_eq i heOut x
        _ = MOD 3 2 3 x :=
          hcompDrop x
    have hdLen : d.length = 4 := by
      dsimp [d]
      rw [dropCircuit4_length]
      exact heLen

    have hrLe : r ≤ k := by
      rw [hlen5] at hrInternal
      rw [hk3]
      omega

    by_cases hrLt : r < k
    · have hdegE : DegenAllX e r := by
        dsimp [e]
        exact
          DegenAllX_truncBiasGate_of_lt
            c k bias r hrLt hk hdegR
      have hdegD : DegenAllX d r := by
        dsimp [d]
        exact DegenAllX_dropCircuit4 i e r hdegE

      have hminD :
          LengthMinimalFor (MOD 3 2 3) d := by
        refine
          { wf := hdWF
            computes := hdComp
            minimal := ?_ }
        intro z hzWF hzComp
        rw [hdLen]
        exact L3StructuralLower.lower_r2_wf hzWF hzComp

      have hrD : r < d.length := by
        rw [hdLen]
        rw [hk3] at hrLt
        omega
      have hrDInternal : r + 1 < d.length := by
        rw [hdLen]
        rw [hk3] at hrLt
        omega

      exact
        internal_degenerate_shortens
          hminD hrD hrDInternal hdegD

    · have hrk : r = k := by omega
      have hdegE : DegenAllX e r := by
        subst r
        dsimp [e]
        exact
          DegenAllX_truncBiasGate_at
            c k bias hk hdegR
      have hdegD : DegenAllX d r := by
        dsimp [d]
        exact DegenAllX_dropCircuit4 i e r hdegE

      have hrD : r < d.length := by
        rw [hdLen, hrk, hk3]
        omega
      have hrLast : r + 1 = d.length := by
        rw [hdLen, hrk, hk3]

      exact
        length4_r2_output_degenerate_impossible
          d hdWF hdComp hdLen hrD hrLast hdegD

/--
Six-gate closure lemma for the all-TRUE branch.

Assume the dropped circuit computes `MOD(3,2,3)`, the output is degenerate,
and there are two distinct internal degenerate gates.  Bypass the output
first.

* A long bypass is impossible by `long_gate_output_bypass_impossible`.
* In the immediate case the surviving source is gate 4.
  - If both internal degenerate gates are earlier than gate 4, both survive
    the bypass; deleting them gives a three-gate `MOD(3,2,3)` circuit,
    contradicting the four-gate lower bound.
  - If one of them is gate 4, the bypass produces a five-gate circuit with
    a degenerate output and the other gate still internally degenerate;
    the preceding five-gate lemma gives the contradiction.
-/
theorem length6_r2_output_degenerate_with_two_internal_impossible
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hlen6 : c.length = 6)
    (i : Nat)
    (hcompDrop :
      ∀ x : Nat → Bool,
        circuitOutput (dropCircuit4 i c) x =
          MOD 3 2 3 x)
    {q p r : Nat}
    (hq : q < c.length)
    (hqOut : q + 1 = c.length)
    (hpInternal : p + 1 < c.length)
    (hrInternal : r + 1 < c.length)
    (hpr : p ≠ r)
    (hdegQ : DegenAllX c q)
    (hdegP : DegenAllX c p)
    (hdegR : DegenAllX c r) :
    False := by
  obtain ⟨k, bias, hkq, hout⟩ :=
    output_degen_r2_has_gate_source
      c i q hq hqOut hcompDrop hdegQ

  have hk : k < c.length := by omega

  by_cases hlong : k + 2 < c.length
  · exact
      long_gate_output_bypass_impossible
        c hwf hlen6 i hcompDrop
        hk hlong bias hout
        hpInternal hrInternal hpr
        hdegP hdegR

  · have himmediate :
        k + 2 = c.length := by omega
    have hk4 : k = 4 := by
      rw [hlen6] at himmediate
      omega

    let e := truncBiasGate c k bias
    let d := dropCircuit4 i e

    have heWF : WFFrom 0 e :=
      WFFrom_truncBiasGate c hwf k bias
    have heOut :
        ∀ x : Nat → Bool,
          circuitOutput e x =
            circuitOutput c x := by
      intro x
      dsimp [e]
      rw [circuitOutput_truncBiasGate c x hk bias]
      exact (hout x).symm
    have heLen : e.length = 5 := by
      dsimp [e]
      rw [truncBiasGate_length c hk bias, hk4]

    have hdWF : WFFrom 0 d := by
      dsimp [d]
      exact WFFrom_dropCircuit4 0 i e heWF
    have hdComp :
        ∀ x : Nat → Bool,
          circuitOutput d x =
            MOD 3 2 3 x := by
      intro x
      dsimp [d]
      calc
        circuitOutput (dropCircuit4 i e) x =
            circuitOutput (dropCircuit4 i c) x :=
          dropCircuit4_preserves_output_eq i heOut x
        _ = MOD 3 2 3 x :=
          hcompDrop x
    have hdLen : d.length = 5 := by
      dsimp [d]
      rw [dropCircuit4_length]
      exact heLen

    have hpLe : p ≤ k := by
      rw [hlen6] at hpInternal
      rw [hk4]
      omega
    have hrLe : r ≤ k := by
      rw [hlen6] at hrInternal
      rw [hk4]
      omega

    have hcompDropE :
        ∀ x : Nat → Bool,
          circuitOutput (dropCircuit4 i e) x =
            MOD 3 2 3 x :=
      hdComp

    have atK :
        ∀ u v : Nat, u ≠ v → u = k → v < k →
          DegenAllX c u → DegenAllX c v → False := by
      intro u v huv huk hvk hdegU hdegV
      have hdegEU : DegenAllX e u := by
        subst u
        dsimp [e]
        exact
          DegenAllX_truncBiasGate_at
            c k bias hk hdegU
      have hdegEV : DegenAllX e v := by
        dsimp [e]
        exact
          DegenAllX_truncBiasGate_of_lt
            c k bias v hvk hk hdegV
      have huE : u < e.length := by
        rw [heLen]; omega
      have huOutE : u + 1 = e.length := by
        rw [heLen]; omega
      have hvInternalE : v + 1 < e.length := by
        rw [heLen]; omega
      exact
        length5_r2_output_degenerate_with_internal_impossible
          e heWF heLen i hcompDropE
          huE huOutE hvInternalE
          (by omega) hdegEU hdegEV

    by_cases hpLt : p < k
    · by_cases hrLt : r < k
      · have hdegEP : DegenAllX e p := by
          dsimp [e]
          exact
            DegenAllX_truncBiasGate_of_lt
              c k bias p hpLt hk hdegP
        have hdegER : DegenAllX e r := by
          dsimp [e]
          exact
            DegenAllX_truncBiasGate_of_lt
              c k bias r hrLt hk hdegR
        have hdegDP : DegenAllX d p := by
          dsimp [d]
          exact DegenAllX_dropCircuit4 i e p hdegEP
        have hdegDR : DegenAllX d r := by
          dsimp [d]
          exact DegenAllX_dropCircuit4 i e r hdegER

        have hpD : p < d.length := by
          rw [hdLen]
          rw [hk4] at hpLt
          omega
        have hrD : r < d.length := by
          rw [hdLen]
          rw [hk4] at hrLt
          omega
        have hpDInternal : p + 1 < d.length := by
          rw [hdLen]
          rw [hk4] at hpLt
          omega
        have hrDInternal : r + 1 < d.length := by
          rw [hdLen]
          rw [hk4] at hrLt
          omega

        obtain ⟨z, hzWF, hzOut, hzLen⟩ :=
          eliminate2_distinct_internal_length
            d hdWF p r hpD hrD hpr
            hpDInternal hrDInternal
            hdegDP hdegDR

        have hzComp :
            ∀ x : Nat → Bool,
              circuitOutput z x =
                MOD 3 2 3 x := by
          intro x
          rw [hzOut x]
          exact hdComp x

        have hzLen3 : z.length = 3 := by
          rw [hdLen] at hzLen
          omega
        have hlow : 4 ≤ z.length :=
          L3StructuralLower.lower_r2_wf hzWF hzComp
        rw [hzLen3] at hlow
        omega

      · have hrk : r = k := by omega
        exact atK r p hpr.symm hrk hpLt hdegR hdegP

    · have hpk : p = k := by omega
      have hrLt : r < k := by
        have hrNeK : r ≠ k := by
          intro hrk
          apply hpr
          rw [hpk, hrk]
        omega
      exact atK p r hpr hpk hrLt hdegP hdegR

end L4OutputBypassR2Closure
