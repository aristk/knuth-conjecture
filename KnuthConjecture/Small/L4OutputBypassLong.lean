import KnuthConjecture.Small.L4OutputBypassCounts
import KnuthConjecture.Small.L4R3RestrictionBridge

set_option autoImplicit false
namespace L4OutputBypassLong
open L4R3OutputBypass
open L4R3ReplaceGateAt
open L4R3RestrictionBridge
open L4OutputBypassCounts
open L4GraphReducedMinimal

/--
`dropCircuit4` only relabels primary-input wires.  Therefore an all-input
degeneracy witness survives the relabelling.
-/
theorem DegenAllX_dropCircuit4
    (i : Nat) (c : Circuit) (p : Nat)
    (hdeg : DegenAllX c p) :
    DegenAllX (dropCircuit4 i c) p := by
  rcases hdeg with hconst | haff
  · rcases hconst with ⟨b, hb⟩
    exact Or.inl ⟨b, fun x => by
      rw [runCircuitAux_dropCircuit4]
      exact hb _⟩
  · rcases haff with ⟨z, s, hz, hzne, hval⟩
    refine Or.inr
      ⟨dropWire4 i z, s, ?_, ?_, ?_⟩
    · intro k hk
      cases z with
      | inp j =>
          simp [dropWire4] at hk
      | const b =>
          simp [dropWire4] at hk
      | gate j =>
          have hjk : j = k := by
            simpa [dropWire4] using
              congrArg
                (fun w =>
                  match w with
                  | Wire.gate n => n
                  | _ => 0)
                hk
          subst k
          exact hz j rfl
    · intro hbad
      cases z with
      | inp j =>
          simp [dropWire4] at hbad
      | const b =>
          simp [dropWire4] at hbad
      | gate j =>
          apply hzne
          simpa [dropWire4] using hbad
    · intro x
      rw [runCircuitAux_dropCircuit4]
      rw [hval]
      rw [getWire_dropWire4]

/--
A source wire occurring in a `DegenAllX` witness at the surviving gate `k`
has the same value after `truncBiasGate`.  The only possible gate references
are strictly earlier than `k`, because the witness forbids `gate k` itself.
-/
theorem getWire_truncBiasGate_survivor_source
    (c : Circuit) (k : Nat) (bias : Bool)
    (hk : k < c.length)
    (z : Wire)
    (hz : ∀ j, z = Wire.gate j → j ≤ k)
    (hzne : z ≠ Wire.gate k)
    (x : Nat → Bool) :
    getWire x
        (runCircuitAux x []
          (truncBiasGate c k bias)) z =
      getWire x (runCircuitAux x [] c) z := by
  cases z with
  | inp i =>
      rfl
  | const b =>
      rfl
  | gate j =>
      have hjle : j ≤ k := hz j rfl
      have hjne : j ≠ k := by
        intro hjk
        apply hzne
        rw [hjk]
      have hjk : j < k := by omega
      simp only [getWire]
      exact
        runCircuitAux_getD_truncBiasGate_of_lt
          c k bias j hjk hk x

theorem xor_xor_assoc
    (a b d : Bool) :
    xor (xor a b) d =
      xor a (xor b d) := by
  cases a <;> cases b <;> cases d <;> rfl

/--
If the surviving gate `k` was itself `DegenAllX`, then it remains
`DegenAllX` when it becomes the output of `truncBiasGate`.  A possible
output-polarity flip merely toggles the constant/affine bias.
-/
theorem DegenAllX_truncBiasGate_at
    (c : Circuit) (k : Nat) (bias : Bool)
    (hk : k < c.length)
    (hdeg : DegenAllX c k) :
    DegenAllX (truncBiasGate c k bias) k := by
  let d := truncBiasGate c k bias
  have hdLen : d.length = k + 1 := by
    dsimp [d]
    exact truncBiasGate_length c hk bias
  have hdPos : 0 < d.length := by
    rw [hdLen]
    omega
  have hkLast : d.length - 1 = k := by
    rw [hdLen]
    omega
  have hgetOut :
      ∀ x : Nat → Bool,
        (runCircuitAux x [] d).getD k false =
          circuitOutput d x := by
    intro x
    have h :=
      output_eq_getD_last d x hdPos
    rw [hkLast] at h
    exact h.symm
  have hout :
      ∀ x : Nat → Bool,
        circuitOutput d x =
          xor
            ((runCircuitAux x [] c).getD k false)
            bias := by
    intro x
    dsimp [d]
    rw [circuitOutput_truncBiasGate c x hk bias]
    simp [computedWireFrom, getWire]

  rcases hdeg with hconst | haff
  · rcases hconst with ⟨b, hb⟩
    exact Or.inl
      ⟨xor b bias, fun x => by
        rw [hgetOut x, hout x, hb x]⟩
  · rcases haff with ⟨z, s, hz, hzne, hval⟩
    refine Or.inr
      ⟨z, xor s bias, hz, hzne, ?_⟩
    intro x
    calc
      (runCircuitAux x [] d).getD k false =
          circuitOutput d x :=
        hgetOut x
      _ =
          xor
            ((runCircuitAux x [] c).getD k false)
            bias :=
        hout x
      _ =
          xor
            (xor
              (getWire x
                (runCircuitAux x [] c) z)
              s)
            bias := by
        rw [hval x]
      _ =
          xor
            (getWire x
              (runCircuitAux x [] c) z)
            (xor s bias) :=
        xor_xor_assoc _ _ _
      _ =
          xor
            (getWire x
              (runCircuitAux x [] d) z)
            (xor s bias) := by
        rw [
          getWire_truncBiasGate_survivor_source
            c k bias hk z hz hzne x]

theorem xor_false_ne_xor_true
    (s : Bool) :
    xor false s ≠ xor true s := by
  cases s <;> simp [xor]

/--
A four-gate well-formed circuit for `MOD(3,2,3)` cannot have a degenerate
output.  Gate-valued affine outputs are shortened by the existing output
bypass and contradict `L(3,2) >= 4`; constant and input-affine outputs are
excluded directly by the certified non-constant/non-projection facts.
-/
theorem length4_r2_output_degenerate_impossible
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x = MOD 3 2 3 x)
    (hlen : c.length = 4)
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
    obtain ⟨x, hx⟩ :=
      (mod3_3_not_const_nor_proj
        2 (by omega)).1 b
    apply hx
    calc
      MOD 3 2 3 x =
          circuitOutput c x :=
        (hcomp x).symm
      _ =
          (runCircuitAux x [] c).getD p false :=
        hout x
      _ = b := hb x

  · rcases haff with ⟨z, s, hz, hzne, hval⟩
    cases hzw : z with
    | const b =>
        obtain ⟨x, hx⟩ :=
          (mod3_3_not_const_nor_proj
            2 (by omega)).1 (xor b s)
        apply hx
        calc
          MOD 3 2 3 x =
              circuitOutput c x :=
            (hcomp x).symm
          _ =
              (runCircuitAux x [] c).getD p false :=
            hout x
          _ =
              xor
                (getWire x
                  (runCircuitAux x [] c) z) s :=
            hval x
          _ = xor b s := by
            simp [hzw, getWire]

    | inp j =>
        by_cases hj : j < 3
        · obtain ⟨x, hx⟩ :=
            (mod3_3_not_const_nor_proj
              2 (by omega)).2 j s hj
          apply hx
          calc
            MOD 3 2 3 x =
                circuitOutput c x :=
              (hcomp x).symm
            _ =
                (runCircuitAux x [] c).getD p false :=
              hout x
            _ =
                xor
                  (getWire x
                    (runCircuitAux x [] c) z) s :=
              hval x
            _ = xor (x j) s := by
              simp [hzw, getWire]
        · let x : Nat → Bool :=
            fun m => if m = j then true else false
          let y : Nat → Bool :=
            fun m => x (clampIn m)
          have hj0 : j ≠ 0 := by omega
          have hxj : x j = true := by
            simp [x]
          have hyj : y j = false := by
            simp [y, x, clampIn, hj, Ne.symm hj0]
          have hmod :
              MOD 3 2 3 y =
                MOD 3 2 3 x := by
            dsimp [y]
            exact mod3_3_clampIn 2 x
          have hxAffine :
              MOD 3 2 3 x =
                xor (x j) s := by
            calc
              MOD 3 2 3 x =
                  circuitOutput c x :=
                (hcomp x).symm
              _ =
                  (runCircuitAux x [] c).getD p false :=
                hout x
              _ =
                  xor
                    (getWire x
                      (runCircuitAux x [] c) z) s :=
                hval x
              _ = xor (x j) s := by
                simp [hzw, getWire]
          have hyAffine :
              MOD 3 2 3 y =
                xor (y j) s := by
            calc
              MOD 3 2 3 y =
                  circuitOutput c y :=
                (hcomp y).symm
              _ =
                  (runCircuitAux y [] c).getD p false :=
                hout y
              _ =
                  xor
                    (getWire y
                      (runCircuitAux y [] c) z) s :=
                hval y
              _ = xor (y j) s := by
                simp [hzw, getWire]
          apply xor_false_ne_xor_true s
          calc
            xor false s =
                xor (y j) s := by rw [hyj]
            _ = MOD 3 2 3 y :=
                hyAffine.symm
            _ = MOD 3 2 3 x :=
                hmod
            _ = xor (x j) s :=
                hxAffine
            _ = xor true s := by rw [hxj]

    | gate k =>
        have hkLe : k ≤ p :=
          hz k hzw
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
                  (computedWireFrom x [] c
                    (.gate k)) s := by
          intro x
          calc
            circuitOutput c x =
                (runCircuitAux x [] c).getD p false :=
              hout x
            _ =
                xor
                  (getWire x
                    (runCircuitAux x [] c) z) s :=
              hval x
            _ =
                xor
                  (computedWireFrom x [] c
                    (.gate k)) s := by
              simp [computedWireFrom, hzw, getWire]
        obtain ⟨d, hdWF, hdOut, hdLen⟩ :=
          delete_degenerate_output_gate
            c hwf hkC hkProper s houtGate
        have hdComp :
            ∀ x : Nat → Bool,
              circuitOutput d x =
                MOD 3 2 3 x := by
          intro x
          rw [hdOut x]
          exact hcomp x
        have hfour : 4 ≤ d.length :=
          L3StructuralLower.lower_r2_wf hdWF hdComp
        omega

/--
The genuinely long gate-valued output bypass is impossible in the all-TRUE
restricted situation.

Assume a six-gate fixed circuit becomes a circuit for `MOD(3,2,3)` after
`dropCircuit4`, and two distinct internal gates `p,r` are already
`DegenAllX`.  If the degenerate output can be bypassed through a gate `k`
with at least one additional gate strictly between `k` and the end
(`k + 2 < length`), then:

* the lower bound forces the bypassed circuit to have exactly four gates,
  hence `k = 3`;
* among the two distinct internal positions `p,r`, at least one is at or
  before `k`;
* if it is before `k`, its degeneracy survives and contradicts length
  minimality;
* if it equals `k`, it becomes a degenerate output of a four-gate
  `MOD(3,2,3)` circuit, contradicting
  `length4_r2_output_degenerate_impossible`.
-/
theorem long_gate_output_bypass_impossible
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hlen6 : c.length = 6)
    (i : Nat)
    (hcompDrop :
      ∀ x : Nat → Bool,
        circuitOutput (dropCircuit4 i c) x =
          MOD 3 2 3 x)
    {k p r : Nat}
    (hk : k < c.length)
    (hgap : k + 2 < c.length)
    (bias : Bool)
    (hout :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          xor
            (computedWireFrom x [] c
              (.gate k)) bias)
    (hpInternal : p + 1 < c.length)
    (hrInternal : r + 1 < c.length)
    (hpr : p ≠ r)
    (hdegP : DegenAllX c p)
    (hdegR : DegenAllX c r) :
    False := by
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
      e.length = k + 1 := by
    dsimp [e]
    exact truncBiasGate_length c hk bias

  have hdWF : WFFrom 0 d := by
    dsimp [d]
    exact WFFrom_dropCircuit4 0 i e heWF
  have hdOutEq :
      ∀ x : Nat → Bool,
        circuitOutput d x =
          circuitOutput (dropCircuit4 i c) x := by
    dsimp [d]
    exact
      dropCircuit4_preserves_output_eq i heOut
  have hdComp :
      ∀ x : Nat → Bool,
        circuitOutput d x =
          MOD 3 2 3 x := by
    intro x
    rw [hdOutEq x]
    exact hcompDrop x
  have hdLen :
      d.length = k + 1 := by
    dsimp [d]
    rw [dropCircuit4_length]
    exact heLen

  have hfour : 4 ≤ d.length :=
    L3StructuralLower.lower_r2_wf hdWF hdComp
  have hk3 : k = 3 := by
    rw [hdLen] at hfour
    omega
  have hdLen4 : d.length = 4 := by
    rw [hdLen, hk3]

  have hmin :
      LengthMinimalFor (MOD 3 2 3) d := by
    refine
      { wf := hdWF
        computes := hdComp
        minimal := ?_ }
    intro z hzWF hzComp
    rw [hdLen4]
    exact L3StructuralLower.lower_r2_wf hzWF hzComp

  have hsmall : p ≤ k ∨ r ≤ k := by
    rw [hlen6] at hpInternal hrInternal
    rw [hk3]
    omega

  have contra :
      ∀ q : Nat, q + 1 < c.length → q ≤ k →
        DegenAllX c q → False := by
    intro q hqInternal hqLe hdegQ
    by_cases hqLt : q < k
    · have hdegE : DegenAllX e q := by
        dsimp [e]
        exact
          DegenAllX_truncBiasGate_of_lt
            c k bias q hqLt hk hdegQ
      have hdegD : DegenAllX d q := by
        dsimp [d]
        exact DegenAllX_dropCircuit4 i e q hdegE
      have hqD : q < d.length := by
        rw [hdLen]
        omega
      have hqDInternal : q + 1 < d.length := by
        rw [hdLen]
        omega
      exact
        internal_degenerate_shortens
          hmin hqD hqDInternal hdegD
    · have hqk : q = k := by omega
      have hdegE : DegenAllX e q := by
        subst q
        dsimp [e]
        exact
          DegenAllX_truncBiasGate_at
            c k bias hk hdegQ
      have hdegD : DegenAllX d q := by
        dsimp [d]
        exact DegenAllX_dropCircuit4 i e q hdegE
      have hqD : q < d.length := by
        rw [hdLen, hqk]
        omega
      have hqLast : q + 1 = d.length := by
        rw [hdLen, hqk]
      exact
        length4_r2_output_degenerate_impossible
          d hdWF hdComp hdLen4 hqD hqLast hdegD

  rcases hsmall with hpLe | hrLe
  · exact contra p hpInternal hpLe hdegP
  · exact contra r hrInternal hrLe hdegR

end L4OutputBypassLong
