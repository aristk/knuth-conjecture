import KnuthConjecture.Small.L4OutputBypassLong

set_option autoImplicit false
namespace L4OutputDegenR2GateSource
open L4R3ReplaceGateAt
open L4R3RestrictionBridge
open L4GraphReducedMinimal

/--
If the output gate of `c` is `DegenAllX`, and after the four-to-three input
drop the circuit computes `MOD(3,2,3)`, then the degeneracy cannot be
constant or affine in a primary input.  Hence it must be affine in the value
of a strictly earlier gate.

This is the exact source-extraction lemma needed before splitting the
output-bypass into the long and immediate cases.
-/
theorem output_degen_r2_has_gate_source
    (c : Circuit)
    (i q : Nat)
    (_hq : q < c.length)
    (hqOut : q + 1 = c.length)
    (hcompDrop :
      ∀ x : Nat → Bool,
        circuitOutput (dropCircuit4 i c) x =
          MOD 3 2 3 x)
    (hdeg : DegenAllX c q) :
    ∃ k : Nat, ∃ bias : Bool,
      k < q ∧
      ∀ x : Nat → Bool,
        circuitOutput c x =
          xor
            (computedWireFrom x [] c
              (.gate k)) bias := by
  have hcpos : 0 < c.length := by omega
  have hqLast : c.length - 1 = q := by omega
  have houtQ :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          (runCircuitAux x [] c).getD q false := by
    intro x
    have h :=
      output_eq_getD_last c x hcpos
    rw [hqLast] at h
    exact h

  rcases hdeg with hconst | haff
  · rcases hconst with ⟨b, hb⟩
    obtain ⟨x, hx⟩ :=
      (mod3_3_not_const_nor_proj 2
        (by omega)).1 b
    exfalso
    apply hx
    calc
      MOD 3 2 3 x =
          circuitOutput
            (dropCircuit4 i c) x :=
        (hcompDrop x).symm
      _ =
          circuitOutput c
            (fun k => x (dropMap4 i k)) :=
        circuitOutput_dropCircuit4 i c x
      _ =
          (runCircuitAux
            (fun k => x (dropMap4 i k))
            [] c).getD q false :=
        houtQ _
      _ = b :=
        hb _

  · rcases haff with
      ⟨z, s, hz, hzne, hval⟩
    cases hzw : z with
    | const b =>
        obtain ⟨x, hx⟩ :=
          (mod3_3_not_const_nor_proj 2
            (by omega)).1 (xor b s)
        exfalso
        apply hx
        calc
          MOD 3 2 3 x =
              circuitOutput
                (dropCircuit4 i c) x :=
            (hcompDrop x).symm
          _ =
              circuitOutput c
                (fun k => x (dropMap4 i k)) :=
            circuitOutput_dropCircuit4 i c x
          _ =
              (runCircuitAux
                (fun k => x (dropMap4 i k))
                [] c).getD q false :=
            houtQ _
          _ =
              xor
                (getWire
                  (fun k => x (dropMap4 i k))
                  (runCircuitAux
                    (fun k => x (dropMap4 i k))
                    [] c)
                  z) s :=
            hval _
          _ = xor b s := by
            simp [hzw, getWire]

    | inp j =>
        obtain ⟨x, hx⟩ :=
          mod3_3_not_proj_any
            2 (by omega)
            (dropMap4 i j) s
        exfalso
        apply hx
        calc
          MOD 3 2 3 x =
              circuitOutput
                (dropCircuit4 i c) x :=
            (hcompDrop x).symm
          _ =
              circuitOutput c
                (fun k => x (dropMap4 i k)) :=
            circuitOutput_dropCircuit4 i c x
          _ =
              (runCircuitAux
                (fun k => x (dropMap4 i k))
                [] c).getD q false :=
            houtQ _
          _ =
              xor
                (getWire
                  (fun k => x (dropMap4 i k))
                  (runCircuitAux
                    (fun k => x (dropMap4 i k))
                    [] c)
                  z) s :=
            hval _
          _ =
              xor (x (dropMap4 i j)) s := by
            simp [hzw, getWire]

    | gate k =>
        have hkLe : k ≤ q :=
          hz k hzw
        have hkNe : k ≠ q := by
          intro hkq
          apply hzne
          rw [hzw, hkq]
        have hkq : k < q := by omega
        refine
          ⟨k, s, hkq, ?_⟩
        intro x
        calc
          circuitOutput c x =
              (runCircuitAux x [] c).getD q false :=
            houtQ x
          _ =
              xor
                (getWire x
                  (runCircuitAux x [] c) z) s :=
            hval x
          _ =
              xor
                (computedWireFrom x [] c
                  (.gate k)) s := by
            simp [computedWireFrom, hzw]

end L4OutputDegenR2GateSource
