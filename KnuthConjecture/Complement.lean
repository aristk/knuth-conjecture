import KnuthConjecture.LowerBounds

set_option autoImplicit false

namespace KnuthConjecture

private def primaryPhase : Wire → Bool
  | .inp _ => true
  | _ => false

private def complementGate (g : GateDef) : GateDef :=
  { g with fn := KnuthMenu.negFn (primaryPhase g.lhs) (primaryPhase g.rhs) g.fn }

private theorem complement_wire (x : Nat → Bool) (prior : List Bool) (w : Wire) :
    getWire (fun i => !x i) prior w = xor (getWire x prior w) (primaryPhase w) := by
  cases w <;> simp [getWire, primaryPhase]

#print axioms complement_wire

private theorem complement_run (x : Nat → Bool) (prior : List Bool) (c : Circuit) :
    runCircuitAux x prior (c.map complementGate) = runCircuitAux (fun i => !x i) prior c := by
  induction c generalizing prior with
  | nil => rfl
  | cons g c ih =>
    simp only [List.map_cons, runCircuitAux, complementGate, KnuthMenu.evalGate_negFn,
      complement_wire, ih]

#print axioms complement_run

private theorem complement_wf {c : Circuit} {off : Nat} (h : WFFrom off c) :
    WFFrom off (c.map complementGate) := by
  induction c generalizing off with
  | nil => trivial
  | cons g c ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

#print axioms complement_wf

/-- Complementing the primary inputs exchanges residues whose sum equals n modulo three.
    Absorb all input phases into the gate tables, leaving the wires unchanged. -/
theorem complement_circuit {n r s : Nat} (hrs : (r + s) % 3 = n % 3) {c : Circuit}
    (hw : WFFrom 0 c) (hc : ∀ x, circuitOutput c x = MOD 3 r n x) :
    ∃ d : Circuit, WFFrom 0 d ∧ (∀ x, circuitOutput d x = MOD 3 s n x) ∧ d.length = c.length := by
  refine ⟨c.map complementGate, complement_wf hw, ?_, by rw [List.length_map]⟩
  intro x
  rw [circuitOutput, complement_run, ← circuitOutput, hc]
  have := KnuthAnchor.popcount_compl n x
  unfold MOD
  rw [decide_eq_decide]
  omega

#print axioms complement_circuit

theorem complexity_complement {n r s : Nat} (hrs : (r + s) % 3 = n % 3) :
    complexity n r = complexity n s := by
  by_cases hn : 2 ≤ n
  · have le {a b : Nat} (h : (a + b) % 3 = n % 3) : complexity n b ≤ complexity n a := by
      obtain ⟨C, p, hc, hl⟩ := (complexity_spec n a).attained
      obtain ⟨c, hw, hlen, he⟩ := KnuthTiny.absorb hn C p hc.wf hc.on_stream
      obtain ⟨d, hd, he', hlen'⟩ := complement_circuit h hw he
      have hpos : 0 < d.length := by
        apply Nat.pos_of_ne_zero
        intro hnil
        obtain ⟨x, hx⟩ := KnuthMenuLemmas.MOD3_not_const b n hn false
        exact hx (by rw [← he' x, List.eq_nil_of_length_eq_zero hnil]; rfl)
      have := (KnuthTiny.LFree_spec n b).1 (unembed d) false (unembed_wf d hpos hd)
        (fun x => by rw [unembed_output d hpos, Bool.xor_false, he'])
      rw [unembed_length] at this
      unfold complexity at *
      omega
    exact Nat.le_antisymm (le (by rw [Nat.add_comm]; exact hrs)) (le hrs)
  rw [exact_small (by omega), exact_small (by omega)]
  simp [predicted, show n ≤ 1 by omega]

#print axioms complexity_complement

end KnuthConjecture
