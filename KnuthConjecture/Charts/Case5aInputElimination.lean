import KnuthConjecture.Charts.WeightedGENormalization
import KnuthConjecture.Foundations.GateEliminationStep

open ValidateWeightedGENormalization

/-- `rewireWire` preserves whether a wire equals `Wire.inp k`, PROVIDED
    the replacement `z` isn't itself `Wire.inp k` -- mirrors
    `ValidateWeightedGENormalization.substWire_eq_inp` for the wire-case
    transformation. -/
theorem rewireWire_eq_inp (p : Nat) (z : Wire) (k : Nat) (hz : z ≠ Wire.inp k) (w : Wire) :
    (rewireWire p z w == Wire.inp k) = (w == Wire.inp k) := by
  cases w with
  | inp i => rfl
  | const b => rfl
  | gate q =>
    by_cases hqp : q = p
    · subst hqp
      have heq : rewireWire q z (Wire.gate q) = z := by simp [rewireWire]
      rw [heq]
      have h1 : (z == Wire.inp k) = false := by
        cases h : z == Wire.inp k
        · rfl
        · exact absurd (eq_of_beq h) hz
      have h2 : (Wire.gate q == Wire.inp k) = false := rfl
      rw [h1, h2]
    · simp [rewireWire, hqp]

/-- `referencesInput` is unaffected by `rewireCircuit`, given the
    replacement wire `z` isn't `Wire.inp k` -- the wire-case analogue of
    `ValidateWeightedGENormalization.referencesInput_substCircuit`. -/
theorem referencesInput_rewireCircuit (p : Nat) (z : Wire) (s : Bool) (k : Nat)
    (hz : z ≠ Wire.inp k) (c : Circuit) :
    referencesInput (rewireCircuit p z s c) k = referencesInput c k := by
  induction c with
  | nil => simp [referencesInput, rewireCircuit]
  | cons gd rest ih =>
    simp only [referencesInput, rewireCircuit, List.map_cons, List.any_cons] at ih ⊢
    simp only [rewireGate, rewireWire_eq_inp p z k hz]
    rw [ih]
