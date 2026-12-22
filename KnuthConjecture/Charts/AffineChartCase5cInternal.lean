import KnuthConjecture.Charts.Case4cdClassifyResidual
import KnuthConjecture.Foundations.GMOD3

open ValidateWeightedGENormalization

set_option autoImplicit false

/-- Read every input `k >= n` as the constant `false`. -/
def clampInputWire (n : Nat) : Wire → Wire
  | .inp k => if k < n then Wire.inp k else Wire.const false
  | w => w

def clampInputGate (n : Nat) (gd : GateDef) : GateDef :=
  { gd with lhs := clampInputWire n gd.lhs, rhs := clampInputWire n gd.rhs }

/-- The circuit with all out-of-universe inputs fixed to `false`.  No gate
    moves, so size and gate references are unchanged. -/
def clampInputs (n : Nat) (c : Circuit) : Circuit :=
  c.map (clampInputGate n)

/-- The assignment a clamped circuit actually reads. -/
def clampEnv (n : Nat) (x : Nat → Bool) : Nat → Bool :=
  fun i => if i < n then x i else false

theorem getWire_clampInputWire (n : Nat) (x : Nat → Bool) (prior : List Bool)
    (w : Wire) :
    getWire x prior (clampInputWire n w) = getWire (clampEnv n x) prior w := by
  cases w with
  | inp k =>
      by_cases h : k < n
      · simp [clampInputWire, getWire, clampEnv, h]
      · simp [clampInputWire, getWire, clampEnv, h]
  | gate k => rfl
  | const b => rfl

/-- Evaluating the clamped circuit is evaluating the original one on the
    clamped assignment, gate by gate. -/
theorem runCircuitAux_clampInputs (n : Nat) (x : Nat → Bool) :
    ∀ (prior : List Bool) (c : Circuit),
      runCircuitAux x prior (clampInputs n c) =
        runCircuitAux (clampEnv n x) prior c := by
  intro prior c
  induction c generalizing prior with
  | nil => rfl
  | cons gd rest ih =>
      have hv : evalGate (clampInputGate n gd).fn
            (getWire x prior (clampInputGate n gd).lhs)
            (getWire x prior (clampInputGate n gd).rhs) =
          evalGate gd.fn (getWire (clampEnv n x) prior gd.lhs)
            (getWire (clampEnv n x) prior gd.rhs) := by
        show evalGate gd.fn (getWire x prior (clampInputWire n gd.lhs))
            (getWire x prior (clampInputWire n gd.rhs)) = _
        rw [getWire_clampInputWire, getWire_clampInputWire]
      show evalGate (clampInputGate n gd).fn
            (getWire x prior (clampInputGate n gd).lhs)
            (getWire x prior (clampInputGate n gd).rhs) ::
          runCircuitAux x (prior ++ [evalGate (clampInputGate n gd).fn
            (getWire x prior (clampInputGate n gd).lhs)
            (getWire x prior (clampInputGate n gd).rhs)]) (clampInputs n rest) =
        evalGate gd.fn (getWire (clampEnv n x) prior gd.lhs)
            (getWire (clampEnv n x) prior gd.rhs) ::
          runCircuitAux (clampEnv n x) (prior ++ [evalGate gd.fn
            (getWire (clampEnv n x) prior gd.lhs)
            (getWire (clampEnv n x) prior gd.rhs)]) rest
      rw [hv]
      exact congrArg _ (ih _)

theorem clampInputs_length (n : Nat) (c : Circuit) :
    (clampInputs n c).length = c.length := by
  simp [clampInputs]

theorem WFFrom_clampInputs (n : Nat) :
    ∀ (off : Nat) (c : Circuit), WFFrom off c → WFFrom off (clampInputs n c)
  | _, [], _ => trivial
  | off, gd :: rest, ⟨hl, hr, hrest⟩ => by
      have hw : ∀ w : Wire, wireRefOk off w → wireRefOk off (clampInputWire n w) := by
        intro w hw
        cases w with
        | inp k =>
            show wireRefOk off (if k < n then Wire.inp k else Wire.const false)
            by_cases h : k < n
            · rw [ite_eq_left h]
              trivial
            · rw [ite_eq_right h]
              trivial
        | gate j => exact hw
        | const b => trivial
      exact ⟨hw _ hl, hw _ hr, WFFrom_clampInputs n (off + 1) rest hrest⟩

theorem inputsInUniverse_clampInputs (n : Nat) (c : Circuit) :
    InputsInUniverse (clampInputs n c) n := by
  intro q hq k hk
  have hq' : q < c.length := by
    rw [clampInputs_length] at hq
    exact hq
  have hget : (clampInputs n c).getD q GATE_DEFAULT =
      clampInputGate n (c.getD q GATE_DEFAULT) := by
    rw [getD_eq_get _ q hq, getD_eq_get c q hq']
    simp [clampInputs]
  rw [hget] at hk
  have hwire : ∀ w : Wire, (clampInputWire n w == Wire.inp k) = true → k < n := by
    intro w hw
    cases w with
    | inp j =>
        by_cases h : j < n
        · simp [clampInputWire, h] at hw
          omega
        · simp [clampInputWire, h] at hw
    | gate j => simp [clampInputWire] at hw
    | const b => simp [clampInputWire] at hw
  unfold refsInpB at hk
  simp only [Bool.or_eq_true] at hk
  rcases hk with h | h
  · exact hwire _ h
  · exact hwire _ h

/-- The target on `List.range n` reads only the first `n` inputs. -/
theorem GMOD3_range_clampEnv (sign : Nat → Bool) (r n : Nat) (x : Nat → Bool) :
    GMOD3 sign r (List.range n) (clampEnv n x) = GMOD3 sign r (List.range n) x := by
  have hsum : wsumOver sign (List.range n) (clampEnv n x) =
      wsumOver sign (List.range n) x := by
    unfold wsumOver
    congr 1
    apply List.map_congr_left
    intro i hi
    have hin : i < n := List.mem_range.mp hi
    simp [wcontrib, clampEnv, hin]
  unfold GMOD3
  rw [hsum]

/-- Clamping keeps full-space correctness. -/
theorem correctOn_clampInputs (sign : Nat → Bool) (r n : Nat) (c : Circuit)
    (hcorrect : CorrectOn sign r (List.range n) c) :
    CorrectOn sign r (List.range n) (clampInputs n c) := by
  intro x
  unfold circuitOutput
  rw [runCircuitAux_clampInputs n x [] c]
  have h := hcorrect (clampEnv n x)
  unfold circuitOutput at h
  rw [h, GMOD3_range_clampEnv]
