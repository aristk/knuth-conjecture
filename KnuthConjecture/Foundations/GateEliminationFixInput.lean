import KnuthConjecture.Foundations.GateEliminationBasic

/-- Replace every reference to circuit input `i` by the literal
    constant `b`; everything else (other inputs, gate references,
    already-folded constants) is left untouched. -/
def fixInputWire (i : Nat) (b : Bool) : Wire → Wire
  | .inp j => if j = i then Wire.const b else Wire.inp j
  | w      => w

def fixInputGate (i : Nat) (b : Bool) (gd : GateDef) : GateDef :=
  { gd with lhs := fixInputWire i b gd.lhs, rhs := fixInputWire i b gd.rhs }

/-- Apply the fix to every gate of the circuit. Unlike `substCircuit`,
    there is no distinguished position `i` being deleted here — `i` is
    an input index, not a gate position, and every gate (including
    ones that don't mention input `i` at all) is simply mapped over. -/
def fixInput (i : Nat) (b : Bool) (c : Circuit) : Circuit :=
  c.map (fixInputGate i b)

@[simp] theorem fixInput_length (i : Nat) (b : Bool) (c : Circuit) :
    (fixInput i b c).length = c.length := by
  simp [fixInput]

/-- Pointwise wire fact underlying `fixInput_correct`: under `x i = b`,
    a wire evaluates the same before and after the fix, for ANY
    `prior`/position — no well-formedness needed, since `fixInputWire`
    never touches `Wire.gate` references at all. -/
theorem getWire_fixInputWire (x : Nat → Bool) (prior : List Bool) (i : Nat) (b : Bool)
    (hxi : x i = b) (w : Wire) :
    getWire x prior w = getWire x prior (fixInputWire i b w) := by
  cases w with
  | inp j =>
    by_cases h : j = i
    · simp [fixInputWire, getWire, h, hxi]
    · simp [fixInputWire, getWire, h]
  | gate k => rfl
  | const c => rfl

/-- **Main theorem.** Fixing input `i` to `b` throughout the circuit
    does not change the computed list of values at all, as long as the
    environment `x` agrees with the fix (`x i = b`) — i.e.
    `fixInput i b c`, evaluated on the SAME `x`, reproduces exactly
    `c`'s own computation on that `x`. No `WF`/positional hypothesis is
    needed (contrast `substCircuit_correct`), and the statement holds
    for every `prior`, not just the top-level `prior = []` call. -/
theorem fixInput_correct (i : Nat) (b : Bool) (x : Nat → Bool) (hxi : x i = b) :
    ∀ (prior : List Bool) (c : Circuit),
      runCircuitAux x prior c = runCircuitAux x prior (fixInput i b c) := by
  intro prior c
  induction c generalizing prior with
  | nil => rfl
  | cons gd rest ih =>
    have hv : evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) =
        evalGate (fixInputGate i b gd).fn
          (getWire x prior (fixInputGate i b gd).lhs)
          (getWire x prior (fixInputGate i b gd).rhs) := by
      show evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) =
           evalGate gd.fn (getWire x prior (fixInputWire i b gd.lhs))
                          (getWire x prior (fixInputWire i b gd.rhs))
      rw [getWire_fixInputWire x prior i b hxi gd.lhs,
          getWire_fixInputWire x prior i b hxi gd.rhs]
    show evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) ::
           runCircuitAux x
             (prior ++ [evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs)]) rest =
         evalGate (fixInputGate i b gd).fn
             (getWire x prior (fixInputGate i b gd).lhs) (getWire x prior (fixInputGate i b gd).rhs) ::
           runCircuitAux x
             (prior ++ [evalGate (fixInputGate i b gd).fn
               (getWire x prior (fixInputGate i b gd).lhs)
               (getWire x prior (fixInputGate i b gd).rhs)])
             (fixInput i b rest)
    rw [← hv]
    exact congrArg _ (ih _)

/-- Top-level corollary (`prior = []`), the natural form for a caller
    restricting a whole circuit's input. -/
theorem fixInput_correct_top (i : Nat) (b : Bool) (x : Nat → Bool) (hxi : x i = b) (c : Circuit) :
    runCircuitAux x [] c = runCircuitAux x [] (fixInput i b c) :=
  fixInput_correct i b x hxi [] c
