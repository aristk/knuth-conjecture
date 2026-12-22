import KnuthConjecture.Foundations.GateEliminationDeletion

/-- Substitute every occurrence of `Wire.gate i` by the literal constant
    `b`; everything else is left untouched. -/
def substWire (i : Nat) (b : Bool) : Wire → Wire
  | .gate j => if j = i then Wire.const b else Wire.gate j
  | w       => w

def substGate (i : Nat) (b : Bool) (gd : GateDef) : GateDef :=
  { gd with lhs := substWire i b gd.lhs, rhs := substWire i b gd.rhs }

/-- Apply the substitution to every gate of the circuit. Note gate `i`
    itself is included in the `map` like any other gate — its OWN
    definition is untouched by the substitution (it cannot reference
    itself under `WF`, see the proof below), it is simply left in place
    as (about-to-be-provably) dead code. Deleting it and reindexing the
    rest is the separate, NOT-done step described in the file header. -/
def substCircuit (i : Nat) (b : Bool) (c : Circuit) : Circuit :=
  c.map (substGate i b)

@[simp] theorem substCircuit_length (i : Nat) (b : Bool) (c : Circuit) :
    (substCircuit i b c).length = c.length := by
  simp [substCircuit]

/-- **Main theorem.** Under well-formedness (`WFFrom off c`, i.e. every
    gate reads only strictly-earlier positions) and given that the
    circuit's OWN eventual value at position `i` (relative to the
    global numbering, `runCircuitAux x prior c` continuing on from
    `prior`) is `b`, substituting references to gate `i` by the literal
    constant `b` throughout `c` does not change the computed list of
    values AT ALL — not just the final output.

    The two hypotheses split exactly at the boundary `off`: `hlt`
    handles positions already fixed in `prior` (`i < off`), `hge`
    handles positions not yet reached (`off ≤ i`, referring to the
    circuit's own future computation of gate `i`). At the top-level
    call (`off = 0`, `prior = []`), `hlt` is vacuous and `hge` reduces
    to exactly "the circuit's own value at position `i` is `b`" — the
    natural, checkable hypothesis a caller would have in hand right
    after applying `andLike_trivializable`/`_second`. -/
theorem substCircuit_correct (i : Nat) (b : Bool) (x : Nat → Bool) :
    ∀ (off : Nat) (prior : List Bool) (c : Circuit),
      WFFrom off c →
      prior.length = off →
      (i < off → prior.getD i false = b) →
      (off ≤ i → (runCircuitAux x prior c).getD (i - off) false = b) →
      runCircuitAux x prior c = runCircuitAux x prior (substCircuit i b c) := by
  intro off prior c
  induction c generalizing off prior with
  | nil => intro _ _ _ _; rfl
  | cons gd rest ih =>
    intro hwf hlen hlt hge
    obtain ⟨hlhs, hrhs, hwfrest⟩ := hwf
    -- The two wires of `gd` evaluate identically before/after substitution.
    have hwire : ∀ w, wireRefOk off w →
        getWire x prior w = getWire x prior (substWire i b w) := by
      intro w hok
      cases w with
      | inp k => rfl
      | const v => rfl
      | gate j =>
        by_cases hji : j = i
        · -- `wireRefOk off (gate j)` says `j < off`, hence (via `j = i`) `i < off`.
          have hjoff : j < off := hok
          have hioff : i < off := hji ▸ hjoff
          have hbval : prior.getD i false = b := hlt hioff
          have hjbval : prior.getD j false = b := by rw [hji]; exact hbval
          simp only [substWire, ite_eq_left hji, getWire]
          exact hjbval
        · simp only [substWire, ite_eq_right hji, getWire]
    have hv : evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) =
        evalGate gd.fn (getWire x prior (substWire i b gd.lhs))
                        (getWire x prior (substWire i b gd.rhs)) := by
      rw [hwire gd.lhs hlhs, hwire gd.rhs hrhs]
    show evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) ::
          runCircuitAux x
            (prior ++ [evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs)]) rest =
        evalGate (substGate i b gd).fn
            (getWire x prior (substGate i b gd).lhs) (getWire x prior (substGate i b gd).rhs) ::
          runCircuitAux x
            (prior ++ [evalGate (substGate i b gd).fn
              (getWire x prior (substGate i b gd).lhs) (getWire x prior (substGate i b gd).rhs)])
            (substCircuit i b rest)
    have hgdeq : evalGate (substGate i b gd).fn
        (getWire x prior (substGate i b gd).lhs) (getWire x prior (substGate i b gd).rhs) =
        evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) := by
      show evalGate gd.fn (getWire x prior (substWire i b gd.lhs))
             (getWire x prior (substWire i b gd.rhs)) =
           evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs)
      rw [← hv]
    rw [hgdeq]
    refine congrArg
      (evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) :: ·) ?_
    -- Recurse at `off + 1`, `prior ++ [that gate's value]`.
    apply ih (off + 1) (prior ++ [evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs)])
      hwfrest
    · simp [hlen]
    · intro hi
      rcases Nat.lt_or_ge i off with hi' | hi'
      · rw [getD_append_lt prior _ false i (by omega)]
        exact hlt hi'
      · -- `i < off + 1` and `i ≥ off` forces `i = off`.
        have hieq : i = off := by omega
        have hidx : (prior ++
            [evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs)]).getD i false =
              evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) := by
          rw [hieq, ← hlen]
          exact getD_append_eq prior _ false
        rw [hidx]
        -- From `hge` at `off ≤ i` with `i = off`: the head value is `b`.
        have h0 := hge (by omega)
        have hidx0 : i - off = 0 := by omega
        rw [hidx0] at h0
        simpa [runCircuitAux] using h0
    · intro hi
      have hge' := hge (by omega)
      have hstep : i - off = (i - (off + 1)) + 1 := by omega
      rw [hstep] at hge'
      show (runCircuitAux x
              (prior ++ [evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs)])
              rest).getD (i - (off + 1)) false = b
      rw [show runCircuitAux x prior (gd :: rest) =
            evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) ::
              runCircuitAux x
                (prior ++ [evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs)])
                rest from rfl,
          List.getD_cons_succ] at hge'
      exact hge'

/-- Corollary at the top level (`off = 0`, `prior = []`): the natural
    form a caller has right after establishing "gate `i`'s own computed
    value, at this input `x`, is `b`". -/
theorem substCircuit_correct_top (i : Nat) (b : Bool) (x : Nat → Bool) (c : Circuit)
    (hwf : WF c) (hval : (runCircuitAux x [] c).getD i false = b) :
    runCircuitAux x [] c = runCircuitAux x [] (substCircuit i b c) :=
  substCircuit_correct i b x 0 [] c hwf rfl (by omega) (fun _ => hval)
