import KnuthConjecture.Foundations.GateEliminationInduction

def relabelWire (σ : Nat → Nat) : Wire → Wire
  | .inp m => .inp (σ m)
  | w      => w

def relabelGate (σ : Nat → Nat) (gd : GateDef) : GateDef :=
  { fn := gd.fn, lhs := relabelWire σ gd.lhs, rhs := relabelWire σ gd.rhs }

def relabel (σ : Nat → Nat) (c : Circuit) : Circuit := c.map (relabelGate σ)

@[simp] theorem relabel_length (σ : Nat → Nat) (c : Circuit) :
    (relabel σ c).length = c.length := by simp [relabel]

/-- Relabelling commutes with evaluation: reading `relabel σ c` under `x`
    is reading `c` under `x ∘ σ`. -/
theorem runCircuitAux_relabel (σ : Nat → Nat) (x : Nat → Bool) :
    ∀ (c : Circuit) (prior : List Bool),
      runCircuitAux x prior (relabel σ c)
        = runCircuitAux (fun m => x (σ m)) prior c := by
  intro c
  induction c with
  | nil => intro prior; rfl
  | cons gd rest ih =>
    intro prior
    have hw : ∀ w : Wire,
        getWire x prior (relabelWire σ w) = getWire (fun m => x (σ m)) prior w := by
      intro w; cases w <;> rfl
    show _ :: runCircuitAux x (prior ++ [_]) (relabel σ rest)
      = _ :: runCircuitAux (fun m => x (σ m)) (prior ++ [_]) rest
    simp only [relabelGate, hw]
    rw [ih]

theorem circuitOutput_relabel (σ : Nat → Nat) (x : Nat → Bool) (c : Circuit) :
    circuitOutput (relabel σ c) x = circuitOutput c (fun m => x (σ m)) := by
  unfold circuitOutput
  rw [runCircuitAux_relabel]

/-- `relabel` touches no gate reference, so well-formedness is untouched. -/
theorem WFFrom_relabel (σ : Nat → Nat) : ∀ (off : Nat) (c : Circuit),
    WFFrom off c → WFFrom off (relabel σ c) := by
  intro off c
  induction c generalizing off with
  | nil => intro _; trivial
  | cons gd rest ih =>
    intro ⟨hl, hr, hrest⟩
    have hw : ∀ w : Wire, wireRefOk off w → wireRefOk off (relabelWire σ w) := by
      intro w hw; cases w with
      | inp m => trivial
      | const b => trivial
      | gate q => exact hw
    exact ⟨hw gd.lhs hl, hw gd.rhs hr, ih (off + 1) hrest⟩

/-- Gate kinds are untouched, so the nonlinear-gate count is too. -/
theorem Acount_relabel (σ : Nat → Nat) (c : Circuit) : Acount (relabel σ c) = Acount c := by
  unfold Acount
  induction c with
  | nil => rfl
  | cons gd rest ih =>
    show (List.filter _ (relabelGate σ gd :: relabel σ rest)).length
      = (List.filter _ (gd :: rest)).length
    cases hfn : gd.fn <;>
      simp [relabelGate, hfn, ih]

/-- **The reduction.**  If `f` is invariant under `σ` and `c` computes
    `f`, then `relabel σ c` computes `f` too -- same length, same `WF`,
    same nonlinear count.  Instantiate `σ` at a transposition to move a
    named pair of inputs onto `(0,1)`. -/
theorem relabel_computes (σ : Nat → Nat) (c : Circuit) (f : (Nat → Bool) → Bool)
    (hsym : ∀ x, f (fun m => x (σ m)) = f x)
    (hcomp : ∀ x, circuitOutput c x = f x) :
    ∀ x, circuitOutput (relabel σ c) x = f x := by
  intro x
  rw [circuitOutput_relabel, hcomp, hsym]
