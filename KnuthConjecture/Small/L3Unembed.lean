import KnuthConjecture.Charts.Size23by9B2

def unembedGate (gd : GateDef) : B2Gate :=
  ⟨evalGate gd.fn false false, evalGate gd.fn false true,
   evalGate gd.fn true false, evalGate gd.fn true true, gd.lhs, gd.rhs⟩

@[simp] theorem unembed_lhs (gd : GateDef) : (unembedGate gd).lhs = gd.lhs := rfl
@[simp] theorem unembed_rhs (gd : GateDef) : (unembedGate gd).rhs = gd.rhs := rfl

theorem tableEval_unembed (gd : GateDef) (u v : Bool) :
    tableEval (unembedGate gd).t00 (unembedGate gd).t01 (unembedGate gd).t10
      (unembedGate gd).t11 u v = evalGate gd.fn u v := by
  cases u <;> cases v <;> rfl

theorem runB2Aux_unembed (x : Nat → Bool) :
    ∀ (c : Circuit) (prior : List Bool),
      runB2Aux x prior (c.map unembedGate) = runCircuitAux x prior c
  | [], _ => rfl
  | gd :: rest, prior => by
      simp only [List.map_cons, runB2Aux, runCircuitAux, unembed_lhs, unembed_rhs,
        tableEval_unembed]
      exact congrArg _ (runB2Aux_unembed x rest _)

theorem B2WFFrom_unembed : ∀ (off : Nat) (c : Circuit), WFFrom off c →
    B2WFFrom off (c.map unembedGate)
  | _, [], _ => trivial
  | off, _ :: rest, ⟨hl, hr, hrest⟩ =>
      ⟨hl, hr, B2WFFrom_unembed (off + 1) rest hrest⟩

def unembed (c : Circuit) : B2Circuit :=
  ⟨c.map unembedGate, Wire.gate (c.length - 1)⟩

theorem unembed_length (c : Circuit) : (unembed c).gates.length = c.length :=
  List.length_map _

theorem unembed_wf (c : Circuit) (hne : 0 < c.length) (hwf : WFFrom 0 c) :
    (unembed c).WF := by
  refine ⟨B2WFFrom_unembed 0 c hwf, ?_⟩
  show wireRefOk (c.map unembedGate).length (Wire.gate (c.length - 1))
  rw [List.length_map]
  show c.length - 1 < c.length
  omega

private theorem length_pos_ne_nil {l : List Bool} {n : Nat}
    (hlen : l.length = n) (hpos : 0 < n) : l ≠ [] := by
  intro h; rw [h] at hlen; simp at hlen; omega

theorem unembed_output (c : Circuit) (hne : 0 < c.length) (x : Nat → Bool) :
    (unembed c).output x = circuitOutput c x := by
  have hlen : (runCircuitAux x [] c).length = c.length := runCircuitAux_length x [] c
  have hnil : runCircuitAux x [] c ≠ [] := length_pos_ne_nil hlen hne
  show getWire x (runB2Aux x [] (c.map unembedGate)) (Wire.gate (c.length - 1))
    = (runCircuitAux x [] c).getLastD false
  rw [runB2Aux_unembed, getLastD_eq_getD_last _ false hnil, hlen]
  rfl
