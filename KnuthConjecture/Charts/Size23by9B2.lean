import KnuthConjecture.Foundations.BooleanRing
import KnuthConjecture.Charts.AffineChartCase5cInternal

open ValidateWeightedGENormalization
set_option autoImplicit false

/-- A fan-in-two gate with an arbitrary truth table: `tXY` is its value
    at `(lhs, rhs) = (X, Y)`. -/
structure B2Gate where
  t00 : Bool
  t01 : Bool
  t10 : Bool
  t11 : Bool
  lhs : Wire
  rhs : Wire

def tableEval (t00 t01 t10 t11 u v : Bool) : Bool :=
  if u then (if v then t11 else t10) else (if v then t01 else t00)

/-- A circuit over `B_2`: gates in topological order and a designated
    output wire (a gate, an input, or a constant). -/
structure B2Circuit where
  gates : List B2Gate
  out : Wire

def runB2Aux (x : Nat → Bool) : List Bool → List B2Gate → List Bool
  | _, [] => []
  | prior, g :: rest =>
      let v := tableEval g.t00 g.t01 g.t10 g.t11 (getWire x prior g.lhs)
        (getWire x prior g.rhs)
      v :: runB2Aux x (prior ++ [v]) rest

def B2Circuit.output (C : B2Circuit) (x : Nat → Bool) : Bool :=
  getWire x (runB2Aux x [] C.gates) C.out

def B2WFFrom (off : Nat) : List B2Gate → Prop
  | [] => True
  | g :: rest => wireRefOk off g.lhs ∧ wireRefOk off g.rhs ∧ B2WFFrom (off + 1) rest

/-- Every gate reads only earlier gates, and the output reads an existing
    gate. -/
def B2Circuit.WF (C : B2Circuit) : Prop :=
  B2WFFrom 0 C.gates ∧ wireRefOk C.gates.length C.out

/-- The gate function of a table, from its algebraic normal form
    `a0 + a1 x + a2 y + a12 x y`. -/
def tableFn (t00 t01 t10 t11 : Bool) : GateFn :=
  if xor (xor t00 t01) (xor t10 t11) then
    GateFn.andLike (xor t00 t01) (xor t00 t10)
      (xor t00 (xor t00 t10 && xor t00 t01))
  else
    GateFn.xorLike t00

/-- Whether the embedded gate still reads its left operand. -/
def tableUsesLhs (t00 t01 t10 t11 : Bool) : Bool :=
  xor (xor t00 t01) (xor t10 t11) || xor t00 t10

/-- Whether the embedded gate still reads its right operand. -/
def tableUsesRhs (t00 t01 t10 t11 : Bool) : Bool :=
  xor (xor t00 t01) (xor t10 t11) || xor t00 t01

def keepWire (keep : Bool) (w : Wire) : Wire :=
  if keep then w else Wire.const false

def embedGate (g : B2Gate) : GateDef :=
  ⟨tableFn g.t00 g.t01 g.t10 g.t11,
    keepWire (tableUsesLhs g.t00 g.t01 g.t10 g.t11) g.lhs,
    keepWire (tableUsesRhs g.t00 g.t01 g.t10 g.t11) g.rhs⟩

theorem getWire_keepWire (x : Nat → Bool) (prior : List Bool) (keep : Bool)
    (w : Wire) : getWire x prior (keepWire keep w) = (keep && getWire x prior w) := by
  cases keep <;> rfl

private theorem mux (s a b : Bool) : (if s then b else a) = xor a (s && xor a b) := by
  cases s <;> simp

/-- Two successive choices give the multilinear polynomial of the gate. -/
theorem tableEval_anf (a b c d x y : Bool) :
    tableEval a b c d x y =
      xor a (xor (xor a c && x) (xor (xor a b && y) (xor (xor a b) (xor c d) && x && y))) := by
  simp only [tableEval,mux]
  bool_ring

/-- A nonzero mixed coefficient gives an AND with phases. Otherwise
only the nonzero linear terms are read. -/
theorem evalGate_tableFn (t00 t01 t10 t11 u v : Bool) :
    evalGate (tableFn t00 t01 t10 t11) (tableUsesLhs t00 t01 t10 t11 && u)
        (tableUsesRhs t00 t01 t10 t11 && v) =
      tableEval t00 t01 t10 t11 u v := by
  rw [tableEval_anf]
  unfold tableFn tableUsesLhs tableUsesRhs
  cases h : xor (xor t00 t01) (xor t10 t11)
  · simp only [Bool.false_eq_true,ite_false,Bool.false_or,evalGate]
    bool_ring
  · simp only [ite_true,Bool.true_or,evalGate]
    bool_ring

theorem runCircuitAux_embed (x : Nat → Bool) :
    ∀ (prior : List Bool) (gs : List B2Gate),
      runCircuitAux x prior (gs.map embedGate) = runB2Aux x prior gs := by
  intro prior gs
  induction gs generalizing prior with
  | nil => rfl
  | cons g rest ih =>
      have hv : evalGate (embedGate g).fn (getWire x prior (embedGate g).lhs)
            (getWire x prior (embedGate g).rhs) =
          tableEval g.t00 g.t01 g.t10 g.t11 (getWire x prior g.lhs)
            (getWire x prior g.rhs) := by
        show evalGate (tableFn g.t00 g.t01 g.t10 g.t11)
            (getWire x prior (keepWire (tableUsesLhs g.t00 g.t01 g.t10 g.t11) g.lhs))
            (getWire x prior (keepWire (tableUsesRhs g.t00 g.t01 g.t10 g.t11) g.rhs)) = _
        rw [getWire_keepWire, getWire_keepWire, evalGate_tableFn]
      show evalGate (embedGate g).fn (getWire x prior (embedGate g).lhs)
            (getWire x prior (embedGate g).rhs) ::
          runCircuitAux x (prior ++ [evalGate (embedGate g).fn
            (getWire x prior (embedGate g).lhs)
            (getWire x prior (embedGate g).rhs)]) (rest.map embedGate) =
        tableEval g.t00 g.t01 g.t10 g.t11 (getWire x prior g.lhs)
            (getWire x prior g.rhs) ::
          runB2Aux x (prior ++ [tableEval g.t00 g.t01 g.t10 g.t11
            (getWire x prior g.lhs) (getWire x prior g.rhs)]) rest
      rw [hv]
      exact congrArg _ (ih _)

theorem WFFrom_embed :
    ∀ (off : Nat) (gs : List B2Gate), B2WFFrom off gs → WFFrom off (gs.map embedGate)
  | _, [], _ => trivial
  | off, g :: rest, ⟨hl, hr, hrest⟩ => by
      have hkeep : ∀ (keep : Bool) (w : Wire), wireRefOk off w →
          wireRefOk off (keepWire keep w) := by
        intro keep w hw
        cases keep
        · trivial
        · exact hw
      exact ⟨hkeep _ _ hl, hkeep _ _ hr, WFFrom_embed (off + 1) rest hrest⟩

theorem runB2Aux_take (x : Nat → Bool) :
    ∀ (k : Nat) (prior : List Bool) (gs : List B2Gate),
      runB2Aux x prior (gs.take k) = (runB2Aux x prior gs).take k
  | 0, _, _ => by simp [runB2Aux]
  | _ + 1, _, [] => rfl
  | k + 1, prior, g :: rest => by
      simp only [List.take_succ_cons, runB2Aux]
      exact congrArg _ (runB2Aux_take x k _ rest)

theorem runB2Aux_length (x : Nat → Bool) :
    ∀ (prior : List Bool) (gs : List B2Gate), (runB2Aux x prior gs).length = gs.length
  | _, [] => rfl
  | prior, _ :: rest => by
      simp only [runB2Aux, List.length_cons]
      rw [runB2Aux_length x _ rest]

theorem B2WFFrom_take :
    ∀ (k off : Nat) (gs : List B2Gate), B2WFFrom off gs → B2WFFrom off (gs.take k)
  | 0, _, _, _ => by simp [B2WFFrom]
  | _ + 1, _, [], _ => trivial
  | k + 1, off, _ :: rest, ⟨hl, hr, hrest⟩ =>
      ⟨hl, hr, B2WFFrom_take k (off + 1) rest hrest⟩

theorem getLastD_take_succ (l : List Bool) (j : Nat) (hj : j < l.length) :
    (l.take (j + 1)).getLastD false = l.getD j false := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.length_take,
    Nat.min_eq_left (by omega), Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega),
    List.getD_eq_getElem?_getD]
