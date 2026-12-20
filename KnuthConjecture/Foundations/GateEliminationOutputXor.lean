import KnuthConjecture.Foundations.GateEliminationDegreeBound

/-- Absorb "and then XOR the result with `t`" into a `GateFn`. Every
    `B_2` function is closed under output negation, so this always
    exists and never changes the gate's `weight`. -/
def biasFn (t : Bool) : GateFn → GateFn
  | .xorLike a => .xorLike (xor a t)
  | .andLike a b c => .andLike a b (xor c t)

theorem evalGate_biasFn (t : Bool) (g : GateFn) (u y : Bool) :
    evalGate (biasFn t g) u y = xor (evalGate g u y) t := by
  cases g with
  | xorLike a => cases a <;> cases t <;> cases u <;> cases y <;> rfl
  | andLike a b c => cases a <;> cases b <;> cases c <;> cases t <;> cases u <;> cases y <;> rfl

/-- The gate `G` with its output XOR-ed by `t`; same wires, same weight. -/
def biasGate (t : Bool) (G : GateDef) : GateDef :=
  { fn := biasFn t G.fn, lhs := G.lhs, rhs := G.rhs }

/-- **Re-pointing the output at gate `m`.** Keep `c`'s first `m` gates,
    then gate `m` itself with the bias `t` folded in -- and drop
    everything after it. -/
def truncBias (m : Nat) (t : Bool) (G : GateDef) (c : Circuit) : Circuit :=
  c.take m ++ [biasGate t G]

theorem WFFrom_take : ∀ (off m : Nat) (c : Circuit), WFFrom off c → WFFrom off (c.take m)
  | _, 0, _, _ => by simp [WFFrom]
  | off, m + 1, [], _ => by simp [WFFrom]
  | off, m + 1, gd :: rest, hwf => by
    obtain ⟨hl, hr, hrest⟩ := hwf
    exact ⟨hl, hr, WFFrom_take (off + 1) m rest hrest⟩

theorem WFFrom_append_singleton : ∀ (off : Nat) (c : Circuit) (G : GateDef), WFFrom off c →
    wireRefOk (off + c.length) G.lhs → wireRefOk (off + c.length) G.rhs →
    WFFrom off (c ++ [G])
  | off, [], G, _, hl, hr => by
    refine ⟨?_, ?_, trivial⟩
    · simpa using hl
    · simpa using hr
  | off, gd :: rest, G, hwf, hl, hr => by
    obtain ⟨h1, h2, hrest⟩ := hwf
    refine ⟨h1, h2, WFFrom_append_singleton (off + 1) rest G hrest ?_ ?_⟩
    · have : off + 1 + rest.length = off + (gd :: rest).length := by simp; omega
      rw [this]; exact hl
    · have : off + 1 + rest.length = off + (gd :: rest).length := by simp; omega
      rw [this]; exact hr

/-- A wire that only reads positions `< m` reads the same value from the
    length-`m` prefix of the run as from the full run. -/
theorem getWire_take_eq (x : Nat → Bool) (R : List Bool) (w : Wire) (m : Nat)
    (h : wireRefOk m w) : getWire x (R.take m) w = getWire x R w := by
  cases hw : w with
  | inp i => rfl
  | const b => rfl
  | gate j =>
    have hjm : j < m := by rw [hw] at h; simpa [wireRefOk] using h
    show (R.take m).getD j false = R.getD j false
    exact getD_take_eq R m j hjm

theorem truncBias_length (m : Nat) (t : Bool) (G : GateDef) (c : Circuit) (hm : m ≤ c.length) :
    (truncBias m t G c).length = m + 1 := by
  unfold truncBias
  simp [Nat.min_eq_left hm]

theorem WFFrom_truncBias (c : Circuit) (hwf : WFFrom 0 c) (m : Nat) (hm : m < c.length)
    (t : Bool) : WFFrom 0 (truncBias m t (c.get ⟨m, hm⟩) c) := by
  obtain ⟨hl, hr⟩ := WFFrom_get 0 c hwf m hm
  have hlen : (c.take m).length = m := by simp; omega
  refine WFFrom_append_singleton 0 (c.take m) (biasGate t (c.get ⟨m, hm⟩))
    (WFFrom_take 0 m c hwf) ?_ ?_
  · rw [Nat.zero_add, hlen]
    show wireRefOk m (c.get ⟨m, hm⟩).lhs
    simpa using hl
  · rw [Nat.zero_add, hlen]
    show wireRefOk m (c.get ⟨m, hm⟩).rhs
    simpa using hr

/-- **The run of the truncated circuit**: the untouched length-`m`
    prefix, followed by the single biased value of gate `m`. -/
theorem runCircuitAux_truncBias (x : Nat → Bool) (c : Circuit) (hwf : WFFrom 0 c)
    (m : Nat) (hm : m < c.length) (t : Bool) :
    runCircuitAux x [] (truncBias m t (c.get ⟨m, hm⟩) c) =
      (runCircuitAux x [] c).take m ++
        [xor ((runCircuitAux x [] c).getD m false) t] := by
  obtain ⟨hl, hr⟩ := WFFrom_get 0 c hwf m hm
  unfold truncBias
  rw [runCircuitAux_snoc x [] (c.take m) (biasGate t (c.get ⟨m, hm⟩))]
  rw [← runCircuitAux_take x c m (by omega)]
  congr 1
  show [evalGate (biasFn t (c.get ⟨m, hm⟩).fn)
      (getWire x ([] ++ (runCircuitAux x [] c).take m) (c.get ⟨m, hm⟩).lhs)
      (getWire x ([] ++ (runCircuitAux x [] c).take m) (c.get ⟨m, hm⟩).rhs)] = _
  rw [List.nil_append, evalGate_biasFn,
    getWire_take_eq x (runCircuitAux x [] c) _ m (by simpa using hl),
    getWire_take_eq x (runCircuitAux x [] c) _ m (by simpa using hr),
    ← runCircuitAux_getD_self x c hwf m hm]

theorem circuitOutput_truncBias (x : Nat → Bool) (c : Circuit) (hwf : WFFrom 0 c)
    (m : Nat) (hm : m < c.length) (t : Bool) :
    circuitOutput (truncBias m t (c.get ⟨m, hm⟩) c) x =
      xor ((runCircuitAux x [] c).getD m false) t := by
  unfold circuitOutput
  rw [runCircuitAux_truncBias x c hwf m hm t]
  have hlen : ((runCircuitAux x [] c).take m).length = m := by
    rw [List.length_take, runCircuitAux_length]; omega
  have hne : (runCircuitAux x [] c).take m ++ [xor ((runCircuitAux x [] c).getD m false) t] ≠ [] := by
    intro h; simp at h
  rw [getLastD_eq_getD_last _ _ hne]
  simp only [List.length_append, List.length_cons, List.length_nil, hlen]
  rw [show m + (0 + 1) - 1 = ((runCircuitAux x [] c).take m).length from by rw [hlen]; omega]
  exact getD_append_eq _ _ _
