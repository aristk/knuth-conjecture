import KnuthConjecture.Charts.WeightedGENormalization
import KnuthConjecture.Foundations.GateEliminationFixInput

open ValidateWeightedGENormalization

/-- `getD` on a list, read at an index strictly inside the FIRST part of
    an append, is unaffected by whatever comes after -- the general
    (arbitrary-suffix) form of `GateEliminationSubstitution.lean`'s own
    `getD_append_lt` (stated there only for a singleton suffix). -/
theorem getD_append_left (l1 l2 : List Bool) (d : Bool) (i : Nat) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  induction l1 generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ j => simp only [List.cons_append, List.getD_cons_succ]; exact ih j (by simpa using h)

/-- **Main structural lemma.** Under well-formedness, a circuit's own
    computed value at position `p` equals `evalGate` applied to that
    gate's own `fn` and its two wires -- read from the FULL run
    `runCircuitAux x [] c`, not just the prefix computed so far. This is
    exactly the shape `evalGate_degenerate`'s conclusion needs to feed
    into, for an ARBITRARY position (every existing use of the
    rewire/subst machinery established this by hand, case by case, for
    one concrete small circuit at a time). -/
theorem runCircuitAux_getD_eq_evalGate (c : Circuit) (hwf : WF c) (x : Nat → Bool)
    (p : Nat) (hp : p < c.length) :
    (runCircuitAux x [] c).getD p false =
      evalGate (c.get ⟨p, hp⟩).fn
        (getWire x (runCircuitAux x [] c) (c.get ⟨p, hp⟩).lhs)
        (getWire x (runCircuitAux x [] c) (c.get ⟨p, hp⟩).rhs) := by
  have hsplit := runCircuitAux_split x [] c p (by omega)
  simp only [List.nil_append] at hsplit
  have hprlen : (runCircuitAux x [] (c.take p)).length = p := by
    rw [runCircuitAux_length, List.length_take]; omega
  have hdrop : c.drop p = c.get ⟨p, hp⟩ :: c.drop (p + 1) := List.drop_eq_getElem_cons hp
  rw [hdrop] at hsplit
  rw [show runCircuitAux x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩ :: c.drop (p + 1)) =
      evalGate (c.get ⟨p, hp⟩).fn
        (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).lhs)
        (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).rhs) ::
      runCircuitAux x
        (runCircuitAux x [] (c.take p) ++
          [evalGate (c.get ⟨p, hp⟩).fn
            (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).lhs)
            (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).rhs)])
        (c.drop (p + 1)) from rfl] at hsplit
  have hassoc : runCircuitAux x [] (c.take p) ++
      (evalGate (c.get ⟨p, hp⟩).fn
        (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).lhs)
        (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).rhs) ::
      runCircuitAux x
        (runCircuitAux x [] (c.take p) ++
          [evalGate (c.get ⟨p, hp⟩).fn
            (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).lhs)
            (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).rhs)])
        (c.drop (p + 1))) =
      (runCircuitAux x [] (c.take p) ++
        [evalGate (c.get ⟨p, hp⟩).fn
          (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).lhs)
          (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).rhs)]) ++
        runCircuitAux x
          (runCircuitAux x [] (c.take p) ++
            [evalGate (c.get ⟨p, hp⟩).fn
              (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).lhs)
              (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).rhs)])
          (c.drop (p + 1)) := by
    simp
  rw [hassoc] at hsplit
  have hval : (runCircuitAux x [] c).getD p false =
      evalGate (c.get ⟨p, hp⟩).fn
        (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).lhs)
        (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).rhs) := by
    rw [hsplit, getD_append_left _ _ _ p (by simp; omega)]
    have heq := getD_append_eq (runCircuitAux x [] (c.take p))
      (evalGate (c.get ⟨p, hp⟩).fn
        (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).lhs)
        (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).rhs)) false
    rwa [hprlen] at heq
  have hwfp := WFFrom_get 0 c hwf p hp
  simp only [Nat.zero_add] at hwfp
  have hwire : ∀ w : Wire, wireRefOk p w →
      getWire x (runCircuitAux x [] (c.take p)) w = getWire x (runCircuitAux x [] c) w := by
    intro w hw
    cases w with
    | inp i => rfl
    | const b => rfl
    | gate k =>
      have hkp : k < p := hw
      show (runCircuitAux x [] (c.take p)).getD k false = (runCircuitAux x [] c).getD k false
      rw [hsplit,
        getD_append_left _ _ _ k (by simp; omega),
        getD_append_left (runCircuitAux x [] (c.take p)) _ false k (by omega)]
  rw [hval, hwire (c.get ⟨p, hp⟩).lhs hwfp.1, hwire (c.get ⟨p, hp⟩).rhs hwfp.2]

theorem wireRefOk_fixInputWire (off : Nat) (i : Nat) (b : Bool) (w : Wire) (hw : wireRefOk off w) :
    wireRefOk off (fixInputWire i b w) := by
  cases w with
  | inp j => by_cases hj : j = i <;> simp [fixInputWire, hj, wireRefOk]
  | gate k => exact hw
  | const c => trivial

theorem referencesInput_of_wire (c : Circuit) (gd : GateDef) (hgd : gd ∈ c) (k : Nat)
    (h : gd.lhs = Wire.inp k ∨ gd.rhs = Wire.inp k) : referencesInput c k = true := by
  unfold referencesInput
  rw [List.any_eq_true]
  refine ⟨gd, hgd, ?_⟩
  rcases h with h | h <;> simp [h]

/-- If `z = Wire.inp k` ever fires, `c` must already (before rewiring)
    reference input `k` somewhere -- the one real hypothesis this
    development needs beyond mechanical porting, since rewiring (unlike
    substitution) can turn a `Wire.gate p` reference into a fresh
    `Wire.inp` occurrence. True in every intended use, where `z` is gate
    `p`'s own sibling wire (already present in `c`). -/
theorem referencesInput_rewireCircuit_imp (p : Nat) (z : Wire) (s : Bool) (c : Circuit)
    (hzinp : ∀ k, z = Wire.inp k → referencesInput c k = true) (k : Nat)
    (h : referencesInput (rewireCircuit p z s c) k = true) : referencesInput c k = true := by
  unfold referencesInput rewireCircuit at h
  rw [List.any_map, Function.comp_def, List.any_eq_true] at h
  obtain ⟨gd, hgd, hp⟩ := h
  simp only [Bool.or_eq_true, beq_iff_eq] at hp
  have hlhs : (rewireGate p z s gd).lhs = rewireWire p z gd.lhs := rfl
  have hrhs : (rewireGate p z s gd).rhs = rewireWire p z gd.rhs := rfl
  rw [hlhs] at hp
  rw [hrhs] at hp
  rcases hp with hl | hr
  · by_cases hgl : gd.lhs = Wire.gate p
    · rw [rewireWire_eq_of p z gd.lhs hgl] at hl; exact hzinp k hl
    · rw [rewireWire_eq_self p z gd.lhs hgl] at hl; exact referencesInput_of_wire c gd hgd k (Or.inl hl)
  · by_cases hgr : gd.rhs = Wire.gate p
    · rw [rewireWire_eq_of p z gd.rhs hgr] at hr; exact hzinp k hr
    · rw [rewireWire_eq_self p z gd.rhs hgr] at hr; exact referencesInput_of_wire c gd hgd k (Or.inr hr)
