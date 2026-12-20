import KnuthConjecture.Foundations.GateElimination73
import KnuthConjecture.Foundations.GateEliminationRewire

/-- Symmetric counterpart of `evalGate_degenerate`, fixing the SECOND
    argument instead of the first — needed because a shared gate `P`
    found by `exists_shared_gate` might reference the shared variable
    on either slot, not necessarily the first. -/
theorem evalGate_degenerate_second (g : GateFn) (v : Bool) :
    (∃ b, ∀ x, evalGate g x v = b) ∨ (∃ s, ∀ x, evalGate g x v = xor x s) := by
  cases g with
  | xorLike a =>
    refine Or.inr ⟨xor v a, fun x => ?_⟩
    cases v <;> cases x <;> cases a <;> rfl
  | andLike a b c =>
    by_cases hv : v = b
    · refine Or.inl ⟨c, fun x => ?_⟩
      rw [hv]
      cases a <;> cases b <;> cases c <;> cases x <;> rfl
    · refine Or.inr ⟨xor a c, fun x => ?_⟩
      have hvb : v = !b := by cases v <;> cases b <;> simp_all
      rw [hvb]
      cases a <;> cases b <;> cases c <;> cases x <;> rfl

/-- `(l.take n).getD k d = l.getD k d` for `k` strictly inside the taken
    prefix. -/
theorem getD_take_eq (l : List Bool) (n k : Nat) (h : k < n) :
    (l.take n).getD k false = l.getD k false := by
  induction l generalizing n k with
  | nil => simp
  | cons a rest ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases k with
      | zero => simp
      | succ j => simpa using ih m j (by omega)

/-- `l1.take n = l1` when `l1 ++ l2` is taken exactly down to `l1`'s
    own length. -/
theorem take_append_of_length_eq (l1 l2 : List Bool) (n : Nat) (h : l1.length = n) :
    (l1 ++ l2).take n = l1 := by
  subst h
  induction l1 with
  | nil => simp
  | cons a rest ih => simp

/-- Peeling one more gate off a `take`: `c.take (n+1) = c.take n ++
    [c.get n]`. -/
theorem take_succ_eq_take_append_get (l : Circuit) (n : Nat) (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.get ⟨n, h⟩] := by
  induction l generalizing n with
  | nil => simp at h
  | cons a rest ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hm : m < rest.length := by simpa using h
      simp only [List.take_succ_cons, List.get_cons_succ]
      rw [ih m hm]; rfl

/-- Prefix consistency: the first `p` values of the FULL run of `c`
    equal the (full) run of just `c`'s first `p` gates. -/
theorem runCircuitAux_take (x : Nat → Bool) (c : Circuit) (p : Nat) (hp : p ≤ c.length) :
    (runCircuitAux x [] c).take p = runCircuitAux x [] (c.take p) := by
  have hsplit := runCircuitAux_split x [] c p hp
  have hlen : (runCircuitAux x [] (c.take p)).length = p := by
    rw [runCircuitAux_length]; simp; omega
  rw [hsplit, take_append_of_length_eq _ _ p hlen]

/-- Running a circuit `l` followed by one more gate `gd` (i.e. `l ++
    [gd]`) is the same as running `l`, then evaluating `gd` against
    the resulting full history. Structural fact about `runCircuitAux`,
    proved directly by induction (no library guesswork). -/
theorem runCircuitAux_snoc (x : Nat → Bool) (prior : List Bool) (l : Circuit) (gd : GateDef) :
    runCircuitAux x prior (l ++ [gd]) =
      runCircuitAux x prior l ++
        [evalGate gd.fn (getWire x (prior ++ runCircuitAux x prior l) gd.lhs)
                          (getWire x (prior ++ runCircuitAux x prior l) gd.rhs)] := by
  induction l generalizing prior with
  | nil => simp [runCircuitAux]
  | cons gd' rest ih =>
    simp only [List.cons_append, runCircuitAux]
    rw [ih (prior ++ [evalGate gd'.fn (getWire x prior gd'.lhs) (getWire x prior gd'.rhs)])]
    simp [List.append_assoc]

/-- **Self-value unfolding.** Gate `p`'s own entry in the FULL run
    equals its own `evalGate`, with its wires read against the FULL
    run itself — valid since (by `WFFrom`) a gate's wires only ever
    reference positions `< p`, where the full run and the length-`p`
    prefix `runCircuitAux x [] (c.take p)` agree (`runCircuitAux_take`).
    This bridges `evalGate_degenerate`/`_second`'s abstract fact to the
    concrete `(runCircuitAux x [] c).getD p false = ...` shape
    `elimination_step_weak` needs. -/
theorem runCircuitAux_getD_self (x : Nat → Bool) (c : Circuit) (hwf : WFFrom 0 c) (p : Nat)
    (hp : p < c.length) :
    (runCircuitAux x [] c).getD p false =
      evalGate (c.get ⟨p, hp⟩).fn
        (getWire x (runCircuitAux x [] c) (c.get ⟨p, hp⟩).lhs)
        (getWire x (runCircuitAux x [] c) (c.get ⟨p, hp⟩).rhs) := by
  have hVlen : (runCircuitAux x [] (c.take p)).length = p := by
    rw [runCircuitAux_length]; simp; omega
  have htake : c.take (p + 1) = c.take p ++ [c.get ⟨p, hp⟩] :=
    take_succ_eq_take_append_get c p hp
  have hVstep : runCircuitAux x [] (c.take (p + 1)) =
      runCircuitAux x [] (c.take p) ++
        [evalGate (c.get ⟨p, hp⟩).fn (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).lhs)
              (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).rhs)] := by
    rw [htake]
    simpa using runCircuitAux_snoc x [] (c.take p) (c.get ⟨p, hp⟩)
  have hfulltake : (runCircuitAux x [] c).take (p + 1) = runCircuitAux x [] (c.take (p + 1)) :=
    runCircuitAux_take x c (p + 1) (by omega)
  have hval : (runCircuitAux x [] c).getD p false =
      (runCircuitAux x [] (c.take (p + 1))).getD p false := by
    rw [← hfulltake, getD_take_eq _ _ _ (by omega)]
  have hget : (runCircuitAux x [] (c.take p) ++
      [evalGate (c.get ⟨p, hp⟩).fn (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).lhs)
            (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).rhs)]).getD p false =
      evalGate (c.get ⟨p, hp⟩).fn (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).lhs)
            (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).rhs) := by
    have h := getD_append_eq (runCircuitAux x [] (c.take p))
      (evalGate (c.get ⟨p, hp⟩).fn (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).lhs)
            (getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).rhs)) false
    rwa [hVlen] at h
  rw [hval, hVstep, hget]
  obtain ⟨hlok, hrok⟩ := WFFrom_get 0 c hwf p hp
  have hwire_lhs : getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).lhs =
      getWire x (runCircuitAux x [] c) (c.get ⟨p, hp⟩).lhs := by
    cases hw : (c.get ⟨p, hp⟩).lhs with
    | inp i => rfl
    | const b => rfl
    | gate k =>
      have hk : k < p := by rw [hw] at hlok; simpa [wireRefOk] using hlok
      simp only [getWire]
      rw [← runCircuitAux_take x c p ((by omega))]
      exact getD_take_eq (runCircuitAux x [] c) p k hk
  have hwire_rhs : getWire x (runCircuitAux x [] (c.take p)) (c.get ⟨p, hp⟩).rhs =
      getWire x (runCircuitAux x [] c) (c.get ⟨p, hp⟩).rhs := by
    cases hw : (c.get ⟨p, hp⟩).rhs with
    | inp i => rfl
    | const b => rfl
    | gate k =>
      have hk : k < p := by rw [hw] at hrok; simpa [wireRefOk] using hrok
      simp only [getWire]
      rw [← runCircuitAux_take x c p ((by omega))]
      exact getD_take_eq (runCircuitAux x [] c) p k hk
  rw [hwire_lhs, hwire_rhs]
