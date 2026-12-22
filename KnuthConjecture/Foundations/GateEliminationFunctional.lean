import KnuthConjecture.Charts.FixInputDegenerate
import KnuthConjecture.Foundations.GateEliminationStep
import KnuthConjecture.Foundations.ModInSkn

theorem WFFrom_fixInput (off : Nat) (i : Nat) (b : Bool) (c : Circuit) (hwf : WFFrom off c) :
    WFFrom off (fixInput i b c) := by
  induction c generalizing off with
  | nil => trivial
  | cons gd rest ih =>
    obtain ⟨hl, hr, hrest⟩ := hwf
    have hwire : ∀ w : Wire, wireRefOk off w → wireRefOk off (fixInputWire i b w) := by
      intro w hw
      cases w with
      | inp j => by_cases hji : j = i <;> simp [fixInputWire, hji, wireRefOk]
      | gate k => exact hw
      | const c => trivial
    exact ⟨hwire gd.lhs hl, hwire gd.rhs hr, ih (off + 1) hrest⟩

theorem mu_fixInput (i : Nat) (b : Bool) (c : Circuit) : mu (fixInput i b c) = mu c := by
  unfold fixInput mu
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro gd _
  rfl

/-- `fixInput`'s result doesn't depend on coordinate `i` at all -- every
    `Wire.inp i` reference has been structurally replaced, so any two
    environments agreeing elsewhere give the same computation. -/
theorem fixInput_indep_of_i (i : Nat) (b : Bool) (c : Circuit) (x x' : Nat → Bool)
    (hagree : ∀ k, k ≠ i → x k = x' k) (prior : List Bool) :
    runCircuitAux x prior (fixInput i b c) = runCircuitAux x' prior (fixInput i b c) := by
  induction c generalizing prior with
  | nil => rfl
  | cons gd rest ih =>
    have hval : evalGate (fixInputGate i b gd).fn
        (getWire x prior (fixInputGate i b gd).lhs) (getWire x prior (fixInputGate i b gd).rhs) =
        evalGate (fixInputGate i b gd).fn
        (getWire x' prior (fixInputGate i b gd).lhs) (getWire x' prior (fixInputGate i b gd).rhs) := by
      have hw : ∀ w : Wire, getWire x prior (fixInputWire i b w) = getWire x' prior (fixInputWire i b w) := by
        intro w
        cases w with
        | inp j =>
          by_cases hji : j = i
          · simp only [fixInputWire, hji, ite_eq_left]; rfl
          · simp only [fixInputWire, hji]
            show x j = x' j
            exact hagree j hji
        | gate k => rfl
        | const c => rfl
      rw [show (fixInputGate i b gd).lhs = fixInputWire i b gd.lhs from rfl,
          show (fixInputGate i b gd).rhs = fixInputWire i b gd.rhs from rfl,
          hw gd.lhs, hw gd.rhs]
    show evalGate (fixInputGate i b gd).fn
        (getWire x prior (fixInputGate i b gd).lhs) (getWire x prior (fixInputGate i b gd).rhs) ::
      runCircuitAux x (prior ++ [evalGate (fixInputGate i b gd).fn
        (getWire x prior (fixInputGate i b gd).lhs) (getWire x prior (fixInputGate i b gd).rhs)])
        (fixInput i b rest) =
      evalGate (fixInputGate i b gd).fn
        (getWire x' prior (fixInputGate i b gd).lhs) (getWire x' prior (fixInputGate i b gd).rhs) ::
      runCircuitAux x' (prior ++ [evalGate (fixInputGate i b gd).fn
        (getWire x' prior (fixInputGate i b gd).lhs) (getWire x' prior (fixInputGate i b gd).rhs)])
        (fixInput i b rest)
    rw [hval]
    exact congrArg _ (ih _)

/-- **`fixInput` computes the restricted function, for EVERY `x`.**
    Combines `fixInput_indep_of_i` (the fixed circuit's value doesn't
    depend on coordinate `i` at all) with `fixInput_correct_top`
    (specialized at `upd x i b`, which trivially agrees with `b` at
    `i`), giving the honest "restriction" semantics `Skn`'s property 2
    needs (`upd`, reused from `ModInSkn.lean`) -- not just "correct when
    `x i` already happens to be `b`" like `fixInput_correct` alone. -/
theorem fixInput_correct_allX (i : Nat) (b : Bool) (c : Circuit) (x : Nat → Bool) :
    circuitOutput (fixInput i b c) x = circuitOutput c (upd x i b) := by
  unfold circuitOutput
  have h1 : runCircuitAux x [] (fixInput i b c) = runCircuitAux (upd x i b) [] (fixInput i b c) :=
    fixInput_indep_of_i i b c x (upd x i b) (fun k hk => by simp [upd, hk]) []
  have h2 : runCircuitAux (upd x i b) [] (fixInput i b c) = runCircuitAux (upd x i b) [] c :=
    (fixInput_correct_top i b (upd x i b) (by simp [upd]) c).symm
  rw [h1, h2]

/-- **All-x degeneracy.** Like `elimination_step_weak`'s `hdeg`
    disjunction, but the witness (`b`, or `z,s`) is chosen BEFORE the
    `∀x` -- so, unlike the single-x version, this is NOT satisfiable by
    a trivial per-point choice. -/
def DegenAllX (c : Circuit) (p : Nat) : Prop :=
  (∃ b, ∀ x, (runCircuitAux x [] c).getD p false = b) ∨
  (∃ z s, (∀ k, z = Wire.gate k → k ≤ p) ∧ z ≠ Wire.gate p ∧
    ∀ x, (runCircuitAux x [] c).getD p false = xor (getWire x (runCircuitAux x [] c) z) s)

/-- If gate `p` (in `c`, well-formed) references circuit input `v`
    directly on EITHER side, then after `fixInput v b c`, position `p`
    is `DegenAllX` -- purely structural: `fixInputWire` replaces
    `Wire.inp v` by `Wire.const b`, so the gate's own evaluation reduces
    via `evalGate_degenerate`/`_second`, uniformly for every `x`. -/
theorem fixInput_degenAllX (v : Nat) (b : Bool) (c : Circuit) (hwf : WFFrom 0 c)
    (p : Nat) (hp : p < c.length)
    (href : (c.get ⟨p, hp⟩).lhs = Wire.inp v ∨ (c.get ⟨p, hp⟩).rhs = Wire.inp v) :
    DegenAllX (fixInput v b c) p := by
  have hwf' : WFFrom 0 (fixInput v b c) := WFFrom_fixInput 0 v b c hwf
  have hp' : p < (fixInput v b c).length := by rw [fixInput_length]; exact hp
  have hget : (fixInput v b c).get ⟨p, hp'⟩ = fixInputGate v b (c.get ⟨p, hp⟩) := by
    simp [fixInput, List.getElem_map]
  have hself : ∀ x, (runCircuitAux x [] (fixInput v b c)).getD p false =
      evalGate ((fixInput v b c).get ⟨p, hp'⟩).fn
        (getWire x (runCircuitAux x [] (fixInput v b c)) ((fixInput v b c).get ⟨p, hp'⟩).lhs)
        (getWire x (runCircuitAux x [] (fixInput v b c)) ((fixInput v b c).get ⟨p, hp'⟩).rhs) :=
    fun x => runCircuitAux_getD_self x (fixInput v b c) hwf' p hp'
  have hfn : ((fixInput v b c).get ⟨p, hp'⟩).fn = (c.get ⟨p, hp⟩).fn := by
    rw [hget]; rfl
  rcases href with hlhs | hrhs
  · have hlhs' : ((fixInput v b c).get ⟨p, hp'⟩).lhs = Wire.const b := by
      rw [hget]; show fixInputWire v b (c.get ⟨p, hp⟩).lhs = Wire.const b
      rw [hlhs]; simp [fixInputWire]
    have hval : ∀ x, (runCircuitAux x [] (fixInput v b c)).getD p false =
        evalGate (c.get ⟨p, hp⟩).fn b
          (getWire x (runCircuitAux x [] (fixInput v b c)) ((fixInput v b c).get ⟨p, hp'⟩).rhs) := by
      intro x
      rw [hself x, hfn, hlhs']
      rfl
    rcases evalGate_degenerate (c.get ⟨p, hp⟩).fn b with ⟨b', hb'⟩ | ⟨s, hs⟩
    · exact Or.inl ⟨b', fun x => by rw [hval x, hb']⟩
    · have hrhs_eq : ((fixInput v b c).get ⟨p, hp'⟩).rhs = fixInputWire v b (c.get ⟨p, hp⟩).rhs := by
        rw [hget]; rfl
      refine Or.inr ⟨((fixInput v b c).get ⟨p, hp'⟩).rhs, s, ?_, ?_, fun x => by rw [hval x, hs]⟩
      · intro k hk
        rw [hrhs_eq] at hk
        have hr := (WFFrom_get 0 c hwf p hp).2
        cases hw : (c.get ⟨p, hp⟩).rhs with
        | gate j =>
          have hjp : j < p := by rw [hw] at hr; simpa [wireRefOk] using hr
          rw [hw] at hk
          simp only [fixInputWire] at hk
          injection hk with hjk
          omega
        | inp i => rw [hw] at hk; simp only [fixInputWire] at hk; split at hk <;> simp_all
        | const b' => rw [hw] at hk; simp [fixInputWire] at hk
      · intro hcontra
        rw [hrhs_eq] at hcontra
        have hr := (WFFrom_get 0 c hwf p hp).2
        cases hw : (c.get ⟨p, hp⟩).rhs with
        | gate j =>
          have hjp : j < p := by rw [hw] at hr; simpa [wireRefOk] using hr
          rw [hw] at hcontra
          simp only [fixInputWire] at hcontra
          injection hcontra with hjp'
          omega
        | inp i => rw [hw] at hcontra; simp only [fixInputWire] at hcontra; split at hcontra <;> simp_all
        | const b' => rw [hw] at hcontra; simp [fixInputWire] at hcontra
  · have hrhs' : ((fixInput v b c).get ⟨p, hp'⟩).rhs = Wire.const b := by
      rw [hget]; show fixInputWire v b (c.get ⟨p, hp⟩).rhs = Wire.const b
      rw [hrhs]; simp [fixInputWire]
    have hval : ∀ x, (runCircuitAux x [] (fixInput v b c)).getD p false =
        evalGate (c.get ⟨p, hp⟩).fn
          (getWire x (runCircuitAux x [] (fixInput v b c)) ((fixInput v b c).get ⟨p, hp'⟩).lhs) b := by
      intro x
      rw [hself x, hfn, hrhs']
      rfl
    rcases evalGate_degenerate_second (c.get ⟨p, hp⟩).fn b with ⟨b', hb'⟩ | ⟨s, hs⟩
    · exact Or.inl ⟨b', fun x => by rw [hval x, hb']⟩
    · have hlhs_eq : ((fixInput v b c).get ⟨p, hp'⟩).lhs = fixInputWire v b (c.get ⟨p, hp⟩).lhs := by
        rw [hget]; rfl
      refine Or.inr ⟨((fixInput v b c).get ⟨p, hp'⟩).lhs, s, ?_, ?_, fun x => by rw [hval x, hs]⟩
      · intro k hk
        rw [hlhs_eq] at hk
        have hl := (WFFrom_get 0 c hwf p hp).1
        cases hw : (c.get ⟨p, hp⟩).lhs with
        | gate j =>
          have hjp : j < p := by rw [hw] at hl; simpa [wireRefOk] using hl
          rw [hw] at hk
          simp only [fixInputWire] at hk
          injection hk with hjk
          omega
        | inp i => rw [hw] at hk; simp only [fixInputWire] at hk; split at hk <;> simp_all
        | const b' => rw [hw] at hk; simp [fixInputWire] at hk
      · intro hcontra
        rw [hlhs_eq] at hcontra
        have hl := (WFFrom_get 0 c hwf p hp).1
        cases hw : (c.get ⟨p, hp⟩).lhs with
        | gate j =>
          have hjp : j < p := by rw [hw] at hl; simpa [wireRefOk] using hl
          rw [hw] at hcontra
          simp only [fixInputWire] at hcontra
          injection hcontra with hjp'
          omega
        | inp i => rw [hw] at hcontra; simp only [fixInputWire] at hcontra; split at hcontra <;> simp_all
        | const b' => rw [hw] at hcontra; simp [fixInputWire] at hcontra

/-- All-x wrapper: thin adaptation of `GateEliminationRewire.lean`'s
    `eliminate_degenerate_full`, using `DegenAllX` instead of a per-x
    hdeg. The witness circuit `c'` is EXPLICIT (`substAndDeleteGate`/
    `rewireAndDeleteGate` applied once, not existentially re-derived per
    x), so the SAME `c'` works for every `x` -- the existing per-x
    correctness lemmas are simply instantiated once per x. -/
theorem eliminate_degenerate_full_allX (c : Circuit) (hwf : WFFrom 0 c) (p : Nat) (hp : p < c.length)
    (hdeg : DegenAllX c p) :
    ∃ c', WFFrom 0 c' ∧ mu c' + weight (c.get ⟨p, hp⟩).fn = mu c ∧
          (∀ x, runCircuitAux x [] c' = removeAt p (runCircuitAux x [] c)) ∧
          ∀ (q : Nat) (_hqp : q < p) (hq : q < c.length) (hq' : q < c'.length),
            c'.get ⟨q, hq'⟩ = c.get ⟨q, hq⟩ := by
  rcases hdeg with ⟨b, hb⟩ | ⟨z, s, hz, hzne, hval⟩
  · exact ⟨substAndDeleteGate p b c, WFFrom_substAndDeleteGate p b c hp hwf,
      mu_substAndDeleteGate p b c hp,
      fun x => substAndDeleteGate_correct p b x c hwf hp (hb x),
      fun q hqp hq hq' => get_lt_substAndDeleteGate p q b c hwf hqp hq hq'⟩
  · exact ⟨rewireAndDeleteGate p z s c, WFFrom_rewireAndDeleteGate p z s c hp hwf hz hzne,
      mu_rewireAndDeleteGate p z s c hp,
      fun x => rewireAndDeleteGate_correct p z s x c hwf hp hz hzne (hval x),
      fun q hqp hq hq' => get_lt_rewireAndDeleteGate p q z s c hwf hz hqp hq hq'⟩

/-- A `DegenAllX` fact about a position strictly before an
    already-eliminated `posQ` survives the elimination. -/
theorem DegenAllX_transport (c c1 : Circuit) (posQ posP : Nat) (hlt : posP < posQ)
    (hrun1 : ∀ x, runCircuitAux x [] c1 = removeAt posQ (runCircuitAux x [] c))
    (hdegP : DegenAllX c posP) : DegenAllX c1 posP := by
  rcases hdegP with ⟨b, hb⟩ | ⟨z, s, hz, hzne, hval⟩
  · exact Or.inl ⟨b, fun x => by
      rw [hrun1 x, removeAt_getD_lt (runCircuitAux x [] c) false posP posQ hlt]
      exact hb x⟩
  · refine Or.inr ⟨z, s, hz, hzne, fun x => ?_⟩
    rw [hrun1 x, removeAt_getD_lt (runCircuitAux x [] c) false posP posQ hlt]
    have hzstable : getWire x (removeAt posQ (runCircuitAux x [] c)) z
        = getWire x (runCircuitAux x [] c) z := by
      cases z with
      | inp i => rfl
      | const bz => rfl
      | gate k =>
        have hkposP : k ≤ posP := hz k rfl
        simp only [getWire]
        exact removeAt_getD_lt (runCircuitAux x [] c) false k posQ (by omega)
    rw [hzstable]
    exact hval x

theorem getLastD_cons_ne_nil {α : Type} (a : α) (l : List α) (d : α) (h : l ≠ []) :
    (a :: l).getLastD d = l.getLastD d := by
  cases l with
  | nil => exact absurd rfl h
  | cons b rest => simp [List.getLastD]

/-- Deleting a non-last element doesn't change `getLastD` -- exactly why
    the paper's argument needs "the degenerating gate is not the
    output" (from `S^k_n`'s non-constancy, see file header). -/
theorem removeAt_getLastD_eq_of_ne_last {α : Type} (l : List α) (d : α) (p : Nat)
    (hp : p + 1 < l.length) :
    (removeAt p l).getLastD d = l.getLastD d := by
  induction l generalizing p with
  | nil => simp at hp
  | cons a rest ih =>
    cases p with
    | zero =>
      cases rest with
      | nil => simp at hp
      | cons b rest' => simp only [removeAt]; rfl
    | succ q =>
      simp only [List.length_cons] at hp
      have hq : q + 1 < rest.length := by omega
      cases rest with
      | nil => simp at hq
      | cons b rest' =>
        simp only [List.length_cons] at hq
        have hqlt : q < (b :: rest').length := by simp only [List.length_cons]; omega
        have hrestne : removeAt q (b :: rest') ≠ ([] : List α) := by
          have hlen := removeAt_length q (b :: rest') hqlt
          intro hcontra
          rw [hcontra] at hlen
          simp only [List.length_nil, List.length_cons] at hlen
          omega
        simp only [removeAt]
        rw [getLastD_cons_ne_nil a (removeAt q (b :: rest')) d hrestne,
            getLastD_cons_ne_nil a (b :: rest') d (by simp)]
        exact ih q (by simp only [List.length_cons]; omega)

/-- **Cascade.** If `posQ` is `DegenAllX` via the CONSTANT branch (value
    `b` for every `x`), and `posR` (some other gate) reads `posQ`'s
    output on either side, then `posR` is ALSO `DegenAllX` -- same
    mechanism as `fixInput_degenAllX`, but reading `Q`'s established
    all-x constant directly off `c` (via `runCircuitAux_getD_self`)
    instead of a structurally-replaced input. `posR`'s existence (a real
    consumer of `Q`) is NOT derived here -- it is exactly the "gate `Q`
    is not the output, hence has a consumer" fact the paper gets from
    `S^k_n`'s non-constancy plus circuit optimality (no dead gates);
    left as a hypothesis for the caller to discharge. -/
theorem cascade_degenAllX (c : Circuit) (hwf : WFFrom 0 c)
    (posQ : Nat) (b : Bool)
    (hb : ∀ x, (runCircuitAux x [] c).getD posQ false = b)
    (posR : Nat) (hposR : posR < c.length)
    (href : (c.get ⟨posR, hposR⟩).lhs = Wire.gate posQ ∨ (c.get ⟨posR, hposR⟩).rhs = Wire.gate posQ) :
    DegenAllX c posR := by
  have hself : ∀ x, (runCircuitAux x [] c).getD posR false =
      evalGate (c.get ⟨posR, hposR⟩).fn
        (getWire x (runCircuitAux x [] c) (c.get ⟨posR, hposR⟩).lhs)
        (getWire x (runCircuitAux x [] c) (c.get ⟨posR, hposR⟩).rhs) :=
    fun x => runCircuitAux_getD_self x c hwf posR hposR
  rcases href with hlhs | hrhs
  · have hval : ∀ x, (runCircuitAux x [] c).getD posR false =
        evalGate (c.get ⟨posR, hposR⟩).fn b
          (getWire x (runCircuitAux x [] c) (c.get ⟨posR, hposR⟩).rhs) := by
      intro x
      rw [hself x]
      congr 2
      rw [hlhs]
      exact hb x
    rcases evalGate_degenerate (c.get ⟨posR, hposR⟩).fn b with ⟨b', hb'⟩ | ⟨s, hs⟩
    · exact Or.inl ⟨b', fun x => by rw [hval x, hb']⟩
    · refine Or.inr ⟨(c.get ⟨posR, hposR⟩).rhs, s, ?_, ?_, fun x => by rw [hval x, hs]⟩
      · intro k hk
        have hr := (WFFrom_get 0 c hwf posR hposR).2
        rw [hk] at hr
        have : k < posR := by simpa [wireRefOk] using hr
        omega
      · intro hcontra
        have hr := (WFFrom_get 0 c hwf posR hposR).2
        rw [hcontra] at hr
        simp only [wireRefOk] at hr
        omega
  · have hval : ∀ x, (runCircuitAux x [] c).getD posR false =
        evalGate (c.get ⟨posR, hposR⟩).fn
          (getWire x (runCircuitAux x [] c) (c.get ⟨posR, hposR⟩).lhs) b := by
      intro x
      rw [hself x]
      congr 2
      rw [hrhs]
      exact hb x
    rcases evalGate_degenerate_second (c.get ⟨posR, hposR⟩).fn b with ⟨b', hb'⟩ | ⟨s, hs⟩
    · exact Or.inl ⟨b', fun x => by rw [hval x, hb']⟩
    · refine Or.inr ⟨(c.get ⟨posR, hposR⟩).lhs, s, ?_, ?_, fun x => by rw [hval x, hs]⟩
      · intro k hk
        have hl := (WFFrom_get 0 c hwf posR hposR).1
        rw [hk] at hl
        have : k < posR := by simpa [wireRefOk] using hl
        omega
      · intro hcontra
        have hl := (WFFrom_get 0 c hwf posR hposR).1
        rw [hcontra] at hl
        simp only [wireRefOk] at hl
        omega

/-- `Q` being a consumer's LHS/RHS forces `posQ < posR` structurally
    (WF: a gate only reads strictly earlier positions). -/
theorem lt_of_refsGate (c : Circuit) (hwf : WFFrom 0 c) (posQ posR : Nat) (hposR : posR < c.length)
    (href : (c.get ⟨posR, hposR⟩).lhs = Wire.gate posQ ∨ (c.get ⟨posR, hposR⟩).rhs = Wire.gate posQ) :
    posQ < posR := by
  obtain ⟨hl, hr⟩ := WFFrom_get 0 c hwf posR hposR
  rcases href with h | h
  · rw [h] at hl; simpa [wireRefOk] using hl
  · rw [h] at hr; simpa [wireRefOk] using hr

/-- All-x elimination of a single position, additionally tracking the
    new circuit's length (needed to chain three consecutive steps). -/
theorem eliminate_step_allX (c : Circuit) (hwf : WFFrom 0 c) (p : Nat) (hp : p < c.length)
    (hdeg : DegenAllX c p) :
    ∃ c', WFFrom 0 c' ∧ mu c' + weight (c.get ⟨p, hp⟩).fn = mu c ∧
          (∀ x, runCircuitAux x [] c' = removeAt p (runCircuitAux x [] c)) ∧
          c'.length = c.length - 1 ∧
          ∀ (q : Nat) (_hqp : q < p) (hq : q < c.length) (hq' : q < c'.length),
            c'.get ⟨q, hq'⟩ = c.get ⟨q, hq⟩ := by
  obtain ⟨c', hwf', hmu', hrun', hcontent'⟩ := eliminate_degenerate_full_allX c hwf p hp hdeg
  refine ⟨c', hwf', hmu', hrun', ?_, hcontent'⟩
  have e1 : c'.length = (runCircuitAux (fun _ => false) [] c').length :=
    (runCircuitAux_length (fun _ => false) [] c').symm
  rw [hrun'] at e1
  have e2 : (removeAt p (runCircuitAux (fun _ => false) [] c)).length
      = (runCircuitAux (fun _ => false) [] c).length - 1 :=
    removeAt_length p (runCircuitAux (fun _ => false) [] c) (by rwa [runCircuitAux_length])
  rw [e2, runCircuitAux_length] at e1
  exact e1
