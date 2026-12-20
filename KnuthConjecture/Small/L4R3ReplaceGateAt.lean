import KnuthConjecture.Small.L4Parity

set_option autoImplicit false
namespace L4R3ReplaceGateAt

def replaceGateAt : Nat → GateDef → Circuit → Circuit
  | _, _, [] => []
  | 0, gd', _ :: rest => gd' :: rest
  | Nat.succ k, gd', gd :: rest =>
      gd :: replaceGateAt k gd' rest

theorem replaceGateAt_length
    (c : Circuit) (k : Nat) (gd' : GateDef) :
    (replaceGateAt k gd' c).length = c.length := by
  induction c generalizing k with
  | nil =>
      cases k <;> rfl
  | cons gd rest ih =>
      cases k with
      | zero =>
          rfl
      | succ k =>
          simp only [replaceGateAt, List.length_cons, ih]

theorem WFFrom_getD_local
    (off : Nat) (c : Circuit) (hwf : WFFrom off c)
    (k : Nat) (hk : k < c.length) :
    wireRefOk (off + k) (c.getD k GATE_DEFAULT).lhs ∧
    wireRefOk (off + k) (c.getD k GATE_DEFAULT).rhs := by
  induction c generalizing off k with
  | nil =>
      simp at hk
  | cons gd rest ih =>
      rcases hwf with ⟨hl, hr, hrest⟩
      cases k with
      | zero =>
          simpa using And.intro hl hr
      | succ k =>
          have hk' : k < rest.length :=
            Nat.lt_of_succ_lt_succ hk
          have h :=
            ih (off := off + 1) (k := k) hrest hk'
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem WFFrom_replaceGateAt
    (off : Nat) (c : Circuit) (hwf : WFFrom off c)
    (k : Nat) (gd' : GateDef)
    (hl : wireRefOk (off + k) gd'.lhs)
    (hr : wireRefOk (off + k) gd'.rhs) :
    WFFrom off (replaceGateAt k gd' c) := by
  induction c generalizing off k with
  | nil =>
      cases k <;> trivial
  | cons gd rest ih =>
      rcases hwf with ⟨hgdL, hgdR, hrest⟩
      cases k with
      | zero =>
          simp only [Nat.add_zero] at hl hr
          exact ⟨hl, hr, hrest⟩
      | succ k =>
          have hl' : wireRefOk ((off + 1) + k) gd'.lhs := by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl
          have hr' : wireRefOk ((off + 1) + k) gd'.rhs := by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr
          exact
            ⟨hgdL, hgdR,
              ih (off := off + 1) (k := k) hrest hl' hr'⟩

/-- Convenience specialization at `off = 0` (the whole-circuit case every
    caller in this thread actually uses), stated with `wireRefOk k`
    directly instead of `wireRefOk (0 + k)` -- avoids a syntactic
    `0 + k`-vs-`k` mismatch at call sites. -/
theorem WF_replaceGateAt
    (c : Circuit) (hwf : WFFrom 0 c)
    (k : Nat) (gd' : GateDef)
    (hl : wireRefOk k gd'.lhs)
    (hr : wireRefOk k gd'.rhs) :
    WFFrom 0 (replaceGateAt k gd' c) :=
  WFFrom_replaceGateAt 0 c hwf k gd' (by simpa using hl) (by simpa using hr)

theorem list_getD_append_left_of_lt
    {α : Type}
    (xs : List α) (ys : List α) (i : Nat) (d : α)
    (h : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  induction xs generalizing i with
  | nil =>
      simp at h
  | cons a xs ih =>
      cases i with
      | zero =>
          rfl
      | succ i =>
          apply ih
          exact Nat.lt_of_succ_lt_succ h

theorem getWire_append_of_refOk
    (x : Nat → Bool) (prior tail : List Bool)
    (w : Wire) (h : wireRefOk prior.length w) :
    getWire x (prior ++ tail) w = getWire x prior w := by
  cases w with
  | inp i =>
      rfl
  | const b =>
      rfl
  | gate j =>
      exact
        list_getD_append_left_of_lt
          prior tail j false h

def computedWireFrom
    (x : Nat → Bool)
    (prior : List Bool)
    (c : Circuit)
    (w : Wire) : Bool :=
  getWire x (prior ++ runCircuitAux x prior c) w

def ReplacementCorrectFrom
    (x : Nat → Bool) :
    List Bool → Circuit → Nat → GateDef → Prop
  | _, [], _, _ => False
  | prior, gd :: _, 0, gd' =>
      evalGate gd'.fn
          (getWire x prior gd'.lhs)
          (getWire x prior gd'.rhs) =
        evalGate gd.fn
          (getWire x prior gd.lhs)
          (getWire x prior gd.rhs)
  | prior, gd :: rest, Nat.succ k, gd' =>
      let v :=
        evalGate gd.fn
          (getWire x prior gd.lhs)
          (getWire x prior gd.rhs)
      ReplacementCorrectFrom x
        (prior ++ [v]) rest k gd'

theorem runCircuitAux_replaceGateAt
    (x : Nat → Bool) :
    ∀ (prior : List Bool) (c : Circuit)
      (k : Nat) (gd' : GateDef),
      ReplacementCorrectFrom x prior c k gd' →
      runCircuitAux x prior (replaceGateAt k gd' c) =
        runCircuitAux x prior c := by
  intro prior c
  induction c generalizing prior with
  | nil =>
      intro k gd' h
      cases h
  | cons gd rest ih =>
      intro k gd' h
      cases k with
      | zero =>
          change
            evalGate gd'.fn
                (getWire x prior gd'.lhs)
                (getWire x prior gd'.rhs) ::
              runCircuitAux x
                (prior ++
                  [evalGate gd'.fn
                    (getWire x prior gd'.lhs)
                    (getWire x prior gd'.rhs)])
                rest =
            evalGate gd.fn
                (getWire x prior gd.lhs)
                (getWire x prior gd.rhs) ::
              runCircuitAux x
                (prior ++
                  [evalGate gd.fn
                    (getWire x prior gd.lhs)
                    (getWire x prior gd.rhs)])
                rest
          rw [h]
      | succ k =>
          let v :=
            evalGate gd.fn
              (getWire x prior gd.lhs)
              (getWire x prior gd.rhs)
          have htail :
              runCircuitAux x (prior ++ [v])
                  (replaceGateAt k gd' rest) =
                runCircuitAux x (prior ++ [v]) rest :=
            ih (prior := prior ++ [v])
              (k := k) (gd' := gd') h
          simpa [replaceGateAt, runCircuitAux, v] using
            congrArg (fun ys => v :: ys) htail

theorem replacementCorrectFrom_of_computed
    (x : Nat → Bool) :
    ∀ (prior : List Bool) (c : Circuit)
      (_hwf : WFFrom prior.length c)
      (k : Nat) (_hk : k < c.length)
      (gd' : GateDef)
      (_hnewL : wireRefOk (prior.length + k) gd'.lhs)
      (_hnewR : wireRefOk (prior.length + k) gd'.rhs),
      (evalGate gd'.fn
          (computedWireFrom x prior c gd'.lhs)
          (computedWireFrom x prior c gd'.rhs) =
        evalGate (c.getD k GATE_DEFAULT).fn
          (computedWireFrom x prior c
            (c.getD k GATE_DEFAULT).lhs)
          (computedWireFrom x prior c
            (c.getD k GATE_DEFAULT).rhs)) →
      ReplacementCorrectFrom x prior c k gd' := by
  intro prior c
  induction c generalizing prior with
  | nil =>
      intro hwf k hk gd' hnewL hnewR hlocal
      simp at hk
  | cons gd rest ih =>
      intro hwf k hk gd' hnewL hnewR hlocal
      rcases hwf with ⟨hgdL, hgdR, hrest⟩
      cases k with
      | zero =>
          change
            evalGate gd'.fn
                (getWire x prior gd'.lhs)
                (getWire x prior gd'.rhs) =
              evalGate gd.fn
                (getWire x prior gd.lhs)
                (getWire x prior gd.rhs)
          have hnewL0 : wireRefOk prior.length gd'.lhs := by
            simpa using hnewL
          have hnewR0 : wireRefOk prior.length gd'.rhs := by
            simpa using hnewR
          simpa [computedWireFrom,
            getWire_append_of_refOk x prior
              (runCircuitAux x prior (gd :: rest))
              gd'.lhs hnewL0,
            getWire_append_of_refOk x prior
              (runCircuitAux x prior (gd :: rest))
              gd'.rhs hnewR0,
            getWire_append_of_refOk x prior
              (runCircuitAux x prior (gd :: rest))
              gd.lhs hgdL,
            getWire_append_of_refOk x prior
              (runCircuitAux x prior (gd :: rest))
              gd.rhs hgdR] using hlocal
      | succ k =>
          have hk' : k < rest.length :=
            Nat.lt_of_succ_lt_succ hk
          let v :=
            evalGate gd.fn
              (getWire x prior gd.lhs)
              (getWire x prior gd.rhs)
          have hrest' :
              WFFrom (prior ++ [v]).length rest := by
            simpa [v] using hrest
          have hnewL' :
              wireRefOk ((prior ++ [v]).length + k) gd'.lhs := by
            simpa [v, Nat.add_assoc, Nat.add_comm,
              Nat.add_left_comm] using hnewL
          have hnewR' :
              wireRefOk ((prior ++ [v]).length + k) gd'.rhs := by
            simpa [v, Nat.add_assoc, Nat.add_comm,
              Nat.add_left_comm] using hnewR
          apply
            ih (prior := prior ++ [v])
              hrest' k hk' gd' hnewL' hnewR'
          simpa [computedWireFrom, runCircuitAux, v,
            List.append_assoc] using hlocal

theorem circuitOutput_replaceGateAt
    (c : Circuit) (hwf : WFFrom 0 c)
    (k : Nat) (hk : k < c.length)
    (gd' : GateDef)
    (hnewL : wireRefOk k gd'.lhs)
    (hnewR : wireRefOk k gd'.rhs)
    (hlocal :
      ∀ x : Nat → Bool,
        evalGate gd'.fn
            (computedWireFrom x [] c gd'.lhs)
            (computedWireFrom x [] c gd'.rhs) =
          evalGate (c.getD k GATE_DEFAULT).fn
            (computedWireFrom x [] c
              (c.getD k GATE_DEFAULT).lhs)
            (computedWireFrom x [] c
              (c.getD k GATE_DEFAULT).rhs)) :
    ∀ x : Nat → Bool,
      circuitOutput (replaceGateAt k gd' c) x =
        circuitOutput c x := by
  intro x
  have hcorrect :
      ReplacementCorrectFrom x [] c k gd' :=
    replacementCorrectFrom_of_computed x [] c hwf
      k hk gd' (by simpa using hnewL)
      (by simpa using hnewR) (hlocal x)
  have heq :=
    runCircuitAux_replaceGateAt x [] c k gd' hcorrect
  unfold circuitOutput
  rw [heq]

theorem runCircuitAux_getD_local
    (x : Nat → Bool) (prior : List Bool)
    (c : Circuit) (hwf : WFFrom prior.length c)
    {p : Nat} (hp : p < c.length) :
    (runCircuitAux x prior c).getD p false =
      let gd := c.getD p GATE_DEFAULT
      evalGate gd.fn
        (computedWireFrom x prior c gd.lhs)
        (computedWireFrom x prior c gd.rhs) := by
  induction c generalizing prior p with
  | nil =>
      simp at hp
  | cons gd rest ih =>
      rcases hwf with ⟨hl, hr, hrest⟩
      let v :=
        evalGate gd.fn
          (getWire x prior gd.lhs)
          (getWire x prior gd.rhs)
      cases p with
      | zero =>
          change
            v =
              evalGate gd.fn
                (computedWireFrom x prior (gd :: rest) gd.lhs)
                (computedWireFrom x prior (gd :: rest) gd.rhs)
          unfold computedWireFrom
          rw [getWire_append_of_refOk
                x prior
                (runCircuitAux x prior (gd :: rest))
                gd.lhs hl]
          rw [getWire_append_of_refOk
                x prior
                (runCircuitAux x prior (gd :: rest))
                gd.rhs hr]
      | succ p =>
          have hp' : p < rest.length :=
            Nat.lt_of_succ_lt_succ hp
          have hrest' :
              WFFrom (prior ++ [v]).length rest := by
            simpa [v] using hrest
          have hih :=
            ih (prior := prior ++ [v])
              hrest' hp'
          simpa [runCircuitAux, computedWireFrom, v,
            List.append_assoc] using hih

theorem computedWireFrom_gate_eval
    (c : Circuit) (hwf : WFFrom 0 c)
    (x : Nat → Bool) {p : Nat} (hp : p < c.length) :
    computedWireFrom x [] c (.gate p) =
      evalGate
        (c.getD p GATE_DEFAULT).fn
        (computedWireFrom x [] c
          (c.getD p GATE_DEFAULT).lhs)
        (computedWireFrom x [] c
          (c.getD p GATE_DEFAULT).rhs) := by
  exact runCircuitAux_getD_local x [] c hwf hp

/--
Replacing one in-range `andLike` gate by an `xorLike` gate decreases the
project's nonlinear-gate count by exactly one.
-/
theorem Acount_replaceGateAt_and_to_xor
    (c : Circuit) (k : Nat) (hk : k < c.length)
    (gd' : GateDef)
    {a b cc t : Bool}
    (hold :
      (c.getD k GATE_DEFAULT).fn =
        GateFn.andLike a b cc)
    (hnew : gd'.fn = GateFn.xorLike t) :
    Acount (replaceGateAt k gd' c) + 1 = Acount c := by
  induction c generalizing k with
  | nil =>
      simp at hk
  | cons gd rest ih =>
      cases k with
      | zero =>
          have hgd : gd.fn = GateFn.andLike a b cc := by
            simpa using hold
          have hcons_new :
              replaceGateAt 0 gd' (gd :: rest) = gd' :: rest := rfl
          rw [hcons_new]
          unfold Acount
          simp only [List.filter_cons, hgd, hnew]
          simp

      | succ k =>
          have hk' : k < rest.length :=
            Nat.lt_of_succ_lt_succ hk
          have hold' :
              (rest.getD k GATE_DEFAULT).fn =
                GateFn.andLike a b cc := by
            simpa using hold
          have hih :=
            ih (k := k) hk' hold'
          have hcons_succ :
              replaceGateAt (Nat.succ k) gd' (gd :: rest) =
                gd :: replaceGateAt k gd' rest := rfl
          rw [hcons_succ]
          unfold Acount
          simp only [List.filter_cons]
          unfold Acount at hih
          cases hgdfn : gd.fn with
          | xorLike _ => simp [hgdfn] at *; omega
          | andLike _ _ _ => simp [hgdfn] at *; omega

end L4R3ReplaceGateAt
