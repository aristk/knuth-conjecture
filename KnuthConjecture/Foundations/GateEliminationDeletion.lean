import KnuthConjecture.Foundations.GateEliminationBasic

/-- Remove the element at (relative) index `i` from a list. -/
def removeAt {α : Type} (i : Nat) : List α → List α
  | []        => []
  | a :: rest =>
      match i with
      | 0     => rest
      | n + 1 => a :: removeAt n rest

/-- `j`'s new (global) label after deleting position `i`. -/
def shiftDownWire (i : Nat) : Wire → Wire
  | .gate j => if j > i then Wire.gate (j - 1) else Wire.gate j
  | w       => w

def shiftGate (i : Nat) (gd : GateDef) : GateDef :=
  { gd with lhs := shiftDownWire i gd.lhs, rhs := shiftDownWire i gd.rhs }

/-- Delete gate `i` and reindex every remaining `gate j` reference with
    `j > i` down to `j - 1`. -/
def deleteGate (i : Nat) (c : Circuit) : Circuit :=
  (removeAt i c).map (shiftGate i)

/-- **No reference to gate `i` anywhere in the circuit** — the state
    `substCircuit i b c` leaves things in. -/
def noRefTo (i : Nat) : Circuit → Prop
  | []         => True
  | gd :: rest =>
      (gd.lhs ≠ Wire.gate i) ∧ (gd.rhs ≠ Wire.gate i) ∧ noRefTo i rest

theorem removeAt_length {α : Type} (i : Nat) (l : List α) (h : i < l.length) :
    (removeAt i l).length = l.length - 1 := by
  induction l generalizing i with
  | nil => simp at h
  | cons a rest ih =>
    cases i with
    | zero => simp [removeAt]
    | succ n =>
      simp only [List.length_cons] at h
      simp only [removeAt, List.length_cons]
      have := ih n (by omega)
      omega

@[simp] theorem deleteGate_length (i : Nat) (c : Circuit) (h : i < c.length) :
    (deleteGate i c).length = c.length - 1 := by
  simp only [deleteGate, List.length_map]
  exact removeAt_length i c h

theorem getD_append_lt (l : List Bool) (v d : Bool) (i : Nat) (h : i < l.length) :
    (l ++ [v]).getD i d = l.getD i d := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons] at h
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih i (by omega)

theorem getD_append_eq (l : List Bool) (v d : Bool) :
    (l ++ [v]).getD l.length d = v := by
  induction l with
  | nil => simp
  | cons a l _ih => simp

theorem getD_ge (l : List Bool) (d : Bool) (k : Nat) (h : l.length ≤ k) :
    l.getD k d = d := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      simp only [List.length_cons] at h
      simp only [List.getD_cons_succ]
      exact ih k (by omega)

/-- Positional correspondence: `P'` is exactly `P` with slot `i` (which
    exists, `i < P.length`) excised — pointwise equal before `i`, and
    shifted by one after `i`. This relation, unlike an `off`-parametrised
    invariant, does not care how far the recursion has progressed, and
    is preserved by appending the SAME value to both lists (proved as
    `Corr_snoc` below), which is exactly what happens once the deletion
    point has been passed. -/
def Corr (i : Nat) (P P' : List Bool) : Prop :=
  i < P.length ∧
  P'.length + 1 = P.length ∧
  (∀ k, k < i → P.getD k false = P'.getD k false) ∧
  (∀ k, i < k → P.getD k false = P'.getD (k - 1) false)

theorem Corr_snoc (i : Nat) (P P' : List Bool) (v : Bool) (h : Corr i P P') :
    Corr i (P ++ [v]) (P' ++ [v]) := by
  obtain ⟨hilt, hlen, hbefore, hafter⟩ := h
  refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
  · intro k hk
    have hkP : k < P.length := by omega
    have hkP' : k < P'.length := by omega
    rw [getD_append_lt P v false k hkP, getD_append_lt P' v false k hkP']
    exact hbefore k hk
  · intro k hk
    rcases Nat.lt_or_ge k P.length with hkP | hkP
    · rw [getD_append_lt P v false k hkP]
      have hkP' : k - 1 < P'.length := by omega
      rw [getD_append_lt P' v false (k - 1) hkP']
      exact hafter k hk
    · rcases Nat.lt_or_ge k P.length.succ with hkP2 | hkP2
      · have hkeq : k = P.length := by omega
        rw [hkeq, getD_append_eq]
        have : P.length - 1 = P'.length := by omega
        rw [this, getD_append_eq]
      · have h1 : (P ++ [v]).length ≤ k := by simp; omega
        have h2 : (P' ++ [v]).length ≤ k - 1 := by simp; omega
        rw [getD_ge _ false k h1, getD_ge _ false (k - 1) h2]

/-- **Phase "after" the deletion point**: given the raw positional
    correspondence `Corr i P P'`, running the reindexed circuit `c`
    (with `noRefTo i c`) from `P'` computes exactly what running the
    original `c` from `P` computes — no `removeAt` needed on `c` itself,
    since the excised slot lives entirely in the `P`/`P'` history. -/
theorem run_after (i : Nat) (x : Nat → Bool) :
    ∀ (P P' : List Bool) (c : Circuit),
      Corr i P P' → noRefTo i c →
      runCircuitAux x P' (c.map (shiftGate i)) = runCircuitAux x P c := by
  intro P P' c
  induction c generalizing P P' with
  | nil => intro _ _; rfl
  | cons gd rest ih =>
    intro hCorr ⟨hlne, hrne, hnorefrest⟩
    obtain ⟨hilt, hlen, hbefore, hafter⟩ := hCorr
    have hwire : ∀ w : Wire, w ≠ Wire.gate i →
        getWire x P w = getWire x P' (shiftDownWire i w) := by
      intro w hne
      cases w with
      | inp k => rfl
      | const v => rfl
      | gate j =>
        by_cases hji : j < i
        · simp only [shiftDownWire, ite_eq_right (by omega : ¬ j > i), getWire]
          exact hbefore j hji
        · by_cases hjeq : j = i
          · exact absurd (hjeq ▸ rfl) hne
          · have hjgt : j > i := by omega
            simp only [shiftDownWire, ite_eq_left hjgt, getWire]
            exact hafter j hjgt
    have hv : evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs) =
        evalGate gd.fn (getWire x P' (shiftDownWire i gd.lhs))
                         (getWire x P' (shiftDownWire i gd.rhs)) := by
      rw [hwire gd.lhs hlne, hwire gd.rhs hrne]
    show evalGate (shiftGate i gd).fn (getWire x P' (shiftGate i gd).lhs)
            (getWire x P' (shiftGate i gd).rhs) ::
          runCircuitAux x (P' ++ [evalGate (shiftGate i gd).fn
            (getWire x P' (shiftGate i gd).lhs) (getWire x P' (shiftGate i gd).rhs)])
            (rest.map (shiftGate i))
        = evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs) ::
            runCircuitAux x (P ++ [evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs)]) rest
    have hgdeq : evalGate (shiftGate i gd).fn
        (getWire x P' (shiftGate i gd).lhs) (getWire x P' (shiftGate i gd).rhs) =
        evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs) := by
      show evalGate gd.fn (getWire x P' (shiftDownWire i gd.lhs))
             (getWire x P' (shiftDownWire i gd.rhs)) =
           evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs)
      rw [← hv]
    rw [hgdeq]
    exact congrArg (evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs) :: ·)
      (ih (P ++ [evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs)])
          (P' ++ [evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs)])
          (Corr_snoc i P P' (evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs))
            ⟨hilt, hlen, hbefore, hafter⟩) hnorefrest)

/-- **Phase "before" the deletion point**: while the recursion has not
    yet reached global position `i` (`P.length ≤ i`), nothing has been
    removed yet, so `P` needs no modification at all — we simply peel
    gates unchanged (their references, all `< P.length ≤ i`, are
    untouched by `shiftDownWire i`) until we hit gate `i` itself, at
    which point we drop its own value and switch to `run_after`. -/
theorem run_before (i : Nat) (x : Nat → Bool) :
    ∀ (P : List Bool) (c : Circuit),
      P.length ≤ i → i < P.length + c.length → noRefTo i c →
      runCircuitAux x P ((removeAt (i - P.length) c).map (shiftGate i)) =
        removeAt (i - P.length) (runCircuitAux x P c) := by
  intro P c
  induction c generalizing P with
  | nil => intro h1 h2 _; simp at h2; omega
  | cons gd rest ih =>
    intro hle hlt ⟨hlne, hrne, hnorefrest⟩
    by_cases heq : P.length = i
    · -- This IS gate `i`: drop its value, switch to `run_after` on `rest`.
      have hstep0 : i - P.length = 0 := by omega
      rw [hstep0]
      simp only [removeAt, runCircuitAux]
      show runCircuitAux x P (rest.map (shiftGate i)) =
          removeAt 0 (evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs) ::
            runCircuitAux x (P ++ [evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs)]) rest)
      simp only [removeAt]
      apply run_after i x (P ++ [evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs)]) P rest ?_ hnorefrest
      refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
          by simp only [List.length_append, List.length_cons, List.length_nil], ?_, ?_⟩
      · intro k hk
        have hkP : k < P.length := by omega
        rw [getD_append_lt P _ false k hkP]
      · intro k hk
        have h1 : (P ++ [evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs)]).length ≤ k := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        rw [getD_ge _ false k h1, getD_ge P false (k - 1) (by omega)]
    · -- Not yet gate `i`: peel unchanged, recurse at `P ++ [v]`.
      have hlt' : P.length < i := by omega
      have hstep : i - P.length = (i - (P.length + 1)) + 1 := by omega
      rw [hstep]
      simp only [removeAt, runCircuitAux]
      have hwire : ∀ w : Wire, getWire x P w = getWire x P (shiftDownWire i w) := by
        intro w
        cases w with
        | inp k => rfl
        | const v => rfl
        | gate j =>
          by_cases hji : j > i
          · simp only [shiftDownWire, ite_eq_left hji, getWire]
            rw [getD_ge P false j (by omega), getD_ge P false (j - 1) (by omega)]
          · simp only [shiftDownWire, ite_eq_right hji, getWire]
      have hv : evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs) =
          evalGate gd.fn (getWire x P (shiftDownWire i gd.lhs))
                           (getWire x P (shiftDownWire i gd.rhs)) := by
        rw [hwire gd.lhs, hwire gd.rhs]
      show evalGate (shiftGate i gd).fn (getWire x P (shiftGate i gd).lhs)
              (getWire x P (shiftGate i gd).rhs) ::
            runCircuitAux x (P ++ [evalGate (shiftGate i gd).fn
              (getWire x P (shiftGate i gd).lhs) (getWire x P (shiftGate i gd).rhs)])
              ((removeAt (i - (P.length + 1)) rest).map (shiftGate i))
          = evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs) ::
              removeAt (i - (P.length + 1))
                (runCircuitAux x (P ++ [evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs)]) rest)
      have hgdeq : evalGate (shiftGate i gd).fn
          (getWire x P (shiftGate i gd).lhs) (getWire x P (shiftGate i gd).rhs) =
          evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs) := by
        show evalGate gd.fn (getWire x P (shiftDownWire i gd.lhs))
               (getWire x P (shiftDownWire i gd.rhs)) =
             evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs)
        rw [← hv]
      have hlen_eq : (P ++ [evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs)]).length
          = P.length + 1 := by simp
      have hlt2 : i < P.length + 1 + rest.length := by
        simp only [List.length_cons] at hlt; omega
      rw [hgdeq]
      have := ih (P ++ [evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs)])
        (by rw [hlen_eq]; omega) (by rw [hlen_eq]; exact hlt2) hnorefrest
      rw [hlen_eq] at this
      exact congrArg (evalGate gd.fn (getWire x P gd.lhs) (getWire x P gd.rhs) :: ·) this

/-- **Main theorem, top level.** Deleting gate `i` (`i < c.length`) and
    reindexing every remaining `gate j` (`j > i`) down to `j - 1`
    computes exactly the same list of values as the original circuit,
    with the slot at position `i` removed — PROVIDED no gate (or the
    final output, handled by the caller) still references gate `i`
    (`noRefTo i c`, the state left by `substCircuit`). -/
theorem deleteGate_correct (i : Nat) (x : Nat → Bool) (c : Circuit)
    (hlt : i < c.length) (hnoref : noRefTo i c) :
    runCircuitAux x [] (deleteGate i c) = removeAt i (runCircuitAux x [] c) := by
  have := run_before i x [] c (by simp) (by simpa using hlt) hnoref
  simpa [deleteGate] using this
