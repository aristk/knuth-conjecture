import KnuthConjecture.Foundations.GateEliminationRewire

namespace ValidateWeightedGENormalization

/-- Does any gate of `c` reference input `i` (on either side)? A purely
    structural, `Bool`-valued predicate -- `deleteGate`/`substCircuit`
    never rewrite `Wire.inp` occurrences, so this is exactly what tracks
    whether input `i` is still "live" after either transformation. -/
def referencesInput (c : Circuit) (i : Nat) : Bool :=
  c.any (fun gd => gd.lhs == Wire.inp i || gd.rhs == Wire.inp i)

/-- `shiftDownWire` never turns a wire into, or out of, `Wire.inp k`
    (it only ever rewrites `Wire.gate _` cases). -/
theorem shiftDownWire_eq_inp (j k : Nat) (w : Wire) :
    (shiftDownWire j w == Wire.inp k) = (w == Wire.inp k) := by
  cases w with
  | inp i => rfl
  | const v => rfl
  | gate i => simp only [shiftDownWire]; split <;> rfl

theorem referencesInput_removeAt_imp (j : Nat) (c : Circuit) (k : Nat) :
    referencesInput (removeAt j c) k = true → referencesInput c k = true := by
  induction c generalizing j with
  | nil => simp [removeAt]
  | cons gd rest ih =>
    cases j with
    | zero =>
      intro h
      simp only [removeAt] at h
      simp only [referencesInput, List.any_cons]
      rw [show rest.any (fun gd => gd.lhs == Wire.inp k || gd.rhs == Wire.inp k) = true from h]
      simp
    | succ n =>
      intro h
      simp only [removeAt, referencesInput, List.any_cons] at h ⊢
      rcases Bool.or_eq_true_iff.mp h with h1 | h1
      · rw [h1]; simp
      · have h2 := ih n h1
        simp only [referencesInput] at h2
        rw [h2]; simp

theorem referencesInput_deleteGate_imp (j : Nat) (c : Circuit) (k : Nat) :
    referencesInput (deleteGate j c) k = true → referencesInput c k = true := by
  intro h
  apply referencesInput_removeAt_imp j c k
  simp only [referencesInput] at h ⊢
  have heq : ∀ l : List GateDef,
      l.any (fun gd => (shiftGate j gd).lhs == Wire.inp k || (shiftGate j gd).rhs == Wire.inp k)
        = l.any (fun gd => gd.lhs == Wire.inp k || gd.rhs == Wire.inp k) := by
    intro l
    induction l with
    | nil => rfl
    | cons gd rest _ =>
      simp only [List.any_cons, shiftGate, shiftDownWire_eq_inp]
  simp only [deleteGate, List.any_map, Function.comp_def] at h
  rwa [heq] at h

/-- `removeAt` commutes with `map` (hand-rolled, no Mathlib). Named
    `_wgen` (not the bare `removeAt_map`) to avoid an ambiguous-name
    clash with `ValidateCase5aFullFusion.removeAt_map`, an independently
    built root-level duplicate of the same fact (different argument
    order) discovered only via a full `lake build` after this file
    already used the name -- not renamed there, since that file's own
    call sites are unaffected and this file has no reason to import it. -/
theorem removeAt_map_wgen {α β : Type} (i : Nat) (f : α → β) (l : List α) :
    removeAt i (l.map f) = (removeAt i l).map f := by
  induction l generalizing i with
  | nil => simp [removeAt]
  | cons a rest ih =>
    cases i with
    | zero => simp [removeAt]
    | succ n => simp [removeAt, ih]

/-- `deleteGate i c`'s own `referencesInput` at any `k` equals plain
    `removeAt i c`'s (the uniform `shiftGate i` reindexing every survivor
    gets never rewrites a `Wire.inp` occurrence, §19.297's own point,
    made an EQUALITY here rather than the one-directional `_imp` above). -/
theorem referencesInput_deleteGate_eq_removeAt (i : Nat) (c : Circuit) (k : Nat) :
    referencesInput (deleteGate i c) k = referencesInput (removeAt i c) k := by
  simp only [referencesInput, deleteGate, List.any_map, Function.comp_def]
  induction (removeAt i c) with
  | nil => rfl
  | cons gd rest _ =>
    simp only [List.any_cons, shiftGate, shiftDownWire_eq_inp]

end ValidateWeightedGENormalization
