import KnuthConjecture.Small.L4R3RestrictionBridge

set_option autoImplicit false
namespace L4R3RestrictionCounts
open L4R3RestrictionBridge

/-- `dropGate4` only relabels primary-input wires; it does not change the gate kind. -/
theorem dropGate4_fn
    (i : Nat) (gd : GateDef) :
    (dropGate4 i gd).fn = gd.fn := by rfl

/-- `dropCircuit4` preserves the length of any gate-count filtered on `fn`
alone; `Xcount`/`Acount` are both such filters, so this single induction
serves both. -/
private theorem filterFnLength_dropCircuit4
    (i : Nat) (c : Circuit) (P : GateFn → Bool) :
    (List.filter (fun gd => P gd.fn) (dropCircuit4 i c)).length =
      (List.filter (fun gd => P gd.fn) c).length := by
  unfold dropCircuit4
  induction c with
  | nil =>
      rfl
  | cons gd rest ih =>
      simp only [List.map_cons, List.filter_cons]
      rw [dropGate4_fn]
      by_cases hP : P gd.fn <;> simp [hP, ih]

/-- Relabelling a four-input restriction down to three inputs preserves XOR count. -/
theorem Xcount_dropCircuit4
    (i : Nat) (c : Circuit) :
    Xcount (dropCircuit4 i c) = Xcount c := by
  unfold Xcount
  exact filterFnLength_dropCircuit4 i c
    (fun fn => match fn with | .xorLike _ => true | .andLike _ _ _ => false)

/-- Relabelling a four-input restriction down to three inputs preserves AND count. -/
theorem Acount_dropCircuit4
    (i : Nat) (c : Circuit) :
    Acount (dropCircuit4 i c) = Acount c := by
  unfold Acount
  exact filterFnLength_dropCircuit4 i c
    (fun fn => match fn with | .xorLike _ => false | .andLike _ _ _ => true)

/-- `dropCircuit4` preserves the weighted gate measure as well. -/
theorem mu_dropCircuit4
    (i : Nat) (c : Circuit) :
    mu (dropCircuit4 i c) = mu c := by
  calc
    mu (dropCircuit4 i c) =
        3 * Xcount (dropCircuit4 i c) +
          2 * Acount (dropCircuit4 i c) :=
      mu_eq_weighted (dropCircuit4 i c)
    _ = 3 * Xcount c + 2 * Acount c := by
      rw [Xcount_dropCircuit4, Acount_dropCircuit4]
    _ = mu c := (mu_eq_weighted c).symm

end L4R3RestrictionCounts
