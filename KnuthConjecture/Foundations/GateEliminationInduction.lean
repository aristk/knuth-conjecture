import KnuthConjecture.Foundations.GateEliminationStep
import KnuthConjecture.Foundations.ModInSkn

/-- Number of `xorLike` gates in a circuit. -/
def Xcount (c : Circuit) : Nat :=
  (c.filter (fun gd => match gd.fn with | .xorLike _ => true | .andLike _ _ _ => false)).length

/-- Number of `andLike` gates in a circuit. -/
def Acount (c : Circuit) : Nat :=
  (c.filter (fun gd => match gd.fn with | .xorLike _ => false | .andLike _ _ _ => true)).length

theorem Xcount_Acount_length (c : Circuit) : Xcount c + Acount c = c.length := by
  unfold Xcount Acount
  induction c with
  | nil => rfl
  | cons gd rest ih =>
    cases hfn : gd.fn <;> simp only [List.filter_cons, hfn] <;> simp <;> omega

theorem mu_eq_weighted (c : Circuit) : mu c = 3 * Xcount c + 2 * Acount c := by
  unfold Xcount Acount mu
  induction c with
  | nil => rfl
  | cons gd rest ih =>
    cases hfn : gd.fn <;>
      simp only [List.filter_cons, hfn, List.map_cons, List.sum_cons, weight] at ih ⊢ <;>
      simp at ih ⊢ <;> omega
