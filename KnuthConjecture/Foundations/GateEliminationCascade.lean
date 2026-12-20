import KnuthConjecture.Foundations.GateEliminationDeletion

/-- Mirror image of `removeAt_getD_lt`: a value STRICTLY AFTER the
    deleted position shifts down by exactly one, value unchanged. -/
theorem removeAt_getD_gt (l : List Bool) (d : Bool) (p1 p2 : Nat) (hlt : p2 < p1) :
    (removeAt p2 l).getD (p1 - 1) d = l.getD p1 d := by
  induction l generalizing p1 p2 with
  | nil => simp [removeAt]
  | cons a rest ih =>
    cases p2 with
    | zero =>
      cases p1 with
      | zero => omega
      | succ k => simp [removeAt]
    | succ q =>
      cases p1 with
      | zero => omega
      | succ k =>
        simp only [removeAt, List.getD_cons_succ]
        cases k with
        | zero => omega
        | succ k' =>
          show (a :: removeAt q rest).getD (k' + 1) d = rest.getD (k' + 1) d
          rw [List.getD_cons_succ]
          exact ih (k' + 1) q (by omega)

/-- `List GateDef` analogue of `removeAt_getD_gt`: a POSITION strictly
    after the deleted one shifts down by exactly one, content
    unchanged. Mirror of `removeAt_get_lt`. -/
theorem removeAt_get_gt (l : List GateDef) (p1 p2 : Nat) (hlt : p2 < p1)
    (h1 : p1 < l.length) (h2 : p1 - 1 < (removeAt p2 l).length) :
    (removeAt p2 l).get ⟨p1 - 1, h2⟩ = l.get ⟨p1, h1⟩ := by
  induction l generalizing p1 p2 with
  | nil => simp at h1
  | cons a rest ih =>
    cases p2 with
    | zero =>
      cases p1 with
      | zero => omega
      | succ k => simp [removeAt]
    | succ q =>
      cases p1 with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ k' =>
          have h2' : k' + 1 < (a :: removeAt q rest).length := by
            simpa [removeAt] using h2
          show (a :: removeAt q rest).get ⟨k' + 1, h2'⟩ = (a :: rest).get ⟨k' + 1 + 1, h1⟩
          rw [List.get_cons_succ, List.get_cons_succ]
          have h1' : k' + 1 + 1 < (a :: rest).length := h1
          simp only [List.length_cons] at h1'
          simp only [List.length_cons] at h2'
          exact ih (k' + 1) q (by omega) (by omega) (by omega)
