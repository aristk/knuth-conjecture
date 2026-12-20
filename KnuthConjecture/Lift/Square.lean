import KnuthConjecture.Lift.Build

set_option autoImplicit false

namespace KnuthConjecture.Lift

/-- Each orbit meets the first row once. A disagreement on one orbit
    leaves just one possible row entry on the orbits of agreement. -/
private theorem bit_square_row (B : Bool → Bool → Bool) (q : Bool) :
    (∀ u v, B (xor u true) (xor v q) = B u v) ∨
    ∃ b : Bool, ∀ u v, B (xor u true) (xor v q) = B u v → B u v = b := by
  have inv (v : Bool) : xor (xor v q) q = v := by
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  by_cases h : ∀ v, B true (xor v q) = B false v
  · left
    intro u v
    cases u with
    | false => exact h v
    | true => simpa only [inv, Bool.xor_self] using (h (xor v q)).symm
  obtain ⟨w, hw⟩ := Classical.not_forall.mp h
  have row (v : Bool) (he : B true (xor v q) = B false v) : B false v = B false (!w) :=
    congrArg (B false) (Bool.eq_not_of_ne (fun e => hw (e ▸ he)))
  refine Or.inr ⟨B false (!w), ?_⟩
  intro u v he
  cases u with
  | false => exact row v he
  | true =>
    have hv : B false (xor v q) = B true v := he
    exact hv.symm.trans (row (xor v q) (by rw [inv, hv]))

#print axioms bit_square_row

theorem bit_square (B : Bool → Bool → Bool) (p q : Bool) :
    (∀ u v, B (xor u p) (xor v q) = B u v) ∨
    ∃ b : Bool, ∀ u v, B (xor u p) (xor v q) = B u v → B u v = b := by
  cases p with
  | true => exact bit_square_row B q
  | false =>
    cases q with
    | false => exact Or.inl (by simp)
    | true =>
      rcases bit_square_row (fun v u => B u v) false with h | ⟨b, h⟩
      · exact Or.inl (fun u v => h v u)
      exact Or.inr ⟨b, fun u v => h v u⟩

#print axioms bit_square

end KnuthConjecture.Lift
