set_option autoImplicit false

/-! # Boolean ring identities for gate calculations

Normalize products by distributivity and idempotence, then sort XOR
summands and cancel duplicates. The rules only use algebraic equalities
and leave the arguments as variables. -/

namespace KnuthBits

theorem flip (x : Bool) : (!x) = xor true x := (Bool.true_xor x).symm

theorem cancel (x y : Bool) : xor x (xor x y) = y := by
  rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem square (x y : Bool) : (x && (x && y)) = (x && y) := by
  rw [← Bool.and_assoc,Bool.and_self]

/-- Normalize a Boolean polynomial in XOR, AND and complementation. -/
macro "bool_ring" : tactic =>
  `(tactic| simp only [KnuthBits.flip, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right,
    Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
    Bool.and_assoc, Bool.and_left_comm, Bool.and_comm, Bool.and_self, KnuthBits.square,
    Bool.false_xor, Bool.xor_false, Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm,
    Bool.xor_self, KnuthBits.cancel])

/-- A binary operation has one constant, two linear coefficients
and a single mixed coefficient. -/
theorem anf (f : Bool → Bool → Bool) :
    ∃ c a b d : Bool, ∀ x y, f x y = xor c (xor (a && x) (xor (b && y) (d && x && y))) := by
  have line (g : Bool → Bool) (x : Bool) : g x = xor (g false) (x && xor (g false) (g true)) := by
    cases x <;> simp
  refine ⟨f false false, xor (f false false) (f true false), xor (f false false) (f false true),
    xor (xor (f false false) (f true false)) (xor (f false true) (f true true)), ?_⟩
  intro x y
  have split : f x y = xor (f false y) (x && xor (f false y) (f true y)) :=
    line (fun t => f t y) x
  rw [split, line (f false) y, line (f true) y]
  bool_ring

end KnuthBits
