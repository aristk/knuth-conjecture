import KnuthConjecture.Charts.SubCoset

/-- `⊕_{i ∈ I} x i` -- the linear form `main.tex`'s affine restriction
    fixes. -/
def parityOver (I : List Nat) (x : Nat → Bool) : Bool :=
  I.foldr (fun i acc => xor (x i) acc) false

/-- The form is linear in the point. -/
theorem parityOver_xor (I : List Nat) (x y : Nat → Bool) :
    parityOver I (fun k => xor (x k) (y k)) = xor (parityOver I x) (parityOver I y) := by
  induction I with
  | nil => rfl
  | cons a rest ih =>
    show xor (xor (x a) (y a)) (parityOver rest (fun k => xor (x k) (y k)))
      = xor (xor (x a) (parityOver rest x)) (xor (y a) (parityOver rest y))
    rw [ih]
    cases x a <;> cases y a <;> cases parityOver rest x <;> cases parityOver rest y <;> rfl

theorem parityOver_zero : ∀ (I : List Nat), parityOver I (fun _ => false) = false
  | [] => rfl
  | _ :: rest => by
    show xor false (parityOver rest (fun _ => false)) = false
    rw [parityOver_zero rest]; rfl

/-- A unit direction OUTSIDE the restricted set leaves the form alone. -/
theorem parityOver_unitDir_not_mem : ∀ (I : List Nat) (i : Nat), i ∉ I →
    parityOver I (unitDir i) = false
  | [], _, _ => rfl
  | a :: rest, i, hi => by
    have hai : a ≠ i := fun h => hi (h ▸ List.mem_cons_self)
    show xor (unitDir i a) (parityOver rest (unitDir i)) = false
    rw [unitDir_ne i a (fun h => hai h.symm),
      parityOver_unitDir_not_mem rest i (fun hm => hi (List.mem_cons_of_mem _ hm))]
    rfl
