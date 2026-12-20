import KnuthConjecture.Small.L4ActualGraphCounts

set_option autoImplicit false
namespace L4R3EliminationAdapter

/-- Same statement as `L4ActualGraphCounts.getD_eq_get_of_lt`; kept under this
    name because other modules already reference it here. -/
theorem getD_eq_get_of_lt
    {α : Type}
    (xs : List α) (k : Nat)
    (hk : k < xs.length)
    (d : α) :
    xs.getD k d = xs.get ⟨k, hk⟩ :=
  L4ActualGraphCounts.getD_eq_get_of_lt xs k hk d

end L4R3EliminationAdapter
