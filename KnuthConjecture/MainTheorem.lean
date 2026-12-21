import KnuthConjecture.Induction
import KnuthConjecture.Network.ComparisonBalance

set_option autoImplicit false

namespace KnuthConjecture

theorem bounds (n r : Nat) :
    3 * n ≤ complexity n r + 11 ∧ complexity n r ≤ predicted n r :=
  ⟨lower_bound n r, upper_bound n r⟩

#print axioms bounds

/-- Conditional on the remaining inequality for reversible networks. -/
theorem knuth_of_network (h : KnuthNet.NetworkStep) {n : Nat} (hn : 3 ≤ n) (r : Nat) :
    complexity n r = 3 * n - 5 - (if (n + r) % 3 = 0 then 1 else 0) := by
  rw [complexity_eq_iff.mpr (conjecture_of_network h n r), predicted_eq hn]
  rfl

#print axioms knuth_of_network

/-- Joint induction reduces the formula to two explicit network cases. -/
theorem knuth_of_remaining (h : KnuthNet.Remaining) {n : Nat} (hn : 3 ≤ n) (r : Nat) :
    complexity n r = 3 * n - 5 - (if (n + r) % 3 = 0 then 1 else 0) :=
  knuth_of_network h.network hn r

#print axioms knuth_of_remaining

/-- In the strengthened induction only the triangle-free step remains. -/
theorem knuth_of_main (h : KnuthNet.MainStep) {n : Nat} (hn : 3 ≤ n) (r : Nat) :
    complexity n r = 3 * n - 5 - (if (n + r) % 3 = 0 then 1 else 0) :=
  knuth_of_network h.network hn r

#print axioms knuth_of_main

end KnuthConjecture
