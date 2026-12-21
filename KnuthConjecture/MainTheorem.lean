import KnuthConjecture.Induction
import KnuthConjecture.Network.PairEnd

set_option autoImplicit false

namespace KnuthConjecture

theorem bounds (n r : Nat) :
    3 * n ≤ complexity n r + 11 ∧ complexity n r ≤ predicted n r :=
  ⟨lower_bound n r, upper_bound n r⟩

#print axioms bounds

/-- Transfer the sharp network inequality to binary circuits. -/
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

/-- The strengthened induction reduces the formula to the triangle-free step. -/
theorem knuth_of_main (h : KnuthNet.MainStep) {n : Nat} (hn : 3 ≤ n) (r : Nat) :
    complexity n r = 3 * n - 5 - (if (n + r) % 3 = 0 then 1 else 0) :=
  knuth_of_network h.network hn r

#print axioms knuth_of_main

/-- Knuth's conjecture, with a matching circuit and a lower bound for every length. -/
theorem conjecture : Conjecture :=
  conjecture_of_network KnuthNet.main_step.network

#print axioms conjecture

/-- Exact binary gate complexity of the MOD 3 residue test for n ≥ 3. -/
theorem knuth {n : Nat} (hn : 3 ≤ n) (r : Nat) :
    complexity n r = 3 * n - 5 - (if (n + r) % 3 = 0 then 1 else 0) :=
  knuth_of_main KnuthNet.main_step hn r

#print axioms knuth

end KnuthConjecture
