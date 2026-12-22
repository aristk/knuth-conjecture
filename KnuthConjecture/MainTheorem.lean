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

open KnuthMatrix KnuthChart KnuthEquality KnuthNet

/-- On the full cube, A gives 3n − 6 and Balance gives 3n − 5 off the critical residue.
The exceptional chart has potential 14, whereas here the potential is 4n. -/
theorem lower_of_main (h : MainStep) {n : Nat} (hn : 3 ≤ n) : KnuthMenu.KLower n := by
  by_cases small : n = 3
  · subst n
    exact KnuthMenu.kLower_three
  intro r c hw hc
  have hi := cube_inst (by omega) hw hc
  have big : 16 ≤ phi11 (cube n r c) := by rw [cube_phi]; omega
  obtain ⟨m, best, basic, price⟩ := best_chart hi (by omega)
  rw [vWeight37, cube_reads (by omega) hc] at price
  have len : (cube n r c).c.length = c.length := clampInputs_length n c
  rw [len] at price
  unfold knuthK knuthDelta
  split
  · rcases (h.claims hi).lower m (best.toOpt.fit (inst11_of_inst37 hi)) with low | ⟨ex, _⟩
    · rw [cube_phi] at low
      omega
    have := ex.phi hi
    omega
  next off =>
    have sharp := h.network _ hi big (cube_triangleFree _ _ _)
      (fun bal => off (cube_balance hi bal)) m best basic
    rw [cube_phi] at sharp
    omega

#print axioms lower_of_main

/-- The strengthened induction gives both bounds directly on the full cube. -/
theorem conjecture_of_main (h : MainStep) : Conjecture := by
  intro n r
  rcases show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega with rfl | rfl | rfl | hn
  · exact minimum_iff.mpr (KnuthTiny.exact_zero r)
  · exact minimum_iff.mpr (KnuthTiny.exact_one r)
  · exact minimum_iff.mpr (KnuthTiny.exact_two r)
  refine ⟨?_, construction n r⟩
  intro C b hC
  obtain ⟨c, hw, len, hc⟩ := KnuthTiny.absorb (by omega) C b hC.wf hC.on_stream
  rw [predicted_eq hn]
  exact Nat.le_trans (lower_of_main h hn r c hw hc) len

#print axioms conjecture_of_main

/-- The exact gate count from the induction on affine charts. -/
theorem knuth_of_main (h : KnuthNet.MainStep) {n : Nat} (hn : 3 ≤ n) (r : Nat) :
    complexity n r = 3 * n - 5 - (if (n + r) % 3 = 0 then 1 else 0) := by
  rw [complexity_eq_iff.mpr (conjecture_of_main h n r), predicted_eq hn]
  rfl

#print axioms knuth_of_main

/-- Knuth's conjecture, with a matching circuit and a lower bound for every length. -/
theorem conjecture : Conjecture :=
  conjecture_of_main KnuthNet.main_step

#print axioms conjecture

/-- Exact binary gate complexity of the MOD 3 residue test for n ≥ 3. -/
theorem knuth {n : Nat} (hn : 3 ≤ n) (r : Nat) :
    complexity n r = 3 * n - 5 - (if (n + r) % 3 = 0 then 1 else 0) :=
  knuth_of_main KnuthNet.main_step hn r

#print axioms knuth

end KnuthConjecture
