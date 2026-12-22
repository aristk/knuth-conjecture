import KnuthConjecture.Small.KnuthShift

set_option autoImplicit false
namespace KnuthCriticalShift
open KnuthMenu KnuthCofactorParity KnuthShift

/-- Conjugating a shift by an input transposition permutes its mask. -/
theorem flipBelow_swap (n a b : Nat) (ha : a < n) (hb : b < n)
    (v x : Nat → Bool) :
    flipBelow n (fun i => v (swapIdx a b i)) x =
      fun i => (flipBelow n v (fun k => x (swapIdx a b k))) (swapIdx a b i) := by
  funext i
  by_cases hi : i < n
  · have hsi := swapIdx_lt_of_lt ha hb hi
    simp only [flipBelow, ite_eq_left hi, ite_eq_left hsi, swapIdx_involutive]
  · have hsi : ¬ swapIdx a b i < n := by
      intro hlt
      have := swapIdx_lt_of_lt ha hb hlt
      rw [swapIdx_involutive] at this
      exact hi this
    simp only [flipBelow, ite_eq_right hi, ite_eq_right hsi, swapIdx_involutive]

/-- MOD3 shift identities are invariant under input transpositions. -/
theorem shift_swap (n r a b : Nat) (ha : a < n) (hb : b < n)
    (v : Nat → Bool) (e : Bool)
    (h : ∀ x, MOD 3 r n (flipBelow n v x) = xor (MOD 3 r n x) e) :
    ∀ x, MOD 3 r n (flipBelow n (fun i => v (swapIdx a b i)) x) =
      xor (MOD 3 r n x) e := by
  intro x
  rw [flipBelow_swap n a b ha hb, MOD_comp_swapIdx 3 r n a b ha hb,
    h, MOD_comp_swapIdx 3 r n a b ha hb]

/-- A fixed coordinate gives a full-degree cofactor with a nonzero shift. -/
theorem mixed_shift_false (m r : Nat) (hm : 2 ≤ m) (hcrit : (m + 1 + r) % 3 = 0)
    (v : Nat → Bool) (e : Bool)
    (h : ∀ x, MOD 3 r (m + 1) (flipBelow (m + 1) v x) =
      xor (MOD 3 r (m + 1) x) e)
    (i j : Nat) (hi : i < m + 1) (hj : j < m + 1)
    (hvi : v i = true) (hvj : v j = false) : False := by
  let w := fun k => v (swapIdx j m k)
  have hlast : w m = false := by simpa only [w, swapIdx_other] using hvj
  have hwi : w (swapIdx j m i) = true := by
    simpa only [w, swapIdx_involutive] using hvi
  have hi' : swapIdx j m i < m := by
    have hlt := swapIdx_lt_of_lt hj (show m < m + 1 by omega) hi
    have hne : swapIdx j m i ≠ m := by
      intro heq
      rw [heq, hlast] at hwi
      cases hwi
    omega
  have hsw := shift_swap (m + 1) r j m hj (by omega) v e h
  have hcof : ∀ x, MOD 3 r m (flipBelow m w x) = xor (MOD 3 r m x) e := by
    intro x
    have hf := hsw (updAt x m false)
    change MOD 3 r (m + 1) (flipBelow (m + 1) w (updAt x m false)) =
      xor (MOD 3 r (m + 1) (updAt x m false)) e at hf
    rw [flipBelow_upd, hlast, Bool.xor_false] at hf
    change MOD 3 r (m + 1) (upd (flipBelow m w x) m false) =
      xor (MOD 3 r (m + 1) (upd x m false)) e at hf
    simpa [MOD_fixLast, bn] using hf
  exact MOD3_no_shift m r hm (by omega) w ⟨_, hi', hwi⟩ e hcof

/-- Every constant-derivative shift of critical MOD3 is zero or all ones. -/
theorem shift_class (n r : Nat) (hn : 3 ≤ n) (hcrit : (n + r) % 3 = 0)
    (v : Nat → Bool) (e : Bool)
    (h : ∀ x, MOD 3 r n (flipBelow n v x) = xor (MOD 3 r n x) e) :
    (∀ i, i < n → v i = false) ∨ (∀ i, i < n → v i = true) := by
  classical
  by_cases hz : ∀ i, i < n → v i = false
  · exact Or.inl hz
  · right
    obtain ⟨i, hi, hvi⟩ : ∃ i, i < n ∧ v i = true := by
      apply Classical.byContradiction
      intro hnone
      apply hz
      intro i hi
      cases hv : v i with
      | false => rfl
      | true => exact (hnone ⟨i, hi, hv⟩).elim
    intro j hj
    cases hvj : v j with
    | true => rfl
    | false =>
        cases n with
        | zero => omega
        | succ m => exact (mixed_shift_false m r (by omega) hcrit v e h i j hi hj hvi hvj).elim

/-- An AND-blind shift in any correct circuit is zero or all ones. -/
theorem blind_class (n r : Nat) (hn : 3 ≤ n) (hcrit : (n + r) % 3 = 0)
    (c : Circuit) (hwf : WFFrom 0 c) (hpos : 0 < c.length)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x)
    (v : Nat → Bool) (hsupp : ∀ i, n ≤ i → v i = false) (hblind : AndBlind v c) :
    (∀ i, i < n → v i = false) ∨ (∀ i, i < n → v i = true) := by
  apply shift_class n r hn hcrit v ((runDelta v [] c).getD (c.length - 1) false)
  intro x
  rw [← shiftIn_eq_flipBelow n v x hsupp, ← hcomp, ← hcomp]
  exact shift_output v c hwf hpos hblind x

/-- Controlling all AND operands requires at least `n - 1` forms. -/
theorem controlling_forms_length (n r : Nat) (hn : 3 ≤ n) (hcrit : (n + r) % 3 = 0)
    (c : Circuit) (hwf : WFFrom 0 c) (hpos : 0 < c.length)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x) (Ls : List (Nat → Bool))
    (hcover : ∀ v : Nat → Bool, (∀ i, n ≤ i → v i = false) →
      (∀ L ∈ Ls, dot n L v = false) → AndBlind v c) :
    n - 1 ≤ Ls.length := by
  apply Classical.byContradiction
  intro hlt
  obtain ⟨v, hsupp, ⟨i, hi, hvi⟩, horth⟩ :=
    exists_orth n (Ls ++ [fun j => decide (j = 0)]) (by simp; omega)
  have hv0 : v 0 = false := by
    have := horth _ (List.mem_append_right _ (List.mem_singleton_self _))
    rwa [dot_single_lt 0 v n (by omega)] at this
  rcases blind_class n r hn hcrit c hwf hpos hcomp v hsupp
      (hcover v hsupp (fun L hL => horth L (List.mem_append_left _ hL))) with hz | ho
  · rw [hz i hi] at hvi
    cases hvi
  · rw [ho 0 (by omega)] at hv0
    cases hv0

/-- Fewer than `n` controlling forms all vanish on the all-ones direction. -/
theorem controlling_forms_ones (n r : Nat) (hn : 3 ≤ n) (hcrit : (n + r) % 3 = 0)
    (c : Circuit) (hwf : WFFrom 0 c) (hpos : 0 < c.length)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x) (Ls : List (Nat → Bool))
    (hlen : Ls.length < n)
    (hcover : ∀ v : Nat → Bool, (∀ i, n ≤ i → v i = false) →
      (∀ L ∈ Ls, dot n L v = false) → AndBlind v c) :
    ∀ L ∈ Ls, dot n L (fun i => decide (i < n)) = false := by
  obtain ⟨v, hsupp, ⟨i, hi, hvi⟩, horth⟩ := exists_orth n Ls hlen
  rcases blind_class n r hn hcrit c hwf hpos hcomp v hsupp
      (hcover v hsupp horth) with hz | ho
  · rw [hz i hi] at hvi
    cases hvi
  · intro L hL
    rw [← dot_congr L v (fun i => decide (i < n)) n
      (fun j hj => by simp only [ho j hj, decide_eq_true hj])]
    exact horth L hL

end KnuthCriticalShift
