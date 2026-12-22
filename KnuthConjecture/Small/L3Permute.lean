import KnuthConjecture.Foundations.CircuitCanonical
import KnuthConjecture.Small.L3Extremal

theorem upd_self (x : Nat → Bool) (i : Nat) : upd x i (x i) = x := by
  funext k; unfold upd; by_cases h : k = i
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h]

/-- Rewriting a position BELOW the bound moves the count by the difference
    of the two bits.  Stated additively: `Nat` subtraction here would need
    a case split on `x i` at every use. -/
theorem popcountBelow_upd_lt : ∀ (n i : Nat), i < n → ∀ (v : Bool) (x : Nat → Bool),
    popcountBelow n (upd x i v) + (if x i then 1 else 0)
      = popcountBelow n x + (if v then 1 else 0)
  | 0, _, hi, _, _ => absurd hi (by omega)
  | Nat.succ m, i, hi, v, x => by
      rw [popcountBelow_succ, popcountBelow_succ]
      by_cases him : i = m
      · subst i
        rw [popcountBelow_upd_ge m m (by omega) v x]
        have hv : (upd x m v) m = v := by unfold upd; rw [ite_eq_left rfl]
        rw [hv]
        omega
      · have hne : ¬ (m = i) := fun h => him h.symm
        have hm : (upd x i v) m = x m := by unfold upd; rw [ite_eq_right hne]
        have ih := popcountBelow_upd_lt m i (by omega) v x
        rw [hm]
        omega

/-- Exchanging the values stored at two positions does not change the
    count.  This is the whole of permutation invariance, once a swap is
    rewritten as a double `upd`. -/
theorem popcountBelow_upd_swap (N a b : Nat) (ha : a < N) (hb : b < N)
    (hab : a ≠ b) (u v : Bool) (x : Nat → Bool) :
    popcountBelow N (upd (upd x a u) b v) = popcountBelow N (upd (upd x a v) b u) := by
  have hba : ¬ (b = a) := fun h => hab h.symm
  have hxb : ∀ w : Bool, (upd x a w) b = x b := by
    intro w; unfold upd; rw [ite_eq_right hba]
  have h1 := popcountBelow_upd_lt N b hb v (upd x a u)
  have h2 := popcountBelow_upd_lt N a ha u x
  have h3 := popcountBelow_upd_lt N b hb u (upd x a v)
  have h4 := popcountBelow_upd_lt N a ha v x
  rw [hxb u] at h1
  rw [hxb v] at h3
  omega

/-- `x` composed with a transposition is `x` with two stored values
    exchanged. -/
theorem comp_swapIdx_eq_upd (a b : Nat) (hab : a ≠ b) (x : Nat → Bool) :
    (fun m => x (swapIdx a b m)) = upd (upd x a (x b)) b (x a) := by
  funext m
  show x (swapIdx a b m) = upd (upd x a (x b)) b (x a) m
  -- `swapIdx` tests `m = a` first and `upd` tests `m = b` first, so the two
  -- sides never pair up branch-for-branch; decide both conditions up front
  -- and let `simp only` discharge every occurrence at once.
  by_cases h1 : m = b
  · have h2 : ¬ (m = a) := by omega
    simp only [swapIdx, upd, ite_eq_left h1, ite_eq_right h2]
  · by_cases h2 : m = a
    · simp only [swapIdx, upd, ite_eq_left h2, ite_eq_right h1]
    · simp only [swapIdx, upd, ite_eq_right h1, ite_eq_right h2]

theorem popcountBelow_comp_swapIdx (N a b : Nat) (ha : a < N) (hb : b < N)
    (x : Nat → Bool) :
    popcountBelow N (fun m => x (swapIdx a b m)) = popcountBelow N x := by
  by_cases hab : a = b
  · subst hab
    have h : (fun m => x (swapIdx a a m)) = x := by
      funext m; unfold swapIdx; by_cases h : m = a
      · rw [ite_eq_left h, h]
      · rw [ite_eq_right h, ite_eq_right h]
    rw [h]
  · rw [comp_swapIdx_eq_upd a b hab,
      popcountBelow_upd_swap N a b ha hb hab (x b) (x a),
      upd_self x a, upd_self x b]

theorem MOD_comp_swapIdx (m r N a b : Nat) (ha : a < N) (hb : b < N)
    (x : Nat → Bool) :
    MOD m r N (fun k => x (swapIdx a b k)) = MOD m r N x := by
  unfold MOD; rw [popcountBelow_comp_swapIdx N a b ha hb]

theorem swapIdx_involutive (a b m : Nat) : swapIdx a b (swapIdx a b m) = m := by
  unfold swapIdx
  by_cases hma : m = a
  · rw [ite_eq_left hma]
    by_cases hba : b = a
    · rw [ite_eq_left hba, hma, hba]
    · rw [ite_eq_right hba, ite_eq_left rfl, hma]
  · rw [ite_eq_right hma]
    by_cases hmb : m = b
    · rw [ite_eq_left hmb, ite_eq_left rfl, hmb]
    · rw [ite_eq_right hmb, ite_eq_right hma, ite_eq_right hmb]

theorem swapIdx_of_ne (a b m : Nat) (hma : m ≠ a) (hmb : m ≠ b) :
    swapIdx a b m = m := by
  simp [swapIdx, hma, hmb]

theorem swapIdx_lt_of_lt {N a b m : Nat} (ha : a < N) (hb : b < N) (hm : m < N) :
    swapIdx a b m < N := by
  unfold swapIdx
  by_cases hma : m = a
  · rw [ite_eq_left hma]; exact hb
  · rw [ite_eq_right hma]
    by_cases hmb : m = b
    · rw [ite_eq_left hmb]; exact ha
    · rw [ite_eq_right hmb]; exact hm

/-- `swapIdx n i j = n` would force `i = j`; needed to know the second
    transposition leaves `n` alone. -/
theorem swapIdx_ne (n i j : Nat) (hij : i ≠ j) : swapIdx n i j ≠ n := by
  unfold swapIdx
  by_cases hjn : j = n
  · rw [ite_eq_left hjn]; intro h; exact hij (by omega)
  · rw [ite_eq_right hjn]
    by_cases hji : j = i
    · exact absurd hji.symm hij
    · rw [ite_eq_right hji]; exact hjn

/-- Send `i |-> n` and `j |-> n+1`, as two transpositions -- the dual of
    `CircuitCanonical.moveToFront`, built the same way. -/
def moveToBack (n i j : Nat) : Nat → Nat :=
  fun m => swapIdx (n + 1) (swapIdx n i j) (swapIdx n i m)

theorem moveToBack_fst (n i j : Nat) (hij : i ≠ j) : moveToBack n i j i = n := by
  unfold moveToBack
  rw [swapIdx_other]
  have h1 : ¬ (n = n + 1) := by omega
  have h2 : ¬ (n = swapIdx n i j) := fun h => swapIdx_ne n i j hij h.symm
  exact swapIdx_of_ne (n + 1) (swapIdx n i j) n h1 h2

theorem moveToBack_snd (n i j : Nat) : moveToBack n i j j = n + 1 := by
  unfold moveToBack; rw [swapIdx_other]

theorem moveToBack_injective (n i j : Nat) {a b : Nat}
    (h : moveToBack n i j a = moveToBack n i j b) : a = b := by
  have hinv : ∀ m, swapIdx n i (swapIdx (n + 1) (swapIdx n i j)
      (moveToBack n i j m)) = m := by
    intro m
    unfold moveToBack
    rw [swapIdx_involutive, swapIdx_involutive]
  rw [← hinv a, ← hinv b, h]

/-- `MOD` does not see `moveToBack`: it is two transpositions of indices
    below the bound, and popcount survives each. -/
theorem MOD_comp_moveToBack (m r n i j : Nat) (hi : i < n + 2) (hj : j < n + 2)
    (x : Nat → Bool) :
    MOD m r (n + 2) (fun k => x (moveToBack n i j k)) = MOD m r (n + 2) x := by
  have hJ : swapIdx n i j < n + 2 := swapIdx_lt_of_lt (by omega) hi hj
  show MOD m r (n + 2)
      (fun k => (fun t => x (swapIdx (n + 1) (swapIdx n i j) t)) (swapIdx n i k)) = _
  calc
    _ = MOD m r (n + 2)
        (fun t => x (swapIdx (n + 1) (swapIdx n i j) t)) :=
      MOD_comp_swapIdx m r (n + 2) n i (by omega) hi _
    _ = MOD m r (n + 2) x :=
      MOD_comp_swapIdx m r (n + 2) (n + 1) (swapIdx n i j) (by omega) hJ x
