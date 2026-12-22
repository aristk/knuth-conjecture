import KnuthConjecture.Small.L3Permute
import KnuthConjecture.Small.L4MODGraphProfile
import KnuthConjecture.Small.R1BridgeClosed

set_option autoImplicit false
namespace L4R1PairView
open R1Star

def moveToBackInv (n i j : Nat) : Nat → Nat :=
  fun t =>
    swapIdx n i
      (swapIdx (n + 1) (swapIdx n i j) t)

theorem moveToBackInv_moveToBack
    (n i j m : Nat) :
    moveToBackInv n i j (moveToBack n i j m) = m := by
  unfold moveToBackInv moveToBack
  rw [swapIdx_involutive, swapIdx_involutive]

structure MOD3PairViewData
    (r : Nat) (c : Circuit)
    (i j : Nat) where
  kind : (Nat → Bool) → SliceKind
  view : PairView c i j kind
  zL : Nat → Bool
  zM : Nat → Bool
  left : kind zL = .left
  middle : kind zM = .middle

end L4R1PairView

namespace KnuthR1PairView
open R1Star L4R1PairView

def pairKind (m r : Nat) (z : Nat → Bool) : SliceKind :=
  if popcountBelow m z % 3 = r % 3 then .left
  else if (popcountBelow m z + 1) % 3 = r % 3 then .middle
  else .right

def embed (m i j : Nat) (x y : Bool) (z : Nat → Bool) : Nat → Bool :=
  fun k => (upd (upd z m x) (m + 1) y) (moveToBack m i j k)

theorem embed_i (m i j : Nat) (hij : i ≠ j) (x y : Bool) (z : Nat → Bool) :
    embed m i j x y z i = x := by
  simp [embed, moveToBack_fst m i j hij, upd]

theorem embed_j (m i j : Nat) (x y : Bool) (z : Nat → Bool) :
    embed m i j x y z j = y := by
  simp [embed, moveToBack_snd, upd]

theorem move_off (m i j k : Nat) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    moveToBack m i j k ≠ m ∧ moveToBack m i j k ≠ m + 1 := by
  constructor
  · intro h
    exact hki (moveToBack_injective m i j (h.trans (moveToBack_fst m i j hij).symm))
  · intro h
    exact hkj (moveToBack_injective m i j (h.trans (moveToBack_snd m i j).symm))

theorem embed_off (m i j : Nat) (hij : i ≠ j) (x y x' y' : Bool)
    (z : Nat → Bool) (k : Nat) (hki : k ≠ i) (hkj : k ≠ j) :
    embed m i j x y z k = embed m i j x' y' z k := by
  obtain ⟨h0, h1⟩ := move_off m i j k hij hki hkj
  simp [embed, upd, h0, h1]

theorem embed_complete (m i j : Nat) (hij : i ≠ j) (a : Nat → Bool) :
    ∃ z, ∀ k, k ≠ i → k ≠ j → embed m i j (a i) (a j) z k = a k := by
  refine ⟨fun t => a (moveToBackInv m i j t), ?_⟩
  intro k hki hkj
  obtain ⟨h0, h1⟩ := move_off m i j k hij hki hkj
  simp [embed, upd, h0, h1, moveToBackInv_moveToBack]

/-- The extra weight is a number from 0 to 2. Exactly one of these
three weights has the required residue. -/
theorem MOD_top (m r : Nat) (x y : Bool) (z : Nat → Bool) :
    MOD 3 r (m + 2) (upd (upd z m x) (m + 1) y) =
      target (pairKind m r) x y z := by
  let bit (b : Bool) : Nat := if b then 1 else 0
  have one (b : Bool) : bit b = 1 ↔ b = true := by simp [bit]
  have zero (b : Bool) : bit b = 0 ↔ b = false := by simp [bit]
  have bound (b : Bool) : bit b ≤ 1 := by unfold bit; split <;> omega
  have hx := bound x
  have hy := bound y
  unfold MOD target pairKind
  rw [popcountBelow_two_top, Bool.eq_iff_iff, decide_eq_true_eq]
  change (popcountBelow m z + bit x + bit y) % 3 = r % 3 ↔ _
  split
  · rw [sliceF, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', ← zero, ← zero]
    omega
  · split
    · rw [sliceF, show xor x y = (x != y) from rfl, bne_iff_ne, Ne, Bool.eq_iff_iff,
        ← one, ← one]
      omega
    · rw [sliceF, Bool.and_eq_true, ← one, ← one]
      omega

/-- A prefix of ones realizes every required background weight. -/
private theorem prefix_weight (w m : Nat) :
    popcountBelow m (fun i => decide (i < w)) = min m w := by
  induction m with
  | zero => simp [popcountBelow]
  | succ m ih =>
      simp only [popcountBelow_succ, ih, decide_eq_true_eq]
      split <;> omega

theorem has_left_middle (m r : Nat) (hm : 2 ≤ m) :
    ∃ zL zM, pairKind m r zL = .left ∧ pairKind m r zM = .middle := by
  refine ⟨fun i => decide (i < r % 3), fun i => decide (i < (r + 2) % 3), ?_, ?_⟩
  · unfold pairKind
    rw [prefix_weight, Nat.min_eq_right (by omega), Nat.mod_mod, ite_eq_left rfl]
  · unfold pairKind
    rw [prefix_weight, Nat.min_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

noncomputable def of_computes (n r : Nat) (hn : 4 ≤ n) (c : Circuit)
    (hcomp : ∀ a, circuitOutput c a = MOD 3 r n a)
    {i j : Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    MOD3PairViewData r c i j := by
  let m := n - 2
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hn' : n = m + 2 := by dsimp [m]; omega
  let hex := has_left_middle m r hm
  let zL := Classical.choose hex
  let zM := Classical.choose (Classical.choose_spec hex)
  have hL := (Classical.choose_spec (Classical.choose_spec hex)).1
  have hM := (Classical.choose_spec (Classical.choose_spec hex)).2
  refine {
    kind := pairKind m r
    zL := zL
    zM := zM
    left := hL
    middle := hM
    view := {
      embed := embed m i j
      at_i := embed_i m i j hij
      at_j := embed_j m i j
      off_pair := embed_off m i j hij
      complete := embed_complete m i j hij
      computes := ?_ } }
  intro x y z
  rw [hcomp, hn']
  exact (MOD_comp_moveToBack 3 r m i j (by omega) (by omega)
    (upd (upd z m x) (m + 1) y)).trans (MOD_top m r x y z)

end KnuthR1PairView
