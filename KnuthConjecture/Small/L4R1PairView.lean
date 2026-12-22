import KnuthConjecture.Small.L3Permute
import KnuthConjecture.Small.L4MODGraphProfile
import KnuthConjecture.Small.R1BridgeClosed

set_option autoImplicit false
namespace L4R1PairView
open R1Star

def bits2 (b0 b1 : Bool) : Nat → Bool
  | 0 => b0
  | 1 => b1
  | _ => false

def pairKind2 (r : Nat) (z : Nat → Bool) : SliceKind :=
  let k := popcountBelow 2 z
  if k % 3 = r % 3 then
    .left
  else if (k + 1) % 3 = r % 3 then
    .middle
  else
    .right

def moveToBackInv (n i j : Nat) : Nat → Nat :=
  fun t =>
    swapIdx n i
      (swapIdx (n + 1) (swapIdx n i j) t)

theorem moveToBackInv_moveToBack
    (n i j m : Nat) :
    moveToBackInv n i j (moveToBack n i j m) = m := by
  unfold moveToBackInv moveToBack
  rw [swapIdx_involutive, swapIdx_involutive]

theorem moveToBack_ne_fst
    (i j k : Nat)
    (hij : i ≠ j)
    (hki : k ≠ i) :
    moveToBack 2 i j k ≠ 2 := by
  intro h
  have hi := moveToBack_fst 2 i j hij
  have hk :
      moveToBack 2 i j k =
        moveToBack 2 i j i := by
    rw [h, hi]
  exact hki (moveToBack_injective 2 i j hk)

theorem moveToBack_ne_snd
    (i j k : Nat)
    (hkj : k ≠ j) :
    moveToBack 2 i j k ≠ 3 := by
  intro h
  have hj := moveToBack_snd 2 i j
  have hk :
      moveToBack 2 i j k =
        moveToBack 2 i j j := by
    rw [h, hj]
  exact hkj (moveToBack_injective 2 i j hk)

def pairEmbed
    (i j : Nat)
    (x y : Bool)
    (z : Nat → Bool) :
    Nat → Bool :=
  fun k =>
    (upd (upd z 2 x) 3 y)
      (moveToBack 2 i j k)

theorem pairEmbed_at_i
    (i j : Nat)
    (hij : i ≠ j)
    (x y : Bool)
    (z : Nat → Bool) :
    pairEmbed i j x y z i = x := by
  unfold pairEmbed
  rw [moveToBack_fst 2 i j hij]
  simp [upd]

theorem pairEmbed_at_j
    (i j : Nat)
    (x y : Bool)
    (z : Nat → Bool) :
    pairEmbed i j x y z j = y := by
  unfold pairEmbed
  rw [moveToBack_snd 2 i j]
  simp [upd]

theorem pairEmbed_off_pair
    (i j : Nat)
    (hij : i ≠ j)
    (x y x' y' : Bool)
    (z : Nat → Bool)
    (k : Nat)
    (hki : k ≠ i)
    (hkj : k ≠ j) :
    pairEmbed i j x y z k =
      pairEmbed i j x' y' z k := by
  unfold pairEmbed
  have h2 :
      moveToBack 2 i j k ≠ 2 :=
    moveToBack_ne_fst i j k hij hki
  have h3 :
      moveToBack 2 i j k ≠ 3 :=
    moveToBack_ne_snd i j k hkj
  simp [upd, h2, h3]

theorem pairEmbed_complete
    (i j : Nat)
    (hij : i ≠ j)
    (a : Nat → Bool) :
    ∃ z : Nat → Bool,
      ∀ k, k ≠ i → k ≠ j →
        pairEmbed i j (a i) (a j) z k =
          a k := by
  let z : Nat → Bool :=
    fun t => a (moveToBackInv 2 i j t)
  refine ⟨z, ?_⟩
  intro k hki hkj
  unfold pairEmbed
  have h2 :
      moveToBack 2 i j k ≠ 2 :=
    moveToBack_ne_fst i j k hij hki
  have h3 :
      moveToBack 2 i j k ≠ 3 :=
    moveToBack_ne_snd i j k hkj
  simp only [upd]
  rw [ite_eq_right h3, ite_eq_right h2]
  change
    a (moveToBackInv 2 i j
      (moveToBack 2 i j k)) = a k
  rw [moveToBackInv_moveToBack]

theorem mod3_cycle0_ne_cycle1
    (k r : Nat)
    (h0 : k % 3 = r % 3) :
    (k + 1) % 3 ≠ r % 3 := by omega

theorem mod3_cycle0_ne_cycle2
    (k r : Nat)
    (h0 : k % 3 = r % 3) :
    (k + 2) % 3 ≠ r % 3 := by omega

theorem mod3_cycle1_ne_cycle2
    (k r : Nat)
    (h1 : (k + 1) % 3 = r % 3) :
    (k + 2) % 3 ≠ r % 3 := by omega

theorem mod3_cycle2_of_not_cycle0_not_cycle1
    (k r : Nat)
    (h0 : k % 3 ≠ r % 3)
    (h1 : (k + 1) % 3 ≠ r % 3) :
    (k + 2) % 3 = r % 3 := by omega

theorem MOD_pair_top_eq_target
    (r : Nat)
    (x y : Bool)
    (z : Nat → Bool) :
    MOD 3 r 4 (upd (upd z 2 x) 3 y) =
      target (pairKind2 r) x y z := by
  have hcount :=
    popcountBelow_two_top 2 x y z
  have h4 : 2 + 2 = 4 := by omega
  rw [h4] at hcount
  let k := popcountBelow 2 z
  have hcount' :
      popcountBelow 4
          (upd (upd z 2 x) 3 y) =
        k +
          (if x then 1 else 0) +
          (if y then 1 else 0) := by
    simpa [k] using hcount
  unfold MOD target
  rw [hcount']
  by_cases h0 : k % 3 = r % 3
  · have h1 :
        (k + 1) % 3 ≠ r % 3 :=
      mod3_cycle0_ne_cycle1 k r h0
    have h2 :
        (k + 2) % 3 ≠ r % 3 :=
      mod3_cycle0_ne_cycle2 k r h0
    cases x <;> cases y <;>
      simp [pairKind2, k, h0, h1, h2, sliceF]
  · by_cases h1 : (k + 1) % 3 = r % 3
    · have h2 :
          (k + 2) % 3 ≠ r % 3 :=
        mod3_cycle1_ne_cycle2 k r h1
      cases x <;> cases y <;>
        simp [pairKind2, k, h0, h1, h2, sliceF]
    · have h2 :
          (k + 2) % 3 = r % 3 :=
        mod3_cycle2_of_not_cycle0_not_cycle1
          k r h0 h1
      cases x <;> cases y <;>
        simp [pairKind2, k, h0, h1, h2, sliceF]

theorem MOD_pairEmbed_eq_target
    (r i j : Nat)
    (hi : i < 4)
    (hj : j < 4)
    (x y : Bool)
    (z : Nat → Bool) :
    MOD 3 r 4 (pairEmbed i j x y z) =
      target (pairKind2 r) x y z := by
  unfold pairEmbed
  have hperm :=
    MOD_comp_moveToBack
      3 r 2 i j hi hj
      (upd (upd z 2 x) 3 y)
  have htop :=
    MOD_pair_top_eq_target r x y z
  exact hperm.trans htop

theorem pairKind2_has_left_middle
    (r : Nat)
    (hr : r < 3) :
    ∃ zL zM : Nat → Bool,
      pairKind2 r zL = .left ∧
      pairKind2 r zM = .middle := by
  cases r with
  | zero =>
      exact
        ⟨bits2 false false,
          bits2 true true,
          by decide,
          by decide⟩
  | succ r =>
      cases r with
      | zero =>
          exact
            ⟨bits2 true false,
              bits2 false false,
              by decide,
              by decide⟩
      | succ r =>
          cases r with
          | zero =>
              exact
                ⟨bits2 true true,
                  bits2 true false,
                  by decide,
                  by decide⟩
          | succ r =>
              omega

structure MOD3PairViewData
    (r : Nat) (c : Circuit)
    (i j : Nat) where
  kind : (Nat → Bool) → SliceKind
  view : PairView c i j kind
  zL : Nat → Bool
  zM : Nat → Bool
  left : kind zL = .left
  middle : kind zM = .middle

noncomputable def MOD3PairViewData.of_computes
    (r : Nat)
    (hr : r < 3)
    (c : Circuit)
    (hcomp :
      ∀ a : Nat → Bool,
        circuitOutput c a = MOD 3 r 4 a)
    {i j : Nat}
    (hi : i < 4)
    (hj : j < 4)
    (hij : i ≠ j) :
    MOD3PairViewData r c i j :=
  let hcases :=
    pairKind2_has_left_middle r hr
  let zL := Classical.choose hcases
  let hcases' := Classical.choose_spec hcases
  let zM := Classical.choose hcases'
  let hkind := Classical.choose_spec hcases'
  let V : PairView c i j (pairKind2 r) :=
    {
      embed := pairEmbed i j
      at_i := by
        intro x y z
        exact pairEmbed_at_i i j hij x y z
      at_j := by
        intro x y z
        exact pairEmbed_at_j i j x y z
      off_pair := by
        intro x y x' y' z k hki hkj
        exact
          pairEmbed_off_pair
            i j hij x y x' y' z k hki hkj
      computes := by
        intro x y z
        rw [hcomp]
        exact MOD_pairEmbed_eq_target
          r i j hi hj x y z
      complete := by
        intro a
        exact pairEmbed_complete i j hij a
    }
  {
    kind := pairKind2 r
    view := V
    zL := zL
    zM := zM
    left := hkind.1
    middle := hkind.2
  }

end L4R1PairView
