import KnuthConjecture.Small.KnuthMenuLemmas

set_option autoImplicit false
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

theorem MOD_top (m r : Nat) (x y : Bool) (z : Nat → Bool) :
    MOD 3 r (m + 2) (upd (upd z m x) (m + 1) y) =
      target (pairKind m r) x y z := by
  unfold MOD target
  rw [popcountBelow_two_top]
  by_cases h0 : popcountBelow m z % 3 = r % 3
  · have h1 := mod3_cycle0_ne_cycle1 _ _ h0
    have h2 := mod3_cycle0_ne_cycle2 _ _ h0
    cases x <;> cases y <;> simp [pairKind, h0, h1, h2, sliceF]
  · by_cases h1 : (popcountBelow m z + 1) % 3 = r % 3
    · have h2 := mod3_cycle1_ne_cycle2 _ _ h1
      cases x <;> cases y <;> simp [pairKind, h0, h1, h2, sliceF]
    · have h2 := mod3_cycle2_of_not_cycle0_not_cycle1 _ _ h0 h1
      cases x <;> cases y <;> simp [pairKind, h0, h1, h2, sliceF]

theorem popcount_bits2 (m : Nat) (hm : 2 ≤ m) (a b : Bool) :
    popcountBelow m (bits2 a b) = (if a then 1 else 0) + (if b then 1 else 0) := by
  have heq : bits2 a b = upd (upd (fun _ => false) 0 a) 1 b := by
    funext k
    cases k with
    | zero => simp [bits2, upd]
    | succ k => cases k <;> simp [bits2, upd]
  rw [heq]
  have h0 := popcountBelow_upd_lt m 0 (by omega) a (fun _ => false)
  have h1 := popcountBelow_upd_lt m 1 (by omega) b (upd (fun _ => false) 0 a)
  simp [KnuthMenuLemmas.popcountBelow_false, upd] at h0 h1
  omega

theorem has_left_middle (m r : Nat) (hm : 2 ≤ m) :
    ∃ zL zM, pairKind m r zL = .left ∧ pairKind m r zM = .middle := by
  have hr : r % 3 < 3 := Nat.mod_lt _ (by omega)
  have hcases : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hcases with h | h | h
  · exact ⟨bits2 false false, bits2 true true,
      by simp [pairKind, popcount_bits2 m hm, h],
      by simp [pairKind, popcount_bits2 m hm, h]⟩
  · exact ⟨bits2 true false, bits2 false false,
      by simp [pairKind, popcount_bits2 m hm, h],
      by simp [pairKind, popcount_bits2 m hm, h]⟩
  · exact ⟨bits2 true true, bits2 true false,
      by simp [pairKind, popcount_bits2 m hm, h],
      by simp [pairKind, popcount_bits2 m hm, h]⟩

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
