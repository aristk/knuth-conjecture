import KnuthConjecture.Network.PositiveSum

set_option autoImplicit false

/-! # Changing from an outside bit to its XOR with a data bit -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

def changeBit (t : Quint) : Quint := (xor (Q t) (F t),t.2)

private theorem majority_law (x y z : Bool) :
    major (!x) y z = if agree3 x y z then x else !x := by
  by_cases e : y = z
  · subst z
    by_cases h : x = y
    · subst y
      cases x <;> rfl
    rw [Bool.eq_not_of_ne h]
    cases y <;> rfl
  rw [Bool.eq_not_of_ne e]
  cases z <;> simp [major,agree3]

private theorem not_num (x : Bool) : (!x).toNat = 1 - x.toNat := by cases x <;> rfl

private theorem left_cell (v x y z : Bool) :
    pos false (x,v,x,y,z) = Switches.left (v,x,y,z) := by
  unfold pos
  rw [score,fourSum.positive]
  change _ = (v == major (!x) y z)
  rw [majority_law]
  generalize agree3 x y z = k
  rw [Bool.eq_iff_iff]
  have hx := Bool.toNat_le x
  have := Bool.toNat_le v
  cases k <;> simp [sign_num,num_eq v,not_num] <;> omega

private theorem right_cell (v x y z : Bool) :
    pos false (!x,v,x,y,z) = Switches.right (v,x,y,z) := by
  unfold pos
  rw [score,fourSum.positive]
  change _ = ((v == x) && !agree3 x y z)
  rw [signZ_not]
  generalize agree3 x y z = k
  rw [Bool.eq_iff_iff]
  have hx := Bool.toNat_le x
  have := Bool.toNat_le v
  cases k <;> simp [sign_num,num_eq v] <;> omega

private theorem main_cell (v x y z : Bool) :
    pos true (x,v,x,y,z) = Switches.main (v,x,y,z) := by
  unfold pos
  rw [score,fourSum.positive]
  change _ = (!v && major (!x) y z)
  rw [majority_law]
  generalize agree3 x y z = k
  rw [Bool.eq_iff_iff]
  have hx := Bool.toNat_le x
  have := Bool.toNat_le v
  cases k <;> simp [sign_num] <;> simp only [num_eq v,num_eq x,Bool.toNat_true,Bool.toNat_false] <;> omega

private theorem other_cell (v x y z : Bool) :
    pos true (!x,v,x,y,z) = Switches.side (v,x,y,z) := by
  have gate : (x && !(y && z)) = (x && !agree3 x y z) := by
    cases x
    · rfl
    simp [agree3]
    cases y <;> simp
  unfold pos
  rw [score,fourSum.positive]
  change _ = (if v then agree3 x y z else x && !(y && z))
  rw [gate,signZ_not]
  generalize agree3 x y z = t
  rw [Bool.eq_iff_iff]
  have hx := Bool.toNat_le x
  have := Bool.toNat_le v
  cases t <;> simp [sign_num] <;> simp only [num_eq v,num_eq x,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem changed_price (c) : Lower (pos c) (pair xor Q F :: V :: data) 7 := by
  have labels : pull changeBit (pair xor Q F :: V :: data) = quint := by
    have e : pair xor Q F ∘ changeBit = Q := by
      funext t
      simp [pair,Q,F,changeBit]
    change (pair xor Q F ∘ changeBit) :: pull changeBit (V :: data) = _
    rw [e]
    rfl
  apply Lower.of_pull changeBit
  rw [labels]
  cases c
  · have eq : pos false ∘ changeBit = Switches.mixed := by
      funext ⟨d,v,x,y,z⟩
      change pos false (xor d x,v,x,y,z) = _
      cases d
      · rw [Bool.false_xor];exact left_cell _ _ _ _
      rw [Bool.true_xor];exact right_cell _ _ _ _
    rw [eq]
    exact Switches.mixed_price
  have eq : pos true ∘ changeBit = Switches.two := by
    funext ⟨d,v,x,y,z⟩
    change pos true (xor d x,v,x,y,z) = _
    cases d
    · rw [Bool.false_xor];exact main_cell _ _ _ _
    rw [Bool.true_xor];exact other_cell _ _ _ _
  rw [eq]
  exact Switches.seven

#print axioms changed_price

end KnuthNet.Restriction.Block
