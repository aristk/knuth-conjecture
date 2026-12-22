import KnuthConjecture.Network.QuartetCodes

set_option autoImplicit false

/-! # Sensitive edges of a quartet

When two bits have XOR d, the other two bits of a quartet of parity d
coincide. Changing both changes the sum by four. Any pair of signals
determining the sum must therefore change on this edge.
-/

namespace KnuthChart

variable {F G : CodeBit} {d i j q : Bool}

theorem fourth_left (h : xor j q = d) (i : Bool) : fourth d i j q = i := by
  rw [fourth, h, Bool.xor_left_comm d, Bool.xor_self, Bool.xor_false]

theorem fourth_middle (h : xor i q = d) (j : Bool) : fourth d i j q = j := by
  rw [fourth, Bool.xor_left_comm i, h, Bool.xor_left_comm d, Bool.xor_self, Bool.xor_false]

theorem fourth_right (h : xor i j = d) (q : Bool) : fourth d i j q = q := by
  rw [fourth, ← Bool.xor_assoc i, h, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem Distinguishes.left (h : Distinguishes d F G) (e : xor j q = d)
    (f : F false j q = F true j q) (g : G false j q = G true j q) : False := by
  have eq := h _ _ _ _ _ _ f g
  rw [fourSum, fourSum, fourth_left e, fourth_left e] at eq
  have hp : signZ false = 1 := rfl
  have hn : signZ true = -1 := rfl
  omega

theorem Distinguishes.middle (h : Distinguishes d F G) (e : xor i q = d)
    (f : F i false q = F i true q) (g : G i false q = G i true q) : False := by
  have eq := h _ _ _ _ _ _ f g
  rw [fourSum, fourSum, fourth_middle e, fourth_middle e] at eq
  have hp : signZ false = 1 := rfl
  have hn : signZ true = -1 := rfl
  omega

theorem Distinguishes.right (h : Distinguishes d F G) (e : xor i j = d)
    (f : F i j false = F i j true) (g : G i j false = G i j true) : False := by
  have eq := h _ _ _ _ _ _ f g
  rw [fourSum, fourSum, fourth_right e, fourth_right e] at eq
  have hp : signZ false = 1 := rfl
  have hn : signZ true = -1 := rfl
  omega

/-- Keeping j fixed, changing i and q from 00 to 11 leaves the fourth
    bit unchanged and changes the sum by four. -/
theorem Distinguishes.diagonal (h : Distinguishes d F G) (j : Bool)
    (f : F false j false = F true j true) (g : G false j false = G true j true) : False := by
  have eq := h _ _ _ _ _ _ f g
  have same : fourth d true j true = fourth d false j false := by simp [fourth]
  rw [fourSum, fourSum, same] at eq
  have hp : signZ false = 1 := rfl
  have hn : signZ true = -1 := rfl
  omega

/-- An AND of two literals can distinguish 00 from 11 exactly
    when both literals have the same phase. -/
theorem Distinguishes.paired {a b c e : Bool}
    (h : Distinguishes d
      (fun i j q => xor a q && xor b (fourth d i j q))
      (fun i j _ => xor c i && xor e j)) : a = b ∧ c = e := by
  constructor
  · apply Classical.byContradiction
    intro ne
    have eq : xor false d = d := Bool.false_xor _
    exact h.right eq (by
      rw [fourth_right eq, fourth_right eq, Bool.eq_not_of_ne ne]
      simp) rfl
  apply Classical.byContradiction
  intro ne
  have same : fourth d false false false = fourth d true true false := by simp [fourth]
  have sum := h false false false true true false (by simp only [same])
    (by simp [Bool.eq_not_of_ne ne])
  rw [fourSum, fourSum, same] at sum
  have hp : signZ false = 1 := rfl
  have hn : signZ true = -1 := rfl
  omega

end KnuthChart
