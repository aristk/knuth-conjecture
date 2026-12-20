import KnuthConjecture.Foundations.GateEliminationBasic
import KnuthConjecture.Foundations.ModInSkn

namespace L3

def input3 (a b c : Bool) : Nat → Bool
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => false

theorem mod3_3_hindep (r : Nat) :
    ∀ x y : Nat → Bool,
      (∀ k ∈ ([0, 1, 2] : List Nat), x k = y k) →
        MOD 3 r 3 x = MOD 3 r 3 y := by
  intro x y h
  unfold MOD popcountBelow
  apply decide_eq_decide.mpr
  rw [List.countP_congr]
  intro k hk
  have hklt : k < 3 := by simpa using hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have hxy : x k = y k := h k (by simpa using hk')
  simp [hxy]

end L3
