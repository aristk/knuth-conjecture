import KnuthConjecture.Charts.V11over4Characters
import KnuthConjecture.Charts.V11over4Skeleton

open ValidateWeightedGENormalization (referencesInput)

theorem boolLinear_pair114 (t z : Nat) : BoolLinearForm (fun v : Nat → Bool => xor (v t) (v z)) := by
  constructor
  · simp
  · intro x y
    simp only [xorDir]
    rw [Bool.xor_assoc, Bool.xor_left_comm (y t), ← Bool.xor_assoc (x t) (x z)]
