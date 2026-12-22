import KnuthConjecture.Charts.InvariantRecursionBelow
import KnuthConjecture.Charts.SubCosetTriple

open ValidateWeightedGENormalization

/-- The full-dimension direction list over a universe of `n`. -/
def fullDirs (n : Nat) : List (Nat → Bool) := unitDirs (List.range n)

/-- **Every point agreeing with `x0` off `F` IS a coset point.** The
    mask is the pointwise difference, and `spanShift_unitDirs_map`
    (§1eq) evaluates it. -/
theorem subCoset_point_exists (x0 y : Nat → Bool) (F : List Nat) (hnd : F.Nodup)
    (hy : ∀ i, i ∉ F → y i = x0 i) :
    ∃ mask, (fun i => xor (x0 i) (spanShift (unitDirs F) mask i)) = y := by
  refine ⟨F.map (fun t => xor (x0 t) (y t)), funext (fun i => ?_)⟩
  rw [spanShift_unitDirs_map F hnd (fun t => xor (x0 t) (y t)) i]
  by_cases hi : i ∈ F
  · rw [ite_eq_left hi]
    cases hx : x0 i <;> cases hyi : y i <;> rfl
  · rw [ite_eq_right hi, hy i hi]
    cases hx : x0 i <;> rfl
