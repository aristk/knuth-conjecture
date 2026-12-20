import KnuthConjecture.Foundations.GMOD3

/-- The point set of the coset `(x0, D)`. -/
def CosetPts (x0 : Nat → Bool) (D : List (Nat → Bool)) : (Nat → Bool) → Prop :=
  fun y => ∃ mask : List Bool, y = fun i => xor (x0 i) (spanShift D mask i)

/-- `CorrectOnCoset` is exactly "correct at every point of the coset". -/
theorem CorrectOnCoset_iff_pts (sign : Nat → Bool) (r : Nat) (S : List Nat) (c : Circuit)
    (x0 : Nat → Bool) (D : List (Nat → Bool)) :
    CorrectOnCoset sign r S c x0 D ↔
      ∀ y, CosetPts x0 D y → circuitOutput c y = GMOD3 sign r S y := by
  constructor
  · intro h y hy
    obtain ⟨mask, hmask⟩ := hy
    rw [hmask]; exact h mask
  · intro h mask
    exact h _ ⟨mask, rfl⟩

/-- **Correctness transports along containment.** A narrowed coset is a
    weaker demand -- the whole point of the interface. -/
theorem CorrectOnCoset_of_subset (sign : Nat → Bool) (r : Nat) (S : List Nat) (c : Circuit)
    (x0 x0' : Nat → Bool) (D D' : List (Nat → Bool))
    (hsub : ∀ y, CosetPts x0' D' y → CosetPts x0 D y)
    (hcorrect : CorrectOnCoset sign r S c x0 D) :
    CorrectOnCoset sign r S c x0' D' := by
  rw [CorrectOnCoset_iff_pts]
  intro y hy
  exact (CorrectOnCoset_iff_pts sign r S c x0 D).mp hcorrect y (hsub y hy)
