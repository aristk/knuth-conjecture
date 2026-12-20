import KnuthConjecture.Charts.CosetNarrowing

/-- The unit direction at `i`. -/
def unitDir (i : Nat) : Nat → Bool := fun k => decide (k = i)

/-- The directions spanning the subcube on `F`. -/
def unitDirs (F : List Nat) : List (Nat → Bool) := F.map unitDir

/-- **Nothing outside `F` is moved.** The fact `CorrectOnCoset_fix_gen`
    consumes as `hnotouch`, now immediate from the representation
    instead of from a dimension bound. -/
theorem unitDirs_notouch (F : List Nat) (x : Nat) (hx : x ∉ F) :
    ∀ d ∈ unitDirs F, d x = false := by
  intro d hd
  unfold unitDirs at hd
  obtain ⟨i, hi, hdi⟩ := List.mem_map.mp hd
  rw [← hdi]
  unfold unitDir
  have : x ≠ i := fun h => hx (h ▸ hi)
  simpa using this

/-- The unit direction at `i` moves `i` and nothing else -- so a free
    direction at `i` avoiding `j` exists whenever `i ≠ j`, which is
    §1dw's own side condition. -/
theorem unitDir_ne (i j : Nat) (hij : i ≠ j) : unitDir i j = false := by
  unfold unitDir
  have : j ≠ i := fun h => hij h.symm
  simpa using this

theorem unitDir_self (i : Nat) : unitDir i i = true := by unfold unitDir; simp
