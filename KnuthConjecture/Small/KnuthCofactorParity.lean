import KnuthConjecture.Small.KnuthMenuLemmas

set_option autoImplicit false
namespace KnuthCofactorParity

def flipBelow (n : Nat) (mask x : Nat → Bool) : Nat → Bool :=
  fun i => if i < n then xor (x i) (mask i) else x i

theorem flipBelow_upd (n : Nat) (mask x : Nat → Bool) (b : Bool) :
    flipBelow (n + 1) mask (updAt x n b) = updAt (flipBelow n mask x) n (xor b (mask n)) := by
  funext i
  by_cases hi : i = n
  · subst i; simp [flipBelow, updAt]
  · have he : i < n + 1 ↔ i < n := by omega
    simp [flipBelow, updAt, hi, he]

/-- The full ANF coefficient is invariant under any collection of input
negations. Induction on the number of variables, not cube enumeration. -/
theorem topCoeff_flipBelow (n : Nat) (f : (Nat → Bool) → Bool) (mask : Nat → Bool) :
    topCoeff (fun x => f (flipBelow n mask x)) n = topCoeff f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change xor (topCoeff (fun x => f (flipBelow (n + 1) mask (updAt x n true))) n)
      (topCoeff (fun x => f (flipBelow (n + 1) mask (updAt x n false))) n) = _
    simp only [flipBelow_upd]
    rw [ih (fun x => f (updAt x n (xor true (mask n)))),
      ih (fun x => f (updAt x n (xor false (mask n))))]
    cases mask n <;> simp [topCoeff, Bool.xor_comm]

theorem topCoeff_const (n : Nat) (hn : 0 < n) (b : Bool) :
    topCoeff (fun _ => b) n = false := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [topCoeff]

/-- Explicit residue formula for MOD₃'s top coefficient, from its
two-term recurrence. -/
theorem TR_residue (n : Nat) (hn : 0 < n) (r : Nat) :
    TR r n = decide ((n + r) % 3 ≠ 0) := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    by_cases hzero : n = 0
    · subst n
      rw [TR_succ]
      have base (s : Nat) : TR s 0 = decide (0 = s % 3) := rfl
      rw [base, base]
      have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      have hnext : (r + 2) % 3 = (r % 3 + 2) % 3 := by omega
      have hsum : (0 + 1 + r) % 3 = (1 + r % 3) % 3 := by omega
      rw [hsum, hnext]
      rcases hr with hr | hr | hr <;> simp [hr]
    · rw [TR_succ, ih (by omega), ih (by omega)]
      have hshift : (n + (r + 2) % 3) % 3 = ((n + r) % 3 + 2) % 3 := by omega
      have hnext : (n + 1 + r) % 3 = ((n + r) % 3 + 1) % 3 := by omega
      have hr : (n + r) % 3 = 0 ∨ (n + r) % 3 = 1 ∨ (n + r) % 3 = 2 := by omega
      rw [hshift, hnext]
      rcases hr with hr | hr | hr <;> simp [hr]

end KnuthCofactorParity
