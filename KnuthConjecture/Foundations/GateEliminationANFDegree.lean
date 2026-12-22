import KnuthConjecture.Foundations.GateEliminationDegreeBound

/-- A term's own Boolean value at `x` -- matches `HasDegLE`'s internal
    `t.all (fun i => x i)` shape exactly. -/
def termVal (t : List Nat) (x : Nat → Bool) : Bool := t.all (fun i => x i)

theorem termVal_updAt_not_mem (t : List Nat) (i : Nat) (x : Nat → Bool) (v : Bool) (h : i ∉ t) :
    termVal t (updAt x i v) = termVal t x := by
  unfold termVal
  induction t with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [List.all_cons, ih h.2]
    congr 1
    show (if a = i then v else x a) = x a
    have hai : a ≠ i := Ne.symm h.1
    simp [hai]

theorem termVal_updAt_mem_false (t : List Nat) (i : Nat) (x : Nat → Bool) (h : i ∈ t) :
    termVal t (updAt x i false) = false := by
  unfold termVal
  induction t with
  | nil => simp at h
  | cons a rest ih =>
    by_cases hai : a = i
    · subst hai
      simp only [List.all_cons, updAt]
      simp
    · have hmem : i ∈ rest := by
        rcases List.mem_cons.mp h with heq | hmem
        · exact absurd heq.symm hai
        · exact hmem
      simp only [List.all_cons, ih hmem]
      simp

theorem termVal_updAt_mem_true_filter (t : List Nat) (i : Nat) (x : Nat → Bool) (h : i ∈ t) :
    termVal t (updAt x i true) = termVal (t.filter (fun k => !decide (k = i))) x := by
  unfold termVal
  induction t with
  | nil => simp at h
  | cons a rest ih =>
    by_cases hai : a = i
    · subst hai
      by_cases harest : a ∈ rest
      · have step := ih harest
        simp only [List.filter_cons, decide_true, Bool.not_true, ite_eq_right (by simp : ¬ (false = true))]
        simp only [List.all_cons, updAt]
        simp
      · have step2 : rest.all (fun i => updAt x a true i) = rest.all (fun i => x i) :=
          termVal_updAt_not_mem rest a x true harest
        simp only [List.filter_cons, decide_true, Bool.not_true, ite_eq_right (by simp : ¬ (false = true))]
        simp only [List.all_cons, updAt]
        simp
    · have hmem : i ∈ rest := by
        rcases List.mem_cons.mp h with rfl | hmem
        · exact absurd rfl hai
        · exact hmem
      have step := ih hmem
      simp only [List.filter_cons, decide_eq_false_iff_not.mpr hai, Bool.not_false]
      simp only [List.all_cons, updAt]
      simp [hai]

/-- The Möbius/finite-difference "top coefficient over `range n`" of `f`:
    XOR of `f` over all `2^n` boolean assignments to coordinates `0..n-1`
    (holding everything else at `false`). Recursively peels off the
    highest coordinate at each step. -/
def topCoeff (f : (Nat → Bool) → Bool) : Nat → Bool
  | 0 => f (fun _ => false)
  | n+1 => xor (topCoeff (fun x => f (updAt x n true)) n) (topCoeff (fun x => f (updAt x n false)) n)

theorem topCoeff_const_false : ∀ n, topCoeff (fun _ => false) n = false := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => show xor (topCoeff (fun _ => false) n) (topCoeff (fun _ => false) n) = false; rw [ih]; rfl

/-- `topCoeff` is XOR-linear -- the discrete-derivative operator
    distributes over XOR at every level of the recursion. -/
theorem topCoeff_xor (f g : (Nat → Bool) → Bool) :
    ∀ n, topCoeff (fun x => xor (f x) (g x)) n = xor (topCoeff f n) (topCoeff g n) := by
  intro n
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    show xor (topCoeff (fun x => xor (f (updAt x n true)) (g (updAt x n true))) n)
      (topCoeff (fun x => xor (f (updAt x n false)) (g (updAt x n false))) n) =
      xor (xor (topCoeff (fun x => f (updAt x n true)) n) (topCoeff (fun x => f (updAt x n false)) n))
        (xor (topCoeff (fun x => g (updAt x n true)) n) (topCoeff (fun x => g (updAt x n false)) n))
    rw [ih (fun x => f (updAt x n true)) (fun x => g (updAt x n true)),
        ih (fun x => f (updAt x n false)) (fun x => g (updAt x n false))]
    generalize topCoeff (fun x => f (updAt x n true)) n = A
    generalize topCoeff (fun x => f (updAt x n false)) n = B
    generalize topCoeff (fun x => g (updAt x n true)) n = C
    generalize topCoeff (fun x => g (updAt x n false)) n = D
    cases A <;> cases B <;> cases C <;> cases D <;> rfl

/-- `topCoeff` distributes over a `foldr`-xor of terms -- lets us
    connect `topCoeff` of a `HasDegLE` witness to the per-term
    coefficients. -/
theorem topCoeff_foldr_xor (terms : List (List Nat)) (tv : List Nat → (Nat → Bool) → Bool) :
    ∀ n, topCoeff (fun x => terms.foldr (fun t acc => xor (tv t x) acc) false) n
      = terms.foldr (fun t acc => xor (topCoeff (tv t) n) acc) false := by
  intro n
  induction terms with
  | nil => show topCoeff (fun _ => false) n = false; exact topCoeff_const_false n
  | cons t rest ih =>
    show topCoeff (fun x => xor (tv t x) (rest.foldr (fun t acc => xor (tv t x) acc) false)) n
      = xor (topCoeff (tv t) n) (rest.foldr (fun t acc => xor (topCoeff (tv t) n) acc) false)
    rw [topCoeff_xor (tv t) (fun x => rest.foldr (fun t acc => xor (tv t x) acc) false) n, ih]

/-- **Pigeonhole.** A list shorter than `n` cannot contain every index
    below `n`. -/
theorem list_missing_of_length_lt (n : Nat) : ∀ (t : List Nat), t.length < n → ∃ j, j < n ∧ j ∉ t := by
  induction n with
  | zero => intro t h; omega
  | succ n ih =>
    intro t h
    by_cases hn : n ∈ t
    · have heq := List.length_erase_of_mem hn
      have hpos : 0 < t.length := List.length_pos_of_mem hn
      have hlen : (t.erase n).length < n := by omega
      obtain ⟨j, hj, hjt⟩ := ih (t.erase n) hlen
      refine ⟨j, by omega, ?_⟩
      intro hmem
      have hjn : j ≠ n := by omega
      exact hjt (List.mem_erase_of_ne hjn |>.mpr hmem)
    · exact ⟨n, by omega, hn⟩

/-- **Vanishing lemma.** If `t` misses some index `j < n`, the term's
    contribution to the top-`n` coefficient is zero -- the standard
    "non-full monomials sum to zero over the whole cube" fact, proved by
    induction on `n` (with `t` re-generalized at every level, since the
    inductive step needs to apply the IH to a FILTERED term, not the
    original `t`), peeling off the top coordinate at each level. -/
theorem topCoeff_termVal_false_of_missing :
    ∀ n (t : List Nat), (∃ j, j < n ∧ j ∉ t) → topCoeff (termVal t) n = false := by
  intro n
  induction n with
  | zero => intro t ⟨j, hj, _⟩; omega
  | succ n ih =>
    intro t ⟨j, hj, hjt⟩
    show xor (topCoeff (fun x => termVal t (updAt x n true)) n)
      (topCoeff (fun x => termVal t (updAt x n false)) n) = false
    by_cases hn : n ∈ t
    · have hjn : j < n := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact h
        · exact absurd (h ▸ hn) hjt
      have heqfalse : (fun x => termVal t (updAt x n false)) = (fun _ : Nat → Bool => false) := by
        funext x; exact termVal_updAt_mem_false t n x hn
      have heqtrue : (fun x => termVal t (updAt x n true)) = (fun x => termVal (t.filter (fun k => !decide (k = n))) x) := by
        funext x; exact termVal_updAt_mem_true_filter t n x hn
      rw [heqfalse, heqtrue, topCoeff_const_false]
      have hjfilt : j ∉ t.filter (fun k => !decide (k = n)) := by
        intro hmem
        exact hjt (List.mem_filter.mp hmem).1
      rw [ih (t.filter (fun k => !decide (k = n))) ⟨j, hjn, hjfilt⟩]
      rfl
    · have heq : (fun x => termVal t (updAt x n true)) = (fun x => termVal t (updAt x n false)) := by
        funext x
        rw [termVal_updAt_not_mem t n x true hn, termVal_updAt_not_mem t n x false hn]
      rw [heq]
      exact Bool.xor_self _
