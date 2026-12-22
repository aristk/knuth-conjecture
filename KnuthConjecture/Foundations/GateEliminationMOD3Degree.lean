import KnuthConjecture.Foundations.GateEliminationANFDegree

theorem MOD_updAt_true (m r : Nat) (x : Nat → Bool) :
    MOD 3 r (m+1) (updAt x m true) = MOD 3 ((r+2)%3) m x := by
  show MOD 3 r (m+1) (upd x m true) = MOD 3 ((r+2)%3) m x
  unfold MOD
  rw [popcountBelow_succ]
  have hxm : upd x m true m = true := by simp [upd]
  rw [hxm]
  have hpc : popcountBelow m (upd x m true) = popcountBelow m x :=
    popcountBelow_upd_ge m m (by omega) true x
  rw [hpc]
  simp only [ite_true]
  apply decide_eq_decide.mpr
  omega

theorem MOD_updAt_false (m r : Nat) (x : Nat → Bool) :
    MOD 3 r (m+1) (updAt x m false) = MOD 3 r m x := by
  show MOD 3 r (m+1) (upd x m false) = MOD 3 r m x
  unfold MOD
  rw [popcountBelow_succ]
  have hxm : upd x m false m = false := by simp [upd]
  rw [hxm]
  have hpc : popcountBelow m (upd x m false) = popcountBelow m x :=
    popcountBelow_upd_ge m m (by omega) false x
  rw [hpc]
  simp

/-- The top coefficient of `MOD_3^m_r`, over its own `m` variables. -/
def TR (r m : Nat) : Bool := topCoeff (MOD 3 r m) m

theorem TR_succ (r m : Nat) : TR r (m+1) = xor (TR ((r+2)%3) m) (TR r m) := by
  show topCoeff (MOD 3 r (m+1)) (m+1) = xor (topCoeff (MOD 3 ((r+2)%3) m) m) (topCoeff (MOD 3 r m) m)
  show xor (topCoeff (fun x => MOD 3 r (m+1) (updAt x m true)) m)
    (topCoeff (fun x => MOD 3 r (m+1) (updAt x m false)) m) = _
  have h1 : (fun x => MOD 3 r (m+1) (updAt x m true)) = MOD 3 ((r+2)%3) m := by
    funext x; exact MOD_updAt_true m r x
  have h2 : (fun x => MOD 3 r (m+1) (updAt x m false)) = MOD 3 r m := by
    funext x; exact MOD_updAt_false m r x
  rw [h1, h2]

/-- Exactly one of the three residues fails to reach full degree `m`,
    for `m ≥ 1`. -/
def OneFalse (m : Nat) : Prop :=
  (TR 0 m = false ∧ TR 1 m = true ∧ TR 2 m = true) ∨
  (TR 1 m = false ∧ TR 0 m = true ∧ TR 2 m = true) ∨
  (TR 2 m = false ∧ TR 0 m = true ∧ TR 1 m = true)

theorem OneFalse_one : OneFalse 1 := by
  have h0 := TR_succ 0 0
  have h1 := TR_succ 1 0
  have h2 := TR_succ 2 0
  have e0 : TR 0 0 = true := by
    show topCoeff (MOD 3 0 0) 0 = true
    show MOD 3 0 0 (fun _ => false) = true
    unfold MOD popcountBelow; decide
  have e1 : TR 1 0 = false := by
    show topCoeff (MOD 3 1 0) 0 = false
    show MOD 3 1 0 (fun _ => false) = false
    unfold MOD popcountBelow; decide
  have e2 : TR 2 0 = false := by
    show topCoeff (MOD 3 2 0) 0 = false
    show MOD 3 2 0 (fun _ => false) = false
    unfold MOD popcountBelow; decide
  simp only [e0, e1, e2, show (0+2)%3 = 2 from rfl, show (1+2)%3 = 0 from rfl, show (2+2)%3 = 1 from rfl,
    Bool.xor_false, Bool.xor_true] at h0 h1 h2
  simp only [Nat.zero_add] at h0 h1 h2
  right; right
  exact ⟨h2, h0, h1⟩

/-- The "false" index rotates by `+2 mod 3` every step -- the three
    cases mirror each other exactly, matching `TR_succ`'s own
    `(r+2)%3` shift. -/
theorem OneFalse_step (m : Nat) (h : OneFalse m) : OneFalse (m+1) := by
  have h0 := TR_succ 0 m
  have h1 := TR_succ 1 m
  have h2 := TR_succ 2 m
  simp only [show (0+2)%3 = 2 from rfl, show (1+2)%3 = 0 from rfl, show (2+2)%3 = 1 from rfl] at h0 h1 h2
  rcases h with ⟨e0, e1, e2⟩ | ⟨e1, e0, e2⟩ | ⟨e2, e0, e1⟩
  · simp only [e0, e1, e2] at h0 h1 h2
    right; right
    exact ⟨h2, h0, h1⟩
  · simp only [e0, e1, e2] at h0 h1 h2
    left
    exact ⟨h0, h1, h2⟩
  · simp only [e0, e1, e2] at h0 h1 h2
    right; left
    exact ⟨h1, h0, h2⟩

theorem OneFalse_all (m : Nat) (hm : 1 ≤ m) : OneFalse m := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0; exact OneFalse_one
    · exact OneFalse_step n (ih hnpos)

/-- **Key consequence.** Since the "false" index never repeats on
    consecutive `m` (`OneFalse_step`'s rotation), for every residue `r`
    and every `m ≥ 1`, at least one of `TR r m`, `TR r (m+1)` is `true`. -/
theorem TR_or (m : Nat) (hm : 1 ≤ m) (r : Nat) (hr : r < 3) :
    TR r m = true ∨ TR r (m+1) = true := by
  by_cases hcur : TR r m = true
  · exact Or.inl hcur
  · right
    have hcur' : TR r m = false := by
      cases h : TR r m with
      | true => exact absurd h hcur
      | false => rfl
    have hof := OneFalse_all m hm
    have hs0 := TR_succ 0 m
    have hs1 := TR_succ 1 m
    have hs2 := TR_succ 2 m
    simp only [show (0+2)%3 = 2 from rfl, show (1+2)%3 = 0 from rfl, show (2+2)%3 = 1 from rfl] at hs0 hs1 hs2
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr3 with rfl | rfl | rfl <;>
      rcases hof with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
      simp_all

/-- **General form of `not_hasDegLE_fullAnd`** (`GateEliminationANFDegree.lean`),
    for arbitrary `f` rather than just the full AND: `topCoeff f n = true`
    (full degree `n`) rules out any degree-`(n-1)` representation. -/
theorem not_hasDegLE_of_topCoeff (f : (Nat → Bool) → Bool) (n : Nat) (hn : 0 < n) (hft : topCoeff f n = true) :
    ¬ HasDegLE f (n - 1) := by
  rintro ⟨terms, hlen, heval⟩
  have hfeq : f = fun x => terms.foldr (fun t acc => xor (termVal t x) acc) false := by
    funext x; exact heval x
  have htop := hft
  rw [hfeq, topCoeff_foldr_xor terms termVal n] at htop
  have hallfalse : terms.foldr (fun t acc => xor (topCoeff (termVal t) n) acc) false = false := by
    clear htop hfeq heval hft
    induction terms with
    | nil => rfl
    | cons t rest ih =>
      have ht : t.length ≤ n - 1 := hlen t List.mem_cons_self
      have htmiss : ∃ j, j < n ∧ j ∉ t := list_missing_of_length_lt n t (by omega)
      have htzero : topCoeff (termVal t) n = false := topCoeff_termVal_false_of_missing n t htmiss
      show xor (topCoeff (termVal t) n) (rest.foldr (fun t acc => xor (topCoeff (termVal t) n) acc) false) = false
      rw [htzero]
      have hrest : ∀ t ∈ rest, t.length ≤ n - 1 := fun t ht => hlen t (List.mem_cons_of_mem _ ht)
      rw [ih hrest]
      rfl
  rw [hallfalse] at htop
  exact absurd htop (by simp)

/-- **`deg(MOD_3^n_r) ≥ n-1`, for any `r < 3` and `n ≥ 2`.** EITHER
    `MOD_3^n_r` itself has full degree `n` (`TR r n = true`), OR (via
    `TR_or`) the one-smaller function `MOD_3^{n-1}_r` has full degree
    `n-1`; `HasDegLE_restrict_false` transports any degree-`(n-2)`
    witness for `MOD_3^n_r` down to one for `MOD_3^{n-1}_r`,
    contradicting the latter case. -/
theorem not_hasDegLE_MOD3 (r n : Nat) (hr : r < 3) (hn : 2 ≤ n) :
    ¬ HasDegLE (MOD 3 r n) (n - 2) := by
  intro hdeg
  rcases TR_or (n - 1) (by omega) r hr with h1 | h2
  · have step := HasDegLE_restrict_false (MOD 3 r n) (n - 2) hdeg (n - 1)
    have heq : (fun x => MOD 3 r n (updAt x (n-1) false)) = MOD 3 r (n-1) := by
      funext x
      have hm := MOD_updAt_false (n-1) r x
      rwa [show n - 1 + 1 = n from by omega] at hm
    rw [heq] at step
    have hcontra := not_hasDegLE_of_topCoeff (MOD 3 r (n-1)) (n-1) (by omega) h1
    have heq2 : n - 1 - 1 = n - 2 := by omega
    rw [heq2] at hcontra
    exact hcontra step
  · have hn' : n - 1 + 1 = n := by omega
    rw [hn'] at h2
    have hstrong := not_hasDegLE_of_topCoeff (MOD 3 r n) n (by omega) h2
    exact hstrong (hasDegLE_mono hdeg (by omega))

/-- **The exact bound, for the 2-of-3 "good" residues at each `n`.**
    When `MOD_3^n_r` has full degree `n` (`TR r n = true` -- holds for
    exactly two of the three residues, `OneFalse_all`), this closes
    `GateEliminationInduction.lean`'s `degreeBound` hypothesis exactly:
    `HasDegLE (circuitOutput c) (Acount c + 1)` (`circuitOutput_degLE`)
    combined with `¬ HasDegLE (MOD 3 r n) (n - 1)` forces
    `Acount c + 1 ≥ n`. The "bad" residue (`TR r n = false`) is NOT
    covered -- its true degree is exactly `n-1`, not `n` (`MOD_3` has a
    UNIQUE size-`n` monomial, so `TR r n = false` rules out full degree
    outright, not just this proof route), and closing it needs the
    paper's padding trick or equivalent circuit-level argument. -/
theorem not_hasDegLE_MOD3_full (r n : Nat) (hn : 0 < n) (htop : TR r n = true) :
    ¬ HasDegLE (MOD 3 r n) (n - 1) :=
  not_hasDegLE_of_topCoeff (MOD 3 r n) n hn htop
