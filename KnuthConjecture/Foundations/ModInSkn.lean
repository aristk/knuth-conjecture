/-- Popcount of the low `n` bits of `x`. -/
def popcountBelow (n : Nat) (x : Nat → Bool) : Nat :=
  (List.range n).countP (fun i => x i)

/-- `MOD^n_{m,r}(x) = 1 ⟺ (sum of the first n bits of x) ≡ r (mod m)`. -/
def MOD (m r n : Nat) (x : Nat → Bool) : Bool :=
  decide (popcountBelow n x % m = r % m)

/-- Point update: `x` with position `i` forced to `v`. -/
def upd (x : Nat → Bool) (i : Nat) (v : Bool) : Nat → Bool :=
  fun k => if k = i then v else x k

theorem popcountBelow_succ (n : Nat) (x : Nat → Bool) :
    popcountBelow (n + 1) x = popcountBelow n x + (if x n then 1 else 0) := by
  simp only [popcountBelow, List.range_succ, List.countP_append, List.countP_singleton]

theorem popcountBelow_upd_ge (n i : Nat) (hi : n ≤ i) (v : Bool) (x : Nat → Bool) :
    popcountBelow n (upd x i v) = popcountBelow n x := by
  unfold popcountBelow
  apply List.countP_congr
  intro k hk
  simp only [List.mem_range] at hk
  simp only [upd]
  rw [ite_eq_right (by omega)]

/-- **The closed form behind the paper's restriction computation.**
    Fixing the top two positions `n0, n0+1` of an `(n0+2)`-bit input to
    `v0, v1` adds exactly `[v0] + [v1]` to the popcount of the remaining
    `n0` bits — no case analysis on `v0, v1` needed beyond the
    definitional unfolding, since both fixed positions lie *outside* the
    range being counted for the "remaining n0 bits" part. -/
theorem popcountBelow_two_top (n0 : Nat) (v0 v1 : Bool) (x : Nat → Bool) :
    popcountBelow (n0 + 2) (upd (upd x n0 v0) (n0 + 1) v1) =
      popcountBelow n0 x + (if v0 then 1 else 0) + (if v1 then 1 else 0) := by
  rw [show n0 + 2 = (n0 + 1) + 1 from rfl, popcountBelow_succ]
  have e1 : upd (upd x n0 v0) (n0 + 1) v1 (n0 + 1) = v1 := by simp [upd]
  rw [e1, popcountBelow_upd_ge (n0 + 1) (n0 + 1) (by omega) v1 (upd x n0 v0), popcountBelow_succ]
  have e2 : upd x n0 v0 n0 = v0 := by simp [upd]
  rw [e2, popcountBelow_upd_ge n0 n0 (by omega) v0 x]

/-- Popcount over an arbitrary (not necessarily contiguous/prefix) list
    of positions — generalizes `popcountBelow n x = popcountOver
    (List.range n) x` (defeq, see `MOD_eq_MODOver_range`). -/
def popcountOver (S : List Nat) (x : Nat → Bool) : Nat := S.countP x

/-- `MOD` generalized to an arbitrary active-position list `S`. -/
def MODOver (m r : Nat) (S : List Nat) (x : Nat → Bool) : Bool :=
  decide (popcountOver S x % m = r % m)

theorem not_mem_erase_self_of_nodup (S : List Nat) (hS : S.Nodup) (i : Nat) (hi : i ∈ S) :
    i ∉ S.erase i := by
  induction S with
  | nil => simp at hi
  | cons a rest ih =>
    rw [List.nodup_cons] at hS
    obtain ⟨ha, hrest⟩ := hS
    rcases List.mem_cons.mp hi with heq | hmem
    · subst heq
      rw [List.erase_cons_head]
      exact ha
    · by_cases hai : a = i
      · subst hai
        rw [List.erase_cons_head]
        exact ha
      · rw [List.erase_cons_tail (by simpa using hai), List.mem_cons]
        rintro (heq | hmem')
        · exact hai heq.symm
        · exact ih hrest hmem hmem'
