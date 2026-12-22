import KnuthConjecture.Charts.V3n7Range

set_option autoImplicit false

/-- The terms of the spectrum fixed by translation by `v`: `λ(v) = 0`, the constant included. -/
def fixPart37 (v : List Bool) (c : List Bool → Int) : List Bool → Int :=
  fun w => if dotB w v = false then c w else 0

/-- The terms whose sign is changed by translation by `v`: `λ(v) = 1`. -/
def flipPart37 (v : List Bool) (c : List Bool → Int) : List Bool → Int :=
  fun w => if dotB w v = true then c w else 0

/-- `v` is a period of `C = [H = 0]`: translation by `v` keeps the zero set of `H` mod `3`. -/
def IsPeriod37 (n : Nat) (c : List Bool → Int) (v : List Bool) : Prop :=
  ∀ y ∈ allMasks n, (spec145 n c (xorM145 y v) % 3 = 0 ↔ spec145 n c y % 3 = 0)

theorem sum_map_sub37 {α : Type} (L : List α) (f g : α → Int) :
    (L.map (fun x => f x - g x)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem spec_sub37 (n : Nat) (f g : List Bool → Int) (y : List Bool) :
    spec145 n (fun w => f w - g w) y = spec145 n f y - spec145 n g y := by
  unfold spec145
  rw [← sum_map_sub37]
  congr 1
  apply List.map_congr_left
  intro w _
  rw [Int.sub_mul]

theorem chiZ_xorM37 (w y v : List Bool) (hy : y.length = v.length) (hw : w.length = y.length) :
    chiZ w (xorM145 y v) = chiZ w y * chiZ w v := by
  unfold chiZ
  rw [dotB_xorM_right145 w y v hy hw, signZ_xor]

theorem fix_add_flip37 (v : List Bool) (c : List Bool → Int) (w : List Bool) :
    c w = fixPart37 v c w + flipPart37 v c w := by
  unfold fixPart37 flipPart37
  cases h : dotB w v <;> simp

/-- `H(y) = A(y) + B(y)`. -/
theorem spec_fix_add_flip37 (n : Nat) (v : List Bool) (c : List Bool → Int) (y : List Bool) :
    spec145 n c y = spec145 n (fixPart37 v c) y + spec145 n (flipPart37 v c) y := by
  rw [← spec_add37]
  unfold spec145
  congr 1
  apply List.map_congr_left
  intro w _
  show c w * chiZ w y = (fixPart37 v c w + flipPart37 v c w) * chiZ w y
  rw [← fix_add_flip37 v c w]

/-- `H(y + v) = A(y) - B(y)`. -/
theorem spec_translate37 (n : Nat) (c : List Bool → Int) (v : List Bool) (hv : v ∈ allMasks n)
    (y : List Bool) (hy : y ∈ allMasks n) :
    spec145 n c (xorM145 y v) = spec145 n (fixPart37 v c) y - spec145 n (flipPart37 v c) y := by
  have hvl : v.length = n := mem_allMasks_iff145.mp hv
  have hyl : y.length = n := mem_allMasks_iff145.mp hy
  rw [← spec_sub37]
  unfold spec145
  congr 1
  apply List.map_congr_left
  intro w hw
  have hwl : w.length = n := mem_allMasks_iff145.mp hw
  rw [chiZ_xorM37 w y v (by rw [hyl, hvl]) (by rw [hwl, hyl])]
  unfold fixPart37 flipPart37
  by_cases hd : dotB w v = true
  · have h1 : chiZ w v = -1 := by unfold chiZ; rw [hd]; rfl
    simp [hd, h1]
    rw [Int.mul_neg, Int.neg_mul]
  · have hd' : dotB w v = false := by simpa using hd
    have h1 : chiZ w v = 1 := by unfold chiZ; rw [hd']; rfl
    simp [hd', h1]

theorem mul_emod_zero37 (a b : Int) (h : a * b % 3 = 0) (hb : b % 3 ≠ 0) : a % 3 = 0 := by
  obtain ⟨s,e⟩ := signed_match145 b 1 hb (by decide)
  have z : a * (b * signZ s) % 3 = 0 := by
    rw [← Int.mul_assoc, Int.mul_emod, h, Int.zero_mul]
    rfl
  rw [Int.mul_emod, e] at z
  simpa using z

/-- For a period `v`: `A B = 0` pointwise mod `3`. -/
theorem split_mul37 (n : Nat) (c : List Bool → Int) (v : List Bool) (hv : v ∈ allMasks n)
    (hp : IsPeriod37 n c v) :
    ∀ y ∈ allMasks n,
      (spec145 n (fixPart37 v c) y * spec145 n (flipPart37 v c) y) % 3 = 0 := by
  intro y hy
  have h1 := hp y hy
  rw [spec_translate37 n c v hv y hy, spec_fix_add_flip37 n v c y] at h1
  generalize spec145 n (fixPart37 v c) y = A at h1 ⊢
  generalize spec145 n (flipPart37 v c) y = B at h1 ⊢
  by_cases hA : A % 3 = 0
  · rw [Int.mul_emod, hA]; simp
  · by_cases hB : B % 3 = 0
    · rw [Int.mul_emod, hB]; simp
    · exfalso
      have eA : A % 3 = 1 ∨ A % 3 = 2 := by omega
      have eB : B % 3 = 1 ∨ B % 3 = 2 := by omega
      rcases eA with eA | eA <;> rcases eB with eB | eB <;> omega

theorem rank_le_nc37 (n : Nat) (c : List Bool → Int) : rank37 n c ≤ nc145 n c := by
  rw [nc_eq_length_freqs37]
  exact nodup_length_le_gen145 _ _
    (indep_nodup37 n _ (greedy_freqs_length37 n c) (greedy_freqs_indep37 n c))
    (greedy_freqs_mem37 n c)

theorem indep_single37 (n : Nat) (w : List Bool) (hw : w.length = n) (hz : w ≠ zerosM145 n) :
    Indep145 n [w] := by
  refine indep_cons145 n [] w (by simp) hw (indep_nil145 n) ?_
  rintro ⟨x, hx, hxe⟩
  have : x = [] := List.eq_nil_of_length_eq_zero (by simpa using mem_allMasks_iff145.mp hx)
  subst this
  exact hz hxe.symm

/-- A spectrum with the single nonzero frequency `w0` has `|T| = 1`, rank `1` and `Q = 4`. -/
theorem q37_single37 (n : Nat) (c : List Bool → Int) (w0 : List Bool) (hl : w0.length = n)
    (hz : w0 ≠ zerosM145 n) (hc : c w0 % 3 ≠ 0)
    (honly : ∀ w ∈ allMasks n, w ≠ zerosM145 n → c w % 3 ≠ 0 → w = w0) : Q37 n c = 4 := by
  have hmem : w0 ∈ freqs37 n c := (mem_freqs37 n c w0).mpr ⟨hl, hz, hc⟩
  have hle : (freqs37 n c).length ≤ 1 := by
    have := nodup_length_le_gen145 (freqs37 n c) [w0] (nodup_freqs37 n c) (fun w hw => by
      obtain ⟨h1, h2, h3⟩ := (mem_freqs37 n c w).mp hw
      have := honly w (mem_allMasks_iff145.mpr h1) h2 h3
      simp [this])
    simpa using this
  have hge : 1 ≤ (freqs37 n c).length := List.length_pos_of_mem hmem
  have hnc : nc145 n c = 1 := by rw [nc_eq_length_freqs37]; omega
  have hrk : 1 ≤ rank37 n c :=
    rank_ge37 n c [w0] (indep_single37 n w0 hl hz) (fun g hg => by
      have : g = w0 := by simpa using hg
      rw [this]; exact hmem)
  have hrk2 := rank_le_nc37 n c
  unfold Q37
  omega

/-- Lemma `split`, second half: if `v` changes just one frequency, then `A = 0`, and so
    `Q(H) = 4`. -/
theorem split_single37 (n : Nat) (c : List Bool → Int) (v : List Bool) (hv : v ∈ allMasks n)
    (hp : IsPeriod37 n c v) (w0 : List Bool) (hw0 : w0 ∈ allMasks n) (hflip : dotB w0 v = true)
    (hc0 : c w0 % 3 ≠ 0)
    (honly : ∀ w ∈ allMasks n, dotB w v = true → c w % 3 ≠ 0 → w = w0) :
    (∀ w ∈ allMasks n, dotB w v = false → c w % 3 = 0) ∧ Q37 n c = 4 := by
  have hl : w0.length = n := mem_allMasks_iff145.mp hw0
  have hmulA := split_mul37 n c v hv hp
  -- B is a single signed character, nowhere zero
  have hB : ∀ y ∈ allMasks n, spec145 n (flipPart37 v c) y % 3 ≠ 0 := by
    intro y hy
    have e : spec145 n (flipPart37 v c) y % 3 = (c w0 * chiZ w0 y) % 3 := by
      have h := spec_emod145 n (flipPart37 v c) (fun w => if w = w0 then c w0 else 0) (fun w hw => by
        unfold flipPart37
        by_cases hd : dotB w v = true
        · by_cases e : w = w0
          · subst e; simp [hd]
          · simp [hd, e]
            by_cases hcw : c w % 3 = 0
            · exact hcw
            · exact absurd (honly w hw hd hcw) e
        · have hd' : dotB w v = false := by simpa using hd
          by_cases e : w = w0
          · subst e; rw [hflip] at hd'; exact absurd hd' (by decide)
          · simp [hd', e]) y
      rw [h, spec_indicator37 n w0 hw0 (c w0) y]
    rw [e]
    rcases chiZ_pm w0 y with h | h <;> rw [h] <;> omega
  have hAzero : ∀ y ∈ allMasks n, spec145 n (fixPart37 v c) y % 3 = 0 := by
    intro y hy
    exact mul_emod_zero37 _ _ (hmulA y hy) (hB y hy)
  have hAc := spec_zero145 n (fixPart37 v c) hAzero
  have hfix : ∀ w ∈ allMasks n, dotB w v = false → c w % 3 = 0 := by
    intro w hw hd
    have := hAc w hw
    unfold fixPart37 at this
    simpa [hd] using this
  refine ⟨hfix, ?_⟩
  refine q37_single37 n c w0 hl ?_ hc0 ?_
  · intro h
    rw [h] at hflip
    exact absurd hflip (by rw [dotB_zerosM145]; decide)
  · intro w hw hwz hcw
    by_cases hd : dotB w v = true
    · exact honly w hw hd hcw
    · have hd' : dotB w v = false := by simpa using hd
      exact absurd (hfix w hw hd') hcw
