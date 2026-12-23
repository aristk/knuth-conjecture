import KnuthConjecture.Charts.V3n7Range

set_option autoImplicit false

/-!
# Affine answers

Chapter 2, §3 uses a fresh bit x and adds the two signs
(-1)^x − (-1)^(x + F(z)) to H(z). The new sum never vanishes.
The old constant coefficient is unchanged, so both versions of
the bound from §1 apply.
-/

def extSpec11 (n : Nat) (c : List Bool → Int) (a : List Bool) (s : Int) : List Bool → Int
  | [] => 0
  | false :: t => c t
  | true :: t => (if t = zerosM145 n then 1 else 0) - (if t = a then s else 0)

theorem spec_ext11 (n : Nat) (c : List Bool → Int) (a : List Bool) (ha : a.length = n) (s : Int)
    (x : Bool) (z : List Bool) :
    spec145 (n + 1) (extSpec11 n c a s) (x :: z) =
      spec145 n c z + signZ x * (1 - s * chiZ a z) := by
  rw [spec_split145]
  simp only [extSpec11]
  rw [spec_add37, spec_scale145, spec_sub37,
    spec_indicator37 n _ (mem_allMasks_iff145.mpr (length_zerosM145 n)),
    spec_indicator37 n a (mem_allMasks_iff145.mpr ha), chiZ_zeros37, Int.mul_one]

/-- The extension never vanishes mod `3` when `f = [H ≡ 0]` is the affine function
    `b ⊕ ⟨a, y⟩`. -/
theorem never3_ext11 (n : Nat) (c : List Bool → Int) (a : List Bool) (ha : a.length = n)
    (b : Bool)
    (hT : ∀ y ∈ allMasks n, (spec145 n c y % 3 = 0 ↔ xor b (dotB a y) = true)) :
    Never3_145 (n + 1) (extSpec11 n c a (signZ b)) := by
  intro y hy
  have hl : y.length = n + 1 := mem_allMasks_iff145.mp hy
  cases y with
  | nil => simp at hl
  | cons x z =>
    have hz : z ∈ allMasks n := mem_allMasks_iff145.mpr (by simpa using hl)
    have h := hT z hz
    have hx := signZ_pm x
    rw [spec_ext11 n c a ha, chiZ, ← signZ_xor]
    cases hf : xor b (dotB a z) with
    | false =>
      have hn : spec145 n c z % 3 ≠ 0 := fun he => Bool.noConfusion (hf.symm.trans (h.mp he))
      simp [signZ, hn]
    | true =>
      have hz0 := h.mpr hf
      rw [show signZ true = -1 from rfl]
      omega

/-- The extension has at most two more nonconstant frequencies. -/
theorem nc_ext_le11 (n : Nat) (c : List Bool → Int) (a : List Bool) (s : Int) :
    nc145 (n + 1) (extSpec11 n c a s) ≤ nc145 n c + 2 := by
  rw [nc_eq_length_freqs37, nc_eq_length_freqs37]
  have hnd := nodup_freqs37 (n + 1) (extSpec11 n c a s)
  have hsub : ∀ w ∈ freqs37 (n + 1) (extSpec11 n c a s),
      w ∈ (freqs37 n c).map (fun t => false :: t) ++ [true :: a, true :: zerosM145 n] := by
    intro w hw
    obtain ⟨hl, hz, hc⟩ := (mem_freqs37 _ _ w).mp hw
    cases w with
    | nil => simp at hl
    | cons x t =>
      have htl : t.length = n := by simpa using hl
      cases x with
      | false =>
        refine List.mem_append_left _ (List.mem_map.mpr ⟨t, (mem_freqs37 n c t).mpr
          ⟨htl, ?_, hc⟩, rfl⟩)
        intro ht
        apply hz
        rw [ht, zerosM_succ145]
      | true =>
        apply List.mem_append_right
        by_cases h1 : t = a
        · rw [h1]
          simp
        · by_cases h2 : t = zerosM145 n
          · rw [h2]
            simp
          · exfalso
            apply hc
            simp [extSpec11, h1, h2]
  have h := nodup_length_le_gen145 _ _ hnd hsub
  simpa using h

/-- For an affine answer that can be true, adding the two signs
raises the rank by at least one and the number of terms by at most two. -/
theorem affine_ext_bound (n : Nat) (c : List Bool → Int) (G : List (List Bool))
    (hG : ∀ g ∈ G, g.length = n) (hI : Indep145 n G) (hGs : ∀ g ∈ G, c g % 3 ≠ 0)
    (a : List Bool) (ha : a.length = n) (b : Bool)
    (hA : ¬ (a = zerosM145 n ∧ b = false))
    (hT : ∀ y ∈ allMasks n, (spec145 n c y % 3 = 0 ↔ xor b (dotB a y) = true)) :
    3 * G.length ≤ nc145 n c + (if c (zerosM145 n) % 3 ≠ 0 then 2 else 4) := by
  have hNe := never3_ext11 n c a ha b hT
  have hI' := indep_lift145 n _ (length_zerosM145 n) G hG hI
  have hG' : ∀ g ∈ (true :: zerosM145 n) :: G.map (fun t => false :: t),
      g.length = n + 1 := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg'
    · simp [length_zerosM145]
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg'
    simp [hG g0 hg0]
  have hGs' : ∀ g ∈ (true :: zerosM145 n) :: G.map (fun t => false :: t),
      extSpec11 n c a (signZ b) g % 3 ≠ 0 := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg'
    · by_cases e : zerosM145 n = a
      · have hb : b = true := by
          cases h : b
          · exact False.elim (hA ⟨e.symm, h⟩)
          rfl
        simp [extSpec11, e, hb, signZ]
      simp [extSpec11, e]
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg'
    exact hGs g0 hg0
  have hnc := nc_ext_le11 n c a (signZ b)
  split
  · next h0 =>
    have h0' : extSpec11 n c a (signZ b) (zerosM145 (n + 1)) % 3 ≠ 0 := by
      rw [zerosM_succ145]
      exact h0
    have h := tc145 _ _ _ hNe h0' hG' hI' hGs'
    rw [List.length_cons, List.length_map] at h
    omega
  · have h := tg145 _ _ _ hNe hG' hI' hGs'
    rw [List.length_cons, List.length_map] at h
    omega
