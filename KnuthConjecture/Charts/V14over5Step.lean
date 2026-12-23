import KnuthConjecture.Charts.V14over5Pairs

set_option autoImplicit false

/-!
# Sign sums without zeros

We induct on the number of terms. A list D completes the support to
full rank in the original cube, so the support has rank at least n − |D|.
After fixing a product we enlarge D by the equation and by at most one
direction per erased pair. In a tie one of those directions is redundant.
-/

namespace SignPairs

variable {n : Nat} {c g f : List Bool → Int}

/-- A translation killing g and all the directions in E kills f as well.
There is room to add E and the equation at a cost of three terms per row. -/
private theorem erased_rows (hN : Never3_145 n c) (hs : 4 < supp145 n c)
    (ng : Never3_145 n g) (nf : Never3_145 n f) (s : Nat)
    (hle : (extra n f g).length ≤ (extra n g f).length)
    (hpos : 0 < (extra n g f).length + (extra n f g).length)
    (hc : supp145 n c = s + 2 * ((extra n g f).length + (extra n f g).length))
    (hg : supp145 n g = s + (extra n g f).length)
    (hf : supp145 n f = s + (extra n f g).length) :
    ∃ E : List (List Bool), (∀ w ∈ E, w.length = n) ∧
      supp145 n g + 3 * (E.length + 1) ≤ supp145 n c ∧
      ∀ y ∈ allMasks n, (∀ u ∈ support n g, dotB u y = false) →
        (∀ u ∈ E, dotB u y = false) → ∀ u ∈ support n f, dotB u y = false := by
  have rows : ∀ w ∈ extra n f g, w.length = n :=
    fun _ hw => row_length (mem_extra.mp hw).1
  have cover (u : List Bool) (hu : u ∈ support n f) :
      u ∈ support n g ∨ u ∈ extra n f g := by
    by_cases h : g u % 3 = 0
    · exact .inr (mem_extra.mpr ⟨hu, h⟩)
    exact .inl (mem_support.mpr ⟨(mem_support.mp hu).1, h⟩)
  by_cases tie : (extra n f g).length = (extra n g f).length
  · -- The first erased pair survives on the other half. Its sign cannot flip alone.
    have hmany : 1 < supp145 n f := by omega
    cases he : extra n f g with
    | nil => rw [he, List.length_nil] at tie hpos; omega
    | cons w E =>
      have hw : w ∈ support n f := (mem_extra.mp (show w ∈ extra n f g by rw [he]; simp)).1
      rw [he] at rows
      refine ⟨E, fun u hu => rows u (List.mem_cons_of_mem _ hu), ?_, ?_⟩
      · rw [he, List.length_cons] at tie hc
        omega
      intro y hy ag ae
      have fixed (u : List Bool) (hu : u ∈ support n f) (hne : u ≠ w) : dotB u y = false := by
        rcases cover u hu with h | h
        · exact ag u h
        rw [he, List.mem_cons] at h
        exact ae u (h.resolve_left hne)
      intro u hu
      by_cases h : u = w
      · rw [h]
        exact no_single_flip nf hmany hy hw fixed
      exact fixed u hu h
  · -- The two support sizes are 1 modulo 3, hence p ≥ q + 3.
    have h₁ := parity145 n c hN
    have h₂ := parity145 n g ng
    refine ⟨extra n f g, rows, by omega, ?_⟩
    intro y _ ag ae u hu
    exact (cover u hu).elim (ag u) (ae u)

private theorem small (hN : Never3_145 n c) (hs : supp145 n c ≤ 4)
    (D : List (List Bool)) (hD : ∀ d ∈ D, d.length = n)
    (hA : Ann0_145 n (support n c ++ D)) : 3 * n ≤ supp145 n c + 5 + 3 * D.length := by
  have rows : ∀ u ∈ support n c ++ D, u.length = n := by
    intro u hu
    exact (List.mem_append.mp hu).elim row_length (hD u)
  by_cases h : 1 < supp145 n c
  · have hl := support_length n c
    cases he : support n c with
    | nil => rw [he, List.length_nil] at hl; omega
    | cons w ws =>
      have hw : w ∈ support n c := by rw [he]; simp
      rw [he, List.cons_append] at hA rows
      have ha : Ann0_145 n (ws ++ D) := by
        intro y hy hor
        apply hA y hy
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · apply no_single_flip hN h hy hw
          intro t ht hne
          rw [he, List.mem_cons] at ht
          exact hor t (List.mem_append_left _ (ht.resolve_left hne))
        exact hor u hu
      have hn := length_ge_of_ann0_145 n _ (fun u hu => rows u (List.mem_cons_of_mem _ hu)) ha
      rw [List.length_append] at hn
      rw [he, List.length_cons] at hl
      omega
  have hn := length_ge_of_ann0_145 n _ rows hA
  rw [List.length_append, support_length] at hn
  omega

/-- Completing the support with D gives the bound for rank n − |D|. -/
theorem rank_bound (c : List Bool → Int) (hN : Never3_145 n c)
    (D : List (List Bool)) (hD : ∀ d ∈ D, d.length = n)
    (hA : Ann0_145 n (support n c ++ D)) : 3 * n ≤ supp145 n c + 5 + 3 * D.length := by
  by_cases hs : supp145 n c ≤ 4
  · exact small hN hs D hD hA
  obtain ⟨μ, g, f, s, lμ, ng, nf, hle, hpos, hc, hg, hf, recover⟩ :=
    split_pairs hN (by omega)
  obtain ⟨E, rows, cost, cover⟩ := erased_rows hN (by omega) ng nf s hle hpos hc hg hf
  have hD' : ∀ u ∈ (μ :: E) ++ D, u.length = n := by
    intro u hu
    simp only [List.mem_append, List.mem_cons] at hu
    rcases hu with (rfl | h) | h
    · exact lμ
    · exact rows u h
    · exact hD u h
  have hA' : Ann0_145 n (support n g ++ ((μ :: E) ++ D)) := by
    intro y hy hor
    simp only [List.forall_mem_append, List.forall_mem_cons] at hor
    obtain ⟨ag, ⟨aμ, ae⟩, ad⟩ := hor
    apply hA y hy
    exact List.forall_mem_append.mpr ⟨recover y aμ ag (cover y hy ag ae), ad⟩
  have ih := rank_bound g ng _ hD' hA'
  rw [List.length_append, List.length_cons] at ih
  omega
termination_by supp145 n c
decreasing_by omega

/-- The rank bound for any independent family in the span of the support. -/
theorem independent_bound (hN : Never3_145 n c) (B : List (List Bool))
    (hB : ∀ b ∈ B, b.length = n) (hI : Indep145 n B)
    (hspan : ∀ y ∈ allMasks n, (∀ w ∈ support n c, dotB w y = false) →
      ∀ b ∈ B, dotB b y = false) : 3 * B.length ≤ supp145 n c + 5 := by
  obtain ⟨D, rows, hl, _, hA, _, hG, hs⟩ := exists_basis145 n B hB
  have hle := indep_le_span37 n _ _ hG hB hI hs
  have hd : ∀ d ∈ D, d.length = n := fun d h => rows d (List.mem_append_left _ h)
  obtain ⟨E, hE, hsub⟩ := greedy_eq145 n B []
  have h := rank_bound c hN D hd (by
    intro y hy hor
    obtain ⟨hc, hD⟩ := List.forall_mem_append.mp hor
    apply hA y hy
    refine List.forall_mem_append.mpr ⟨hD, ?_⟩
    rw [hE, List.append_nil]
    exact fun w hw => hspan y hy hc w (hsub w hw))
  rw [List.length_append] at hl
  omega

end SignPairs

namespace KnuthSpectrum

/-- Multiply the sum by the sign of a fresh coordinate. -/
def signed (c : List Bool → Int) : List Bool → Int
  | true :: w => c w
  | _ => 0

theorem signed_zero (n : Nat) (c : List Bool → Int) (b : Bool) (y : List Bool) :
    spec145 (n + 1) (signed c) (b :: y) % 3 = 0 ↔ spec145 n c y % 3 = 0 := by
  have he : spec145 (n + 1) (signed c) (b :: y) = signZ b * spec145 n c y := by
    rw [spec_split145]
    simp only [signed, Int.zero_add, spec_scale145]
  rw [he]
  cases b <;> simp [signZ] <;> omega

theorem signed_supp (n : Nat) (c : List Bool → Int) :
    supp145 (n + 1) (signed c) = supp145 n c := by
  simp [supp145, allMasks, List.countP_map, Function.comp_def, signed]
  apply congrArg (fun p => (allMasks n).countP p)
  funext w
  exact decide_not

theorem signed_never {n : Nat} {c : List Bool → Int} (hN : Never3_145 n c) :
    Never3_145 (n + 1) (signed c) := by
  intro u hu
  rw [mem_allMasks_iff145] at hu
  cases u with
  | nil => simp at hu
  | cons b y =>
    rw [Ne, signed_zero]
    exact hN y (mem_allMasks_iff145.mpr (by simpa using hu))

end KnuthSpectrum

namespace SignPairs

open KnuthSpectrum

/-- Chapter 2, §1. Every independent list of pairwise sums of directions
in X has length at most (|X| + 2) / 3. Apply this to a basis of L_X. -/
theorem affine_dimension_bound {n : Nat} {c : List Bool → Int} (hN : Never3_145 n c)
    (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n) (hI : Indep145 n B)
    (hp : ∀ b ∈ B, ∃ u ∈ support n c, ∃ v ∈ support n c, xorM145 u v = b) :
    3 * B.length ≤ supp145 n c + 2 := by
  have hne : support n c ≠ [] := by
    intro e
    have h := parity145 n c hN
    rw [← support_length, e] at h
    contradiction
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
  have hL := indep_lift145 n w (row_length hw) B hB hI
  have h := independent_bound (signed_never hN) _ (by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · simp [row_length hw]
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
    simp [hB b hb]) hL (by
      intro y _ hor
      have lift (u) (hu : u ∈ support n c) : dotB (true :: u) y = false :=
        hor _ (mem_support.mpr ⟨mem_allMasks_iff145.mpr (by simp [row_length hu]),
          (mem_support.mp hu).2⟩)
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact lift w hw
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
      obtain ⟨u, hu, v, hv, rfl⟩ := hp z hz
      have e := dotB_xorM145 (true :: u) (true :: v) y (by simp [row_length hu, row_length hv])
      simpa [xorM_cons145, lift u hu, lift v hv] using e)
  rw [List.length_cons, List.length_map, signed_supp] at h
  omega

end SignPairs

open SignPairs

/-- The spectral lemma in dimension `n`: a function never `0` mod `3`, with a nonzero constant
    coefficient and a support that spans `F_2^n`, has `nc >= 3n - 3`. -/
def PC145 (n : Nat) : Prop :=
  ∀ c : List Bool → Int, Never3_145 n c → Full145 n c → c (zerosM145 n) % 3 ≠ 0 →
    3 * n ≤ nc145 n c + 3

/-- The same for an independent list of support vectors, in any ambient dimension. -/
def TC145 (n : Nat) : Prop :=
  ∀ (c : List Bool → Int) (B : List (List Bool)), Never3_145 n c → c (zerosM145 n) % 3 ≠ 0 →
    (∀ b ∈ B, b.length = n) → Indep145 n B → (∀ b ∈ B, c b % 3 ≠ 0) →
      3 * B.length ≤ nc145 n c + 3

/-- Without the constant coefficient: `nc >= 3k - 5`. -/
def TG145 (n : Nat) : Prop :=
  ∀ (c : List Bool → Int) (B : List (List Bool)), Never3_145 n c →
    (∀ b ∈ B, b.length = n) → Indep145 n B → (∀ b ∈ B, c b % 3 ≠ 0) →
      3 * B.length ≤ nc145 n c + 5

theorem tc145 (n : Nat) : TC145 n := by
  intro c B hN h0 hB hI hs
  have h := affine_dimension_bound hN B hB hI (by
    intro b hb
    exact ⟨b, mem_support.mpr ⟨mem_allMasks_iff145.mpr (hB b hb), hs b hb⟩,
      zerosM145 n, mem_support.mpr ⟨mem_allMasks_iff145.mpr (length_zerosM145 n), h0⟩,
      xorM_zerosM145 b n (hB b hb)⟩)
  rw [supp_nc145, ite_eq_left h0] at h
  omega

theorem pc145 (n : Nat) : PC145 n := by
  intro c hN hF h0
  obtain ⟨B, hB, hI, hs, hl⟩ := support_basis hF
  have h := tc145 n c B hN h0 hB hI hs
  rwa [hl] at h

theorem tg145 (n : Nat) : TG145 n := by
  intro c B hN hB hI hs
  by_cases h0 : c (zerosM145 n) % 3 ≠ 0
  · have := tc145 n c B hN h0 hB hI hs
    omega
  have h := independent_bound hN B hB hI (fun _ _ hor b hb =>
    hor b (mem_support.mpr ⟨mem_allMasks_iff145.mpr (hB b hb), hs b hb⟩))
  rw [supp_nc145, ite_eq_right h0, Nat.add_zero] at h
  exact h
