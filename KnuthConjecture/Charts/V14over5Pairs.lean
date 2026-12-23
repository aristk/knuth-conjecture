import KnuthConjecture.Charts.V14over5Spectral

set_option autoImplicit false

/-!
# Fixing the product of two signs

For a nonzero direction μ, choose a translation v with μ(v) = 1.
The representatives of the pairs {w, w + μ} are the w with w(v) = 0.
On the two halves the new coefficients are the sums and differences
of the paired coefficients. We keep the original cube throughout.
-/

namespace SignPairs

def support (n : Nat) (c : List Bool → Int) : List (List Bool) :=
  (allMasks n).filter (fun w => decide (c w % 3 ≠ 0))

variable {n : Nat} {c g f : List Bool → Int} {v μ w : List Bool}

theorem mem_support : w ∈ support n c ↔ w ∈ allMasks n ∧ c w % 3 ≠ 0 := by
  simp only [support, List.mem_filter, decide_eq_true_eq]

theorem support_length (n : Nat) (c : List Bool → Int) :
    (support n c).length = supp145 n c := by
  rw [supp145, List.countP_eq_length_filter]
  rfl

theorem row_length (hw : w ∈ support n c) : w.length = n :=
  mem_allMasks_iff145.mp (mem_support.mp hw).1

theorem nodup_support (n : Nat) (c : List Bool → Int) : (support n c).Nodup :=
  List.Pairwise.filter _ (nodup_allMasks145 n)

theorem support_basis (hF : Full145 n c) :
    ∃ B : List (List Bool), (∀ b ∈ B, b.length = n) ∧ Indep145 n B ∧
      (∀ b ∈ B, c b % 3 ≠ 0) ∧ B.length = n := by
  obtain ⟨B, hsub, hB, hI, hl⟩ := basis_of_ann0_37 n (support n c) (fun _ hw => row_length hw)
    (fun y hy hor => hF y hy (fun w hw hc => hor w (mem_support.mpr ⟨hw, hc⟩)))
  exact ⟨B, hB, hI, fun b hb => (mem_support.mp (hsub b hb)).2, hl⟩

private theorem translated {y : List Bool} (hN : Never3_145 n c)
    (hv : v ∈ allMasks n) (hy : y ∈ allMasks n) :
    (spec145 n (fixPart37 v c) y + spec145 n (flipPart37 v c) y) % 3 ≠ 0 ∧
    (spec145 n (fixPart37 v c) y - spec145 n (flipPart37 v c) y) % 3 ≠ 0 := by
  rw [← spec_fix_add_flip37, ← spec_translate37 n c v hv y hy]
  have hyl := mem_allMasks_iff145.mp hy
  exact ⟨hN y hy, hN _ (mem_allMasks_iff145.mpr (by
    rw [length_xorM145 (hyl.trans (mem_allMasks_iff145.mp hv).symm), hyl]))⟩

private theorem collision (a b : Int) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    ((a + b) % 3 ≠ 0 ∧ (a - b) % 3 = 0) ∨ ((a - b) % 3 ≠ 0 ∧ (a + b) % 3 = 0) := by
  by_cases h : a % 3 = b % 3
  · left
    omega
  right
  omega

/-- No translation can flip just one term of a nonvanishing sum with more than one term. -/
theorem no_single_flip (hN : Never3_145 n c) (hs : 1 < supp145 n c)
    (hv : v ∈ allMasks n) (hw : w ∈ support n c)
    (hfix : ∀ u ∈ support n c, u ≠ w → dotB u v = false) : dotB w v = false := by
  obtain ⟨hw', hc⟩ := mem_support.mp hw
  cases hd : dotB w v with
  | false => rfl
  | true =>
    have hzero : ∀ y ∈ allMasks n, spec145 n (fixPart37 v c) y % 3 = 0 := by
      intro y hy
      have hflip : spec145 n (flipPart37 v c) y % 3 = (c w * chiZ w y) % 3 := by
        rw [← spec_indicator37 n w hw' (c w) y]
        apply spec_emod145
        intro u hu
        by_cases e : u = w
        · simp [e, flipPart37, hd]
        by_cases h : c u % 3 = 0
        · cases hu' : dotB u v <;> simp [e, flipPart37, hu', h]
        simp [e, flipPart37, hfix u (mem_support.mpr ⟨hu, h⟩) e]
      obtain ⟨h₁, h₂⟩ := translated hN hv hy
      have hb : spec145 n (flipPart37 v c) y % 3 ≠ 0 := by
        rw [hflip]
        rcases chiZ_pm w y with e | e <;> rw [e] <;> omega
      exact Classical.byContradiction fun ha =>
        (collision _ _ ha hb).elim (fun h => h₂ h.2) (fun h => h₁ h.2)
    have hu := spec_zero145 n (fixPart37 v c) hzero
    have hle := nodup_length_le_gen145 _ [w] (nodup_support n c) (by
      intro u h
      by_cases e : u = w
      · simp [e]
      obtain ⟨hm, hn⟩ := mem_support.mp h
      exact False.elim (hn (by simpa [fixPart37, hfix u h e] using hu u hm)))
    rw [support_length, List.length_singleton] at hle
    omega

/-- Directions present only on the first half. -/
def extra (n : Nat) (g f : List Bool → Int) : List (List Bool) :=
  (allMasks n).filter (fun w => decide (g w % 3 ≠ 0 ∧ f w % 3 = 0))

theorem mem_extra : w ∈ extra n g f ↔ w ∈ support n g ∧ f w % 3 = 0 := by
  simp only [extra, List.mem_filter, decide_eq_true_eq, mem_support, and_assoc]

private theorem pair_count (n : Nat) (a b : List Bool → Int) :
    let plus := fun w => a w + b w
    let minus := fun w => a w - b w
    supp145 n a + supp145 n b =
      supp145 n plus + (extra n plus minus).length + 2 * (extra n minus plus).length := by
  dsimp only
  unfold supp145 extra
  simp only [← List.countP_eq_length_filter]
  induction allMasks n with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    generalize a w = x, b w = y
    by_cases hx : x % 3 = 0
    · have hp : (x + y) % 3 = 0 ↔ y % 3 = 0 := by omega
      have hm : (x - y) % 3 = 0 ↔ y % 3 = 0 := by omega
      simp [hx, ne_eq, hp, hm] at *
      omega
    by_cases hy : y % 3 = 0
    · have hp : (x + y) % 3 ≠ 0 := by omega
      have hm : (x - y) % 3 ≠ 0 := by omega
      simp [hx, hy, hp, hm] at *
      omega
    rcases collision x y hx hy with ⟨hp, hm⟩ | ⟨hm, hp⟩ <;>
      simp [hx, hy, hp, hm] at * <;> omega

private theorem choose_pair (hs : 1 < supp145 n c) :
    ∃ (v μ w : List Bool), v ∈ allMasks n ∧ μ.length = n ∧ dotB μ v = true ∧
      w ∈ support n c ∧ dotB w v = false ∧ xorM145 w μ ∈ support n c := by
  rw [← support_length] at hs
  obtain ⟨x, y, hxy, hx, hy⟩ :
      ∃ x y, x ≠ y ∧ x ∈ support n c ∧ y ∈ support n c := by
    have nd := nodup_support n c
    generalize support n c = L at nd hs ⊢
    cases L with
    | nil => simp_all
    | cons x xs =>
      cases xs with
      | nil => simp_all
      | cons y ys =>
        refine ⟨x, y, ?_, by simp, by simp⟩
        intro e
        exact (List.nodup_cons.mp nd).1 (by simp [e])
  have lx := row_length hx
  have ly := row_length hy
  have lxy := lx.trans ly.symm
  let μ := xorM145 x y
  have lμ : μ.length = n := (length_xorM145 lxy).trans lx
  obtain ⟨v, hv, hd⟩ : ∃ v ∈ allMasks n, dotB μ v = true := by
    apply Classical.byContradiction
    intro h
    apply hxy
    apply eq_of_xorM_zeros145 x y lxy
    rw [lx]
    apply eq_zeros_of_getD145 n μ lμ
    intro j _
    rw [← dotB_unitM145 n j μ lμ, dotB_comm145 _ _ ((length_unitM145 n j).trans lμ.symm)]
    exact Bool.eq_false_iff.mpr fun e =>
      h ⟨_, mem_allMasks_iff145.mpr (length_unitM145 n j), e⟩
  have xμ : xorM145 x μ = y := by
    unfold μ
    rw [xorM_comm145 x y, xorM_comm145 x, xor_xor145 y x lxy.symm]
  have yμ : xorM145 y μ = x := (xorM_comm145 y μ).trans (xor_xor145 x y lxy)
  cases h : dotB x v with
  | false => exact ⟨v, μ, x, hv, lμ, hd, hx, h, xμ.symm ▸ hy⟩
  | true =>
    refine ⟨v, μ, y, hv, lμ, hd, hy, ?_, yμ.symm ▸ hx⟩
    rw [← xμ, dotB_xorM145 _ _ _ (lx.trans lμ.symm), h, hd]
    rfl

private theorem halves_never (hN : Never3_145 n c) (hv : v ∈ allMasks n) (lμ : μ.length = n) :
    let a := fixPart37 v c
    let b := shift145 μ (flipPart37 v c)
    Never3_145 n (fun w => a w + b w) ∧ Never3_145 n (fun w => a w - b w) := by
  have both (y : List Bool) (hy : y ∈ allMasks n) :
      spec145 n (fun w => fixPart37 v c w + shift145 μ (flipPart37 v c) w) y % 3 ≠ 0 ∧
      spec145 n (fun w => fixPart37 v c w - shift145 μ (flipPart37 v c) w) y % 3 ≠ 0 := by
    obtain ⟨h₁, h₂⟩ := translated hN hv hy
    rw [spec_add37, spec_sub37, spec_shift145 n μ lμ]
    rcases chiZ_pm μ y with e | e <;> rw [e] <;> omega
  exact ⟨fun y hy => (both y hy).1, fun y hy => (both y hy).2⟩

/-- Both halves together, along with μ, span the old directions. -/
private theorem recover (c : List Bool → Int) (v : List Bool) (lμ : μ.length = n) :
    let a := fixPart37 v c
    let b := shift145 μ (flipPart37 v c)
    ∀ y, dotB μ y = false →
      (∀ w ∈ support n (fun w => a w + b w), dotB w y = false) →
      (∀ w ∈ support n (fun w => a w - b w), dotB w y = false) →
      ∀ w ∈ support n c, dotB w y = false := by
  intro a b y hμ hg hf w hw
  have h (u : List Bool) (hu : u ∈ allMasks n) (hn : a u % 3 ≠ 0 ∨ b u % 3 ≠ 0) :
      dotB u y = false := by
    by_cases hp : (a u + b u) % 3 = 0
    · have hm : (a u - b u) % 3 ≠ 0 := by omega
      exact hf u (mem_support.mpr ⟨hu, hm⟩)
    exact hg u (mem_support.mpr ⟨hu, hp⟩)
  have he := (row_length hw).trans lμ.symm
  obtain ⟨hw', hc⟩ := mem_support.mp hw
  cases hd : dotB w v with
  | false => exact h w hw' (.inl (by simpa [a, fixPart37, hd] using hc))
  | true =>
    have hu := h (xorM145 w μ) (mem_allMasks_iff145.mpr ((length_xorM145 he).trans
      (mem_allMasks_iff145.mp hw'))) (.inr (by simpa [b, shift145, xor_xor145 w μ he,
        flipPart37, hd] using hc))
    simpa [dotB_xorM145 w μ y he, hμ] using hu

/-- Choose the half g with more surviving pairs. The shared directions
are the s unpaired signs, and each other direction comes from two signs. -/
theorem split_pairs (hN : Never3_145 n c) (hs : 1 < supp145 n c) :
    ∃ (μ : List Bool) (g f : List Bool → Int) (s : Nat),
      let p := (extra n g f).length
      let q := (extra n f g).length
      μ.length = n ∧ Never3_145 n g ∧ Never3_145 n f ∧ q ≤ p ∧ 0 < p + q ∧
      supp145 n c = s + 2 * (p + q) ∧ supp145 n g = s + p ∧ supp145 n f = s + q ∧
      ∀ y, dotB μ y = false → (∀ u ∈ support n g, dotB u y = false) →
        (∀ u ∈ support n f, dotB u y = false) → ∀ u ∈ support n c, dotB u y = false := by
  obtain ⟨v, μ, w, hv, lμ, hd, hw, hfix, hwμ⟩ := choose_pair hs
  let a := fixPart37 v c
  let b := shift145 μ (flipPart37 v c)
  let g := fun u => a u + b u
  let f := fun u => a u - b u
  let s := (allMasks n).countP (fun u => decide (g u % 3 ≠ 0 ∧ f u % 3 ≠ 0))
  have hg : supp145 n g = s + (extra n g f).length := by
    unfold supp145 s extra
    rw [← List.countP_eq_length_filter]
    apply countP_add145
    intro u _
    by_cases h : f u % 3 = 0 <;> simp [h]
  have hf : supp145 n f = s + (extra n f g).length := by
    unfold supp145 s extra
    rw [← List.countP_eq_length_filter]
    apply countP_add145
    intro u _
    by_cases h : g u % 3 = 0 <;> simp [h]
  have he : supp145 n c = supp145 n a + supp145 n b := by
    unfold b
    rw [supp_shift145 n μ lμ]
    apply countP_add145
    intro u _
    cases h : dotB u v <;> simp [a, fixPart37, flipPart37, h]
  have hc : supp145 n c = s + 2 * ((extra n g f).length + (extra n f g).length) := by
    rw [he, pair_count n a b]
    change supp145 n g + (extra n g f).length + 2 * (extra n f g).length = _
    omega
  have ha : a w % 3 ≠ 0 := by simpa [a, fixPart37, hfix] using (mem_support.mp hw).2
  have hb : b w % 3 ≠ 0 := by
    have e := dotB_xorM145 w μ v ((row_length hw).trans lμ.symm)
    simpa [b, shift145, flipPart37, e, hd, hfix] using (mem_support.mp hwμ).2
  have hp : 0 < (extra n g f).length + (extra n f g).length := by
    have hw' := (mem_support.mp hw).1
    rcases collision _ _ ha hb with ⟨h, h'⟩ | ⟨h, h'⟩
    · have hmem : w ∈ extra n g f := mem_extra.mpr ⟨mem_support.mpr ⟨hw', h⟩, h'⟩
      have := List.length_pos_of_mem hmem
      omega
    · have hmem : w ∈ extra n f g := mem_extra.mpr ⟨mem_support.mpr ⟨hw', h⟩, h'⟩
      have := List.length_pos_of_mem hmem
      omega
  obtain ⟨ng, nf⟩ := halves_never hN hv lμ
  rcases Nat.le_total (extra n f g).length (extra n g f).length with h | h
  · exact ⟨μ, g, f, s, lμ, ng, nf, h, hp, hc, hg, hf, recover c v lμ⟩
  · exact ⟨μ, f, g, s, lμ, nf, ng, h, by omega, by omega, hf, hg,
      fun y hμ h₁ h₂ => recover c v lμ y hμ h₂ h₁⟩

end SignPairs
