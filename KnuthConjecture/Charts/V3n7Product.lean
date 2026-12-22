import KnuthConjecture.Charts.V3n7Split

set_option autoImplicit false

/-- `v` is a combination of the rows `M`. -/
def InSpan37 (n : Nat) (M : List (List Bool)) (v : List Bool) : Prop :=
  ∃ e ∈ allMasks M.length, comb145 n M e = v

theorem inSpan_mem37 (n : Nat) (M : List (List Bool)) (hM : ∀ b ∈ M, b.length = n)
    (v : List Bool) (hv : v ∈ M) : InSpan37 n M v :=
  mem_span37 n M hM v hv

theorem inSpan_zero37 (n : Nat) (M : List (List Bool)) : InSpan37 n M (zerosM145 n) :=
  ⟨zerosM145 M.length, mem_allMasks_iff145.mpr (length_zerosM145 _), comb_zerosM145 n M⟩

theorem inSpan_xor37 (n : Nat) (M : List (List Bool)) (hM : ∀ b ∈ M, b.length = n)
    (a b : List Bool) (ha : InSpan37 n M a) (hb : InSpan37 n M b) :
    InSpan37 n M (xorM145 a b) := by
  obtain ⟨e, he, hea⟩ := ha
  obtain ⟨e', he', heb⟩ := hb
  have hel : e.length = M.length := mem_allMasks_iff145.mp he
  have hel' : e'.length = M.length := mem_allMasks_iff145.mp he'
  refine ⟨xorM145 e e', mem_allMasks_iff145.mpr ?_, ?_⟩
  · rw [length_xorM145 (by rw [hel, hel'])]
    exact hel
  · rw [comb_xorM145 n M hM e e' hel hel', hea, heb]

/-- Rows that lie in the span of `M` generate only elements of the span of `M`. -/
theorem inSpan_trans37 (n : Nat) (M G : List (List Bool)) (hM : ∀ b ∈ M, b.length = n)
    (hG : ∀ g ∈ G, InSpan37 n M g) (v : List Bool) (hv : InSpan37 n G v) : InSpan37 n M v := by
  obtain ⟨x, hx, rfl⟩ := hv
  exact comb_span37 n M hM G hG x hx

theorem xor_cancel_left37 (a x : List Bool) (h : a.length = x.length) :
    xorM145 a (xorM145 a x) = x := by
  rw [← xorM_assoc145, xorM_self145, xorM_comm145, xorM_zerosM145 x _ h.symm]

theorem xor_inj_left37 (a x y : List Bool) (hx : a.length = x.length) (hy : a.length = y.length)
    (h : xorM145 a x = xorM145 a y) : x = y := by
  rw [← xor_cancel_left37 a x hx, h, xor_cancel_left37 a y hy]

theorem xor_zeros_left37 (a : List Bool) (n : Nat) (h : a.length = n) :
    xorM145 (zerosM145 n) a = a := by
  rw [xorM_comm145, xorM_zerosM145 a n h]

/-- The convolution of two spectra: `spec c1 * spec c2 = spec (conv37 n c1 c2)`. -/
def conv37 (n : Nat) (c1 c2 : List Bool → Int) (w : List Bool) : Int :=
  ((allMasks n).map (fun β => c2 β * c1 (xorM145 w β))).sum

theorem spec_mul37 (n : Nat) (c1 c2 : List Bool → Int) (y : List Bool) :
    spec145 n c1 y * spec145 n c2 y = spec145 n (conv37 n c1 c2) y := by
  have e2 : spec145 n c2 y = ((allMasks n).map (fun β => c2 β * chiZ β y)).sum := rfl
  have s1 : spec145 n c1 y * spec145 n c2 y
      = ((allMasks n).map (fun β => c2 β * spec145 n (shift145 β c1) y)).sum := by
    rw [e2, ← sum_map_mul_left_int]
    apply congrArg
    apply List.map_congr_left
    intro β hβ
    rw [spec_shift145 n β (mem_allMasks_iff145.mp hβ) c1 y, Int.mul_left_comm,
      Int.mul_comm (spec145 n c1 y) (chiZ β y)]
  have s2 : ((allMasks n).map (fun β => c2 β * spec145 n (shift145 β c1) y)).sum
      = ((allMasks n).map (fun β =>
          ((allMasks n).map (fun w => c2 β * (c1 (xorM145 w β) * chiZ w y))).sum)).sum := by
    apply congrArg
    apply List.map_congr_left
    intro β _
    unfold spec145 shift145
    rw [sum_map_mul_left_int]
  rw [s1, s2, sum_swap145]
  unfold spec145 conv37
  apply congrArg
  apply List.map_congr_left
  intro w _
  rw [← sum_map_mul_right145]
  apply congrArg
  apply List.map_congr_left
  intro β _
  rw [Int.mul_assoc]

/-- A pointwise product that vanishes mod `3` has convolution coefficients that vanish mod `3`. -/
theorem conv_coeff37 (n : Nat) (c1 c2 : List Bool → Int)
    (h : ∀ y ∈ allMasks n, (spec145 n c1 y * spec145 n c2 y) % 3 = 0) :
    ∀ w ∈ allMasks n, conv37 n c1 c2 w % 3 = 0 := by
  apply spec_zero145 n (conv37 n c1 c2)
  intro y hy
  rw [← spec_mul37]
  exact h y hy

theorem mul_ne_zero_emod37 (a b : Int) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) : (a * b) % 3 ≠ 0 := by
  rw [Int.mul_emod]
  rcases res3_145 a with h1 | h1 | h1 <;> rcases res3_145 b with h2 | h2 | h2 <;>
    rw [h1, h2] <;> omega

/-- If `spec c1 * spec c2` vanishes mod `3`, then for every pair of supported frequencies
    `(alpha, beta)` there is a second `beta' != beta` with `c2 beta' != 0` and
    `c1 (alpha + beta + beta') != 0`: the sum `alpha + beta` is not represented once. -/
theorem nus37 (n : Nat) (c1 c2 : List Bool → Int)
    (h : ∀ y ∈ allMasks n, (spec145 n c1 y * spec145 n c2 y) % 3 = 0)
    (α β : List Bool) (hα : α ∈ allMasks n) (hβ : β ∈ allMasks n)
    (h1 : c1 α % 3 ≠ 0) (h2 : c2 β % 3 ≠ 0) :
    ∃ β' ∈ allMasks n, β' ≠ β ∧ c1 (xorM145 (xorM145 α β) β') % 3 ≠ 0 ∧ c2 β' % 3 ≠ 0 := by
  have hαl : α.length = n := mem_allMasks_iff145.mp hα
  have hβl : β.length = n := mem_allMasks_iff145.mp hβ
  have hμ : xorM145 α β ∈ allMasks n :=
    mem_allMasks_iff145.mpr (by rw [length_xorM145 (by rw [hαl, hβl]), hαl])
  have hconv := conv_coeff37 n c1 c2 h (xorM145 α β) hμ
  by_cases hex : ∃ β' ∈ allMasks n, β' ≠ β ∧ c1 (xorM145 (xorM145 α β) β') % 3 ≠ 0 ∧ c2 β' % 3 ≠ 0
  · exact hex
  exfalso
  unfold conv37 at hconv
  have hterm : ∀ β' ∈ allMasks n,
      (c2 β' * c1 (xorM145 (xorM145 α β) β')) % 3
        = (if β' = β then c2 β' * c1 (xorM145 (xorM145 α β) β') else 0) % 3 := by
    intro β' hβ'
    by_cases hb : β' = β
    · rw [ite_eq_left hb]
    · rw [ite_eq_right hb]
      by_cases hc : c1 (xorM145 (xorM145 α β) β') % 3 = 0
      · rw [Int.mul_emod, hc]; simp
      · by_cases hd : c2 β' % 3 = 0
        · rw [Int.mul_emod, hd]; simp
        · exact absurd ⟨β', hβ', hb, hc, hd⟩ hex
  have hsum := sum_emod145 (allMasks n) (fun β' => c2 β' * c1 (xorM145 (xorM145 α β) β'))
    (fun β' => if β' = β then c2 β' * c1 (xorM145 (xorM145 α β) β') else 0) hterm
  rw [sum_indicator_gen145 (allMasks n) (nodup_allMasks145 n) β hβ
    (fun β' => c2 β' * c1 (xorM145 (xorM145 α β) β'))] at hsum
  have h0 : (c2 β * c1 (xorM145 (xorM145 α β) β)) % 3 = 0 := (hconv.symm.trans hsum).symm
  rw [xor_xor145 α β (by rw [hαl, hβl])] at h0
  exact mul_ne_zero_emod37 _ _ h2 h1 h0

/-- The pairing for a period: for a fixed frequency `alpha` and a changed frequency `beta` there
    is another pair `(alpha', beta')` with the same sum. -/
theorem period_nus37 (n : Nat) (c : List Bool → Int) (v : List Bool) (hv : v ∈ allMasks n)
    (hp : IsPeriod37 n c v) (α β : List Bool) (hα : α ∈ allMasks n) (hβ : β ∈ allMasks n)
    (h1 : fixPart37 v c α % 3 ≠ 0) (h2 : flipPart37 v c β % 3 ≠ 0) :
    ∃ α' ∈ allMasks n, ∃ β' ∈ allMasks n, α' ≠ α ∧ β' ≠ β ∧ xorM145 α' β' = xorM145 α β ∧
      fixPart37 v c α' % 3 ≠ 0 ∧ flipPart37 v c β' % 3 ≠ 0 := by
  obtain ⟨β', hβ', hne, hc1, hc2⟩ := nus37 n (fixPart37 v c) (flipPart37 v c)
    (split_mul37 n c v hv hp) α β hα hβ h1 h2
  have hαl : α.length = n := mem_allMasks_iff145.mp hα
  have hβl : β.length = n := mem_allMasks_iff145.mp hβ
  have hβ'l : β'.length = n := mem_allMasks_iff145.mp hβ'
  have hμl : (xorM145 α β).length = n := by rw [length_xorM145 (by rw [hαl, hβl]), hαl]
  have hsum : xorM145 (xorM145 (xorM145 α β) β') β' = xorM145 α β :=
    xor_xor145 (xorM145 α β) β' (by rw [hμl, hβ'l])
  refine ⟨xorM145 (xorM145 α β) β', mem_allMasks_iff145.mpr ?_, β', hβ', ?_, hne, hsum, hc1, hc2⟩
  · rw [length_xorM145 (by rw [hμl, hβ'l]), hμl]
  · intro heq
    rw [heq] at hsum
    exact hne (xor_inj_left37 α β' β (by rw [hαl, hβ'l]) (by rw [hαl, hβl]) hsum)

theorem fix_supp37 (v : List Bool) (c : List Bool → Int) (w : List Bool) :
    fixPart37 v c w % 3 ≠ 0 ↔ (dotB w v = false ∧ c w % 3 ≠ 0) := by
  unfold fixPart37
  by_cases h : dotB w v = false
  · simp [h]
  · simp [h]

theorem flip_supp37 (v : List Bool) (c : List Bool → Int) (w : List Bool) :
    flipPart37 v c w % 3 ≠ 0 ↔ (dotB w v = true ∧ c w % 3 ≠ 0) := by
  unfold flipPart37
  by_cases h : dotB w v = true
  · simp [h]
  · simp [h]

theorem length_filter_split37 {α : Type} (p : α → Bool) : ∀ (l : List α),
    l.length = (l.filter p).length + (l.filter (fun a => !p a)).length := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hp : p a
    · simp only [List.filter_cons, hp, List.length_cons, Bool.not_false]
      simp
      omega
    · simp only [List.filter_cons, hp, List.length_cons, Bool.not_true]
      simp
      omega
