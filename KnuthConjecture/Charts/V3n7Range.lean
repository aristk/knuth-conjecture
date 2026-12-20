import KnuthConjecture.Charts.V3n7Bridge

set_option autoImplicit false

/-- The nonzero frequencies of the spectrum `c` on `F_2^n`: the set `T` of the paper. -/
def freqs37 (n : Nat) (c : List Bool → Int) : List (List Bool) :=
  (allMasks n).filter (fun w => decide (w ≠ zerosM145 n ∧ c w % 3 ≠ 0))

/-- The rank of `T`, as the length of a greedy basis of it. -/
def rank37 (n : Nat) (c : List Bool → Int) : Nat :=
  (greedy145 n [] (freqs37 n c)).length

/-- `Q(H) = 6 rank T - 2 |T|` of the paper, for the function `H` with spectrum `c`. -/
def Q37 (n : Nat) (c : List Bool → Int) : Int :=
  6 * (rank37 n c : Int) - 2 * (nc145 n c : Int)

theorem mem_freqs37 (n : Nat) (c : List Bool → Int) (w : List Bool) :
    w ∈ freqs37 n c ↔ w.length = n ∧ w ≠ zerosM145 n ∧ c w % 3 ≠ 0 := by
  unfold freqs37
  rw [List.mem_filter, mem_allMasks_iff145]
  simp only [decide_eq_true_eq]

theorem nodup_freqs37 (n : Nat) (c : List Bool → Int) : (freqs37 n c).Nodup :=
  List.Pairwise.filter _ (nodup_allMasks145 n)

theorem nc_eq_length_freqs37 (n : Nat) (c : List Bool → Int) :
    nc145 n c = (freqs37 n c).length := by
  unfold nc145 freqs37
  rw [List.countP_eq_length_filter]

theorem indep_tail37 (n : Nat) (w : List Bool) (B : List (List Bool))
    (h : Indep145 n (w :: B)) : Indep145 n B := by
  intro x hx hz
  have hl : x.length = B.length := mem_allMasks_iff145.mp hx
  have h1 := h (false :: x) (mem_allMasks_iff145.mpr (by simp [hl])) (by
    rw [comb_cons_false145]
    exact hz)
  rw [List.length_cons, zerosM_succ145] at h1
  exact (List.cons.inj h1).2

theorem indep_head_not_span37 (n : Nat) (w : List Bool) (B : List (List Bool))
    (hw : w.length = n) (h : Indep145 n (w :: B)) :
    ¬ ∃ x ∈ allMasks B.length, comb145 n B x = w := by
  rintro ⟨x, hx, hxe⟩
  have hl : x.length = B.length := mem_allMasks_iff145.mp hx
  have h1 := h (true :: x) (mem_allMasks_iff145.mpr (by simp [hl])) (by
    rw [comb_cons_true145, hxe, xorM_self145, hw])
  rw [List.length_cons, zerosM_succ145] at h1
  exact absurd (List.cons.inj h1).1 (by decide)

theorem mem_span37 (n : Nat) : ∀ (B : List (List Bool)), (∀ b ∈ B, b.length = n) →
    ∀ w ∈ B, ∃ x ∈ allMasks B.length, comb145 n B x = w := by
  intro B
  induction B with
  | nil => intro _ w hw; simp at hw
  | cons b bs ih =>
    intro hB w hw
    have hb : b.length = n := hB b List.mem_cons_self
    have hbs : ∀ c ∈ bs, c.length = n := fun c hc => hB c (List.mem_cons_of_mem _ hc)
    rcases List.mem_cons.mp hw with rfl | hw'
    · refine ⟨true :: zerosM145 bs.length,
        mem_allMasks_iff145.mpr (by simp [length_zerosM145]), ?_⟩
      rw [comb_cons_true145, comb_zerosM145]
      exact xorM_zerosM145 _ n hb
    · obtain ⟨x, hx, hxe⟩ := ih hbs w hw'
      refine ⟨false :: x, mem_allMasks_iff145.mpr (by simp [mem_allMasks_iff145.mp hx]), ?_⟩
      rw [comb_cons_false145, hxe]

theorem indep_nodup37 (n : Nat) : ∀ (B : List (List Bool)), (∀ b ∈ B, b.length = n) →
    Indep145 n B → B.Nodup := by
  intro B
  induction B with
  | nil => intro _ _; exact List.nodup_nil
  | cons b bs ih =>
    intro hB hI
    have hb : b.length = n := hB b List.mem_cons_self
    have hbs : ∀ c ∈ bs, c.length = n := fun c hc => hB c (List.mem_cons_of_mem _ hc)
    refine List.nodup_cons.mpr ⟨?_, ih hbs (indep_tail37 n b bs hI)⟩
    intro hmem
    exact indep_head_not_span37 n b bs hb hI (mem_span37 n bs hbs b hmem)

theorem ne_zeros_of_indep37 (n : Nat) : ∀ (B : List (List Bool)), (∀ b ∈ B, b.length = n) →
    Indep145 n B → ∀ b ∈ B, b ≠ zerosM145 n := by
  intro B
  induction B with
  | nil => intro _ _ b hb; simp at hb
  | cons b0 bs ih =>
    intro hB hI b hb
    have hb0 : b0.length = n := hB b0 List.mem_cons_self
    have hbs : ∀ c ∈ bs, c.length = n := fun c hc => hB c (List.mem_cons_of_mem _ hc)
    rcases List.mem_cons.mp hb with rfl | hb'
    · intro hz
      have h1 := hI (true :: zerosM145 bs.length)
        (mem_allMasks_iff145.mpr (by simp [length_zerosM145])) (by
          rw [comb_cons_true145, comb_zerosM145, xorM_zerosM145 _ n hb0]
          exact hz)
      rw [List.length_cons, zerosM_succ145] at h1
      exact absurd (List.cons.inj h1).1 (by decide)
    · exact ih hbs (indep_tail37 n b0 bs hI) b hb'

theorem comb_span37 (n : Nat) (M : List (List Bool)) (hM : ∀ b ∈ M, b.length = n) :
    ∀ (G : List (List Bool)), (∀ g ∈ G, ∃ e ∈ allMasks M.length, comb145 n M e = g) →
    ∀ x ∈ allMasks G.length, ∃ e ∈ allMasks M.length, comb145 n M e = comb145 n G x := by
  intro G
  induction G with
  | nil =>
    intro _ x hx
    refine ⟨zerosM145 M.length, mem_allMasks_iff145.mpr (length_zerosM145 _), ?_⟩
    have : x = [] := List.eq_nil_of_length_eq_zero (by simpa using mem_allMasks_iff145.mp hx)
    subst this
    exact comb_zerosM145 n M
  | cons g gs ih =>
    intro hsp x hx
    have hxl : x.length = gs.length + 1 := by simpa using mem_allMasks_iff145.mp hx
    cases x with
    | nil => simp at hxl
    | cons p xs =>
      have hxs : xs.length = gs.length := by simpa using hxl
      obtain ⟨e', he', hee'⟩ := ih (fun g' hg' => hsp g' (List.mem_cons_of_mem _ hg')) xs
        (mem_allMasks_iff145.mpr hxs)
      cases p
      · exact ⟨e', he', by rw [comb_cons_false145]; exact hee'⟩
      · obtain ⟨e, he, hee⟩ := hsp g List.mem_cons_self
        have hel : e.length = M.length := mem_allMasks_iff145.mp he
        have hel' : e'.length = M.length := mem_allMasks_iff145.mp he'
        refine ⟨xorM145 e e', mem_allMasks_iff145.mpr ?_, ?_⟩
        · rw [length_xorM145 (by rw [hel, hel'])]
          exact hel
        · rw [comb_xorM145 n M hM e e' hel hel', hee, hee', comb_cons_true145]

/-- The exchange lemma: an independent family inside the span of the list `M` has at most
    `|M|` members. -/
theorem indep_le_span37 (n : Nat) (M G : List (List Bool)) (hM : ∀ b ∈ M, b.length = n)
    (hG : ∀ g ∈ G, g.length = n) (hI : Indep145 n G)
    (hsp : ∀ g ∈ G, ∃ e ∈ allMasks M.length, comb145 n M e = g) : G.length ≤ M.length := by
  have hnd : ((allMasks G.length).map (comb145 n G)).Nodup :=
    nodup_map_on_gen145 _ _ (nodup_allMasks145 _)
      (fun a ha b hb h => comb_inj145 n G hG hI ha hb h)
  have hsub : ∀ a ∈ (allMasks G.length).map (comb145 n G),
      a ∈ (allMasks M.length).map (comb145 n M) := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e, he, hee⟩ := comb_span37 n M hM G hsp x hx
    exact List.mem_map.mpr ⟨e, he, hee⟩
  have h := nodup_length_le_gen145 _ _ hnd hsub
  rw [List.length_map, length_allMasks145, List.length_map, length_allMasks145] at h
  exact (Nat.pow_le_pow_iff_right (by decide)).mp h

theorem freqs_length37 (n : Nat) (c : List Bool → Int) :
    ∀ w ∈ freqs37 n c, w.length = n := fun w hw => ((mem_freqs37 n c w).mp hw).1

theorem greedy_freqs_length37 (n : Nat) (c : List Bool → Int) :
    ∀ b ∈ greedy145 n [] (freqs37 n c), b.length = n := by
  intro b hb
  obtain ⟨E0, hE0, hE0s⟩ := greedy_eq145 n (freqs37 n c) []
  rw [hE0, List.append_nil] at hb
  exact freqs_length37 n c b (hE0s b hb)

theorem greedy_freqs_mem37 (n : Nat) (c : List Bool → Int) :
    ∀ b ∈ greedy145 n [] (freqs37 n c), b ∈ freqs37 n c := by
  intro b hb
  obtain ⟨E0, hE0, hE0s⟩ := greedy_eq145 n (freqs37 n c) []
  rw [hE0, List.append_nil] at hb
  exact hE0s b hb

theorem greedy_freqs_indep37 (n : Nat) (c : List Bool → Int) :
    Indep145 n (greedy145 n [] (freqs37 n c)) :=
  greedy_indep145 n (freqs37 n c) [] (by simp) (freqs_length37 n c) (indep_nil145 n)

/-- An independent family of frequencies of `c` has at most `rank T` members. -/
theorem rank_ge37 (n : Nat) (c : List Bool → Int) (G : List (List Bool))
    (hI : Indep145 n G) (hG : ∀ g ∈ G, g ∈ freqs37 n c) : G.length ≤ rank37 n c := by
  refine indep_le_span37 n (greedy145 n [] (freqs37 n c)) G (greedy_freqs_length37 n c)
    (fun g hg => freqs_length37 n c g (hG g hg)) hI (fun g hg => ?_)
  exact greedy_span145 n (freqs37 n c) [] (by simp) (freqs_length37 n c) g (hG g hg)

/-- An independent list of supported frequencies is at most `nc` long. -/
theorem length_le_nc37 (n : Nat) (c : List Bool → Int) (G : List (List Bool))
    (hG : ∀ b ∈ G, b.length = n) (hI : Indep145 n G) (hs : ∀ b ∈ G, c b % 3 ≠ 0) :
    G.length ≤ nc145 n c := by
  rw [nc_eq_length_freqs37]
  exact nodup_length_le_gen145 G _ (indep_nodup37 n G hG hI)
    (fun b hb => (mem_freqs37 n c b).mpr ⟨hG b hb, ne_zeros_of_indep37 n G hG hI b hb, hs b hb⟩)

/-- For independent rows every pattern of values of the forms occurs at a point of the cube. -/
theorem exists_point_indep37 (n : Nat) (G : List (List Bool)) (hG : ∀ b ∈ G, b.length = n)
    (hI : Indep145 n G) (t : List Bool) (ht : t.length = G.length) :
    ∃ y ∈ allMasks n, G.map (fun b => dotB b y) = t := by
  obtain ⟨C, hC, hCs⟩ := greedy_eq145 n (unitsM145 n) G
  have hU : ∀ u ∈ unitsM145 n, u.length = n := by
    intro u hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    exact length_unitM145 n j
  have hrows : ∀ b ∈ C ++ G, b.length = n := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hU b (hCs b hb)
    · exact hG b hb
  have hI' : Indep145 n (C ++ G) := by
    rw [← hC]
    exact greedy_indep145 n _ _ hG hU hI
  have hA : Ann0_145 n (C ++ G) := by
    refine ann0_of_units145 n _ hrows (fun j hj => ?_)
    have hmem : unitM145 n j ∈ unitsM145 n :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    have := greedy_span145 n (unitsM145 n) G hG hU _ hmem
    rw [hC] at this
    exact this
  have hlen : (C ++ G).length = n :=
    Nat.le_antisymm (length_le_of_indep145 n _ hrows hI')
      (length_ge_of_ann0_145 n _ hrows hA)
  have htm : zerosM145 C.length ++ t ∈ allMasks n := by
    rw [mem_allMasks_iff145, List.length_append, length_zerosM145, ht, ← List.length_append]
    exact hlen
  obtain ⟨y, hy, hye⟩ := phi_surj145 n (C ++ G) hrows hA hlen htm
  refine ⟨y, hy, ?_⟩
  unfold phi145 at hye
  rw [List.map_append] at hye
  exact (List.append_inj hye (by simp [length_zerosM145])).2

theorem spec_add37 (n : Nat) (f g : List Bool → Int) (y : List Bool) :
    spec145 n (fun w => f w + g w) y = spec145 n f y + spec145 n g y := by
  unfold spec145
  rw [← sum_map_add_int]
  congr 1
  apply List.map_congr_left
  intro w _
  rw [Int.add_mul]

theorem spec_indicator37 (n : Nat) (u : List Bool) (hu : u ∈ allMasks n) (a : Int)
    (y : List Bool) :
    spec145 n (fun w => if w = u then a else 0) y = a * chiZ u y := by
  unfold spec145
  have e : ∀ w ∈ allMasks n, (if w = u then a else 0) * chiZ w y
      = if w = u then a * chiZ w y else 0 := by
    intro w _
    by_cases h : w = u <;> simp [h]
  rw [List.map_congr_left e]
  exact sum_indicator_gen145 _ (nodup_allMasks145 n) u hu (fun w => a * chiZ w y)

theorem chiZ_zeros37 (n : Nat) (y : List Bool) : chiZ (zerosM145 n) y = 1 := by
  simp [chiZ, dotB_zerosM145, signZ]

/-- The spectrum with the constant coefficient lowered by `r`. -/
def shiftC37 (n : Nat) (c : List Bool → Int) (r : Int) : List Bool → Int :=
  fun w => c w + (if w = zerosM145 n then -r else 0)

theorem spec_shiftC37 (n : Nat) (c : List Bool → Int) (r : Int) (y : List Bool) :
    spec145 n (shiftC37 n c r) y = spec145 n c y - r := by
  have hz : zerosM145 n ∈ allMasks n := mem_allMasks_iff145.mpr (length_zerosM145 n)
  have h := spec_add37 n c (fun w => if w = zerosM145 n then -r else 0) y
  have h2 := spec_indicator37 n (zerosM145 n) hz (-r) y
  rw [chiZ_zeros37] at h2
  show spec145 n (fun w => c w + (if w = zerosM145 n then -r else 0)) y = _
  rw [h, h2]
  omega

/-- Lemma `range`(a): two independent frequencies and a constant take every value mod `3`. -/
theorem range_a37 (n : Nat) (c : List Bool → Int) (w1 w2 : List Bool)
    (hG : ∀ b ∈ [w1, w2], b.length = n) (hI : Indep145 n [w1, w2])
    (h1 : c w1 % 3 ≠ 0) (h2 : c w2 % 3 ≠ 0) (hnc : nc145 n c = 2) (r : Int) :
    ∃ y ∈ allMasks n, spec145 n c y % 3 = r % 3 := by
  have hl1 : w1.length = n := hG w1 (by simp)
  have hl2 : w2.length = n := hG w2 (by simp)
  have hnd := indep_nodup37 n _ hG hI
  have hne12 : w1 ≠ w2 := by simpa using hnd
  have hz := ne_zeros_of_indep37 n _ hG hI
  have hz1 : w1 ≠ zerosM145 n := hz w1 (by simp)
  have hz2 : w2 ≠ zerosM145 n := hz w2 (by simp)
  have hz0 : zerosM145 n ∈ allMasks n := mem_allMasks_iff145.mpr (length_zerosM145 n)
  have hw1 : w1 ∈ allMasks n := mem_allMasks_iff145.mpr hl1
  have hw2 : w2 ∈ allMasks n := mem_allMasks_iff145.mpr hl2
  have hsupp : ∀ w ∈ allMasks n, w ≠ zerosM145 n → c w % 3 ≠ 0 → w = w1 ∨ w = w2 := by
    intro w hw hwz hcw
    have hperm : [w1, w2].Perm (freqs37 n c) := by
      refine perm_of_nodup_subset145 _ _ hnd (fun b hb => ?_)
        (by rw [← nc_eq_length_freqs37, hnc]; exact Nat.le_refl 2)
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact (mem_freqs37 n c b).mpr ⟨hl1, hz1, h1⟩
      · have : b = w2 := by simpa using hb'
        subst this
        exact (mem_freqs37 n c b).mpr ⟨hl2, hz2, h2⟩
    have hmem : w ∈ freqs37 n c :=
      (mem_freqs37 n c w).mpr ⟨mem_allMasks_iff145.mp hw, hwz, hcw⟩
    simpa using hperm.mem_iff.mpr hmem
  obtain ⟨c3, hc3⟩ : ∃ c3 : List Bool → Int, c3 = fun w =>
      (if w = zerosM145 n then c (zerosM145 n) else 0) +
        ((if w = w1 then c w1 else 0) + (if w = w2 then c w2 else 0)) := ⟨_, rfl⟩
  have hmod : ∀ w ∈ allMasks n, c w % 3 = c3 w % 3 := by
    intro w hw
    rw [hc3]
    by_cases e0 : w = zerosM145 n
    · have n1 : ¬ w = w1 := fun h => hz1 (by rw [← h]; exact e0)
      have n2 : ¬ w = w2 := fun h => hz2 (by rw [← h]; exact e0)
      subst e0
      simp [n1, n2]
    · by_cases e1 : w = w1
      · have n2 : ¬ w = w2 := fun h => hne12 (by rw [← e1, ← h])
        subst e1
        simp [e0, n2]
      · by_cases e2 : w = w2
        · subst e2
          simp [e0, e1]
        · have hcw : c w % 3 = 0 := by
            by_cases hc : c w % 3 = 0
            · exact hc
            · rcases hsupp w hw e0 hc with h | h
              · exact absurd h e1
              · exact absurd h e2
          simp [e0, e1, e2, hcw]
  have hspec3 : ∀ y, spec145 n c3 y
      = c (zerosM145 n) + (c w1 * chiZ w1 y + c w2 * chiZ w2 y) := by
    intro y
    have s1 := spec_add37 n (fun w => if w = zerosM145 n then c (zerosM145 n) else 0)
      (fun w => (if w = w1 then c w1 else 0) + (if w = w2 then c w2 else 0)) y
    have s2 := spec_add37 n (fun w => if w = w1 then c w1 else 0)
      (fun w => if w = w2 then c w2 else 0) y
    have s3 := spec_indicator37 n (zerosM145 n) hz0 (c (zerosM145 n)) y
    have s4 := spec_indicator37 n w1 hw1 (c w1) y
    have s5 := spec_indicator37 n w2 hw2 (c w2) y
    rw [chiZ_zeros37] at s3
    rw [hc3, s1, s2, s3, s4, s5]
    omega
  have key : ∀ p q : Bool, ∃ y ∈ allMasks n, spec145 n c y % 3
      = (c (zerosM145 n) + (c w1 * signZ p + c w2 * signZ q)) % 3 := by
    intro p q
    obtain ⟨y, hy, hye⟩ := exists_point_indep37 n [w1, w2] hG hI [p, q] rfl
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hye
    refine ⟨y, hy, ?_⟩
    rw [spec_emod145 n c c3 hmod y, hspec3 y]
    unfold chiZ
    rw [hye.1, hye.2]
  have hfin : (c (zerosM145 n) + (c w1 * 1 + c w2 * 1)) % 3 = r % 3 ∨
      (c (zerosM145 n) + (c w1 * 1 + c w2 * (-1))) % 3 = r % 3 ∨
      (c (zerosM145 n) + (c w1 * (-1) + c w2 * 1)) % 3 = r % 3 ∨
      (c (zerosM145 n) + (c w1 * (-1) + c w2 * (-1))) % 3 = r % 3 := by
    have e1 : c w1 % 3 = 1 ∨ c w1 % 3 = 2 := by omega
    have e2 : c w2 % 3 = 1 ∨ c w2 % 3 = 2 := by omega
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
      rcases res3_145 (c (zerosM145 n)) with e0 | e0 | e0 <;>
      rcases res3_145 r with er | er | er <;> omega
  rcases hfin with h | h | h | h
  · obtain ⟨y, hy, hv⟩ := key false false
    exact ⟨y, hy, by rw [hv]; simpa [signZ] using h⟩
  · obtain ⟨y, hy, hv⟩ := key false true
    exact ⟨y, hy, by rw [hv]; simpa [signZ] using h⟩
  · obtain ⟨y, hy, hv⟩ := key true false
    exact ⟨y, hy, by rw [hv]; simpa [signZ] using h⟩
  · obtain ⟨y, hy, hv⟩ := key true true
    exact ⟨y, hy, by rw [hv]; simpa [signZ] using h⟩

/-- Lemma `nz` in spectral form: a function that never vanishes mod `3` has `Q(H) <= 10`. -/
theorem nz_spec37 (n : Nat) (c : List Bool → Int) (hN : Never3_145 n c) : Q37 n c ≤ 10 := by
  have h := tg145 n c (greedy145 n [] (freqs37 n c)) hN (greedy_freqs_length37 n c)
    (greedy_freqs_indep37 n c)
    (fun b hb => ((mem_freqs37 n c b).mp (greedy_freqs_mem37 n c b hb)).2.2)
  unfold Q37 rank37
  omega
