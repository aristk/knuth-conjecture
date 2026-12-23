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

theorem chiZ_zeros37 (n : Nat) (y : List Bool) : chiZ (zerosM145 n) y = 1 := by
  simp [chiZ, dotB_zerosM145, signZ]

/-- Lemma `nz` in spectral form: a function that never vanishes mod `3` has `Q(H) <= 10`. -/
theorem nz_spec37 (n : Nat) (c : List Bool → Int) (hN : Never3_145 n c) : Q37 n c ≤ 10 := by
  have h := tg145 n c (greedy145 n [] (freqs37 n c)) hN (greedy_freqs_length37 n c)
    (greedy_freqs_indep37 n c)
    (fun b hb => ((mem_freqs37 n c b).mp (greedy_freqs_mem37 n c b hb)).2.2)
  unfold Q37 rank37
  omega
