import KnuthConjecture.Charts.V14over5Layers
import KnuthConjecture.Charts.V14over5Spectrum

set_option autoImplicit false

/-!
# Sign sums on a binary cube

We use the same translation formulas for sums without zeros and for
translations preserving their zero set. The support includes the zero
frequency when its coefficient is nonzero modulo three.
-/

theorem countP_add145 {α : Type} (L : List α) (p q r : α → Bool)
    (h : ∀ x ∈ L, (if p x = true then 1 else 0)
      = (if q x = true then 1 else 0) + (if r x = true then 1 else 0)) :
    L.countP p = L.countP q + L.countP r := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.countP_cons]
    omega

theorem countP_unique145 {α : Type} [DecidableEq α] (L : List α) (hL : L.Nodup) (u : α)
    (hu : u ∈ L) (P : Prop) [Decidable P] :
    L.countP (fun w => decide (w = u ∧ P)) = if P then 1 else 0 := by
  induction L with
  | nil => simp at hu
  | cons a L ih =>
    have hnd := List.nodup_cons.mp hL
    by_cases hau : a = u
    · subst hau
      have h0 : L.countP (fun w => decide (w = a ∧ P)) = 0 := by
        rw [List.countP_eq_zero]
        intro w hw
        have : w ≠ a := fun h => hnd.1 (h ▸ hw)
        simp [this]
      rw [List.countP_cons, h0]
      by_cases hP : P <;> simp [hP]
    · have huL : u ∈ L := by
        rcases List.mem_cons.mp hu with h | h
        · exact absurd h.symm hau
        · exact h
      rw [List.countP_cons, ih hnd.2 huL]
      simp [hau]

/-- A function is nonzero at the zero mask or not: `supp = nc + 1` or `supp = nc`. -/
theorem supp_nc145 (n : Nat) (c : List Bool → Int) :
    supp145 n c = nc145 n c + (if c (zerosM145 n) % 3 ≠ 0 then 1 else 0) := by
  unfold supp145 nc145
  have hz : zerosM145 n ∈ allMasks n := mem_allMasks_iff145.mpr (length_zerosM145 n)
  have h := countP_unique145 (allMasks n) (nodup_allMasks145 n) (zerosM145 n) hz
    (c (zerosM145 n) % 3 ≠ 0)
  rw [← h]
  apply countP_add145
  intro w _
  by_cases hw : w = zerosM145 n
  · subst hw
    simp
  · simp [hw]

theorem sum_map_add_nat145 {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem countP_eq_sum_ite145 {α : Type} (L : List α) (p : α → Bool) :
    L.countP p = (L.map (fun x => if p x = true then 1 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]; omega

theorem eq_zeros_of_getD145 (n : Nat) (y : List Bool) (hy : y.length = n)
    (h : ∀ j, j < n → y.getD j false = false) : y = zerosM145 n := by
  apply List.ext_getElem (by rw [hy, length_zerosM145])
  intro j h1 h2
  have h3 := h j (by omega)
  have h4 : y.getD j false = y[j] := by simp [List.getD_eq_getElem?_getD, h1]
  rw [h4] at h3
  rw [h3]
  simp [zerosM145]

theorem map_eq_zeros145 (v : Nat → Bool) :
    ∀ L : List Nat, L.map v = zerosM145 L.length → ∀ p ∈ L, v p = false
  | [], _, p, hp => by cases hp
  | a :: L, h, p, hp => by
    have h' : v a :: L.map v = false :: zerosM145 L.length := h
    have h1 := List.cons.inj h'
    rcases List.mem_cons.mp hp with e | e
    · rw [e]
      exact h1.1
    · exact map_eq_zeros145 v L h1.2 p e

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

theorem ann0_of_span145 (n : Nat) (G L : List (List Bool)) (hG : ∀ g ∈ G, g.length = n)
    (hL : Ann0_145 n L) (hs : ∀ v ∈ L, ∃ x ∈ allMasks G.length, comb145 n G x = v) :
    Ann0_145 n G := by
  intro y hy hort
  apply hL y hy
  intro b hb
  obtain ⟨x, hx, rfl⟩ := hs b hb
  rw [dotB_comb145 n G hG x y (mem_allMasks_iff145.mp hx) (mem_allMasks_iff145.mp hy),
    map_dotB_zero145 hort]
  exact dotB_zerosM_right145 _ _

/-- The spectrum shifted by `μ`: `spec (shift μ c) y = χ_μ(y) · spec c y`. -/
def shift145 (μ : List Bool) (c : List Bool → Int) (w : List Bool) : Int := c (xorM145 w μ)

theorem xor_xor145 (w μ : List Bool) (h : w.length = μ.length) :
    xorM145 (xorM145 w μ) μ = w := by
  rw [xorM_assoc145, xorM_self145, xorM_zerosM145 w _ h]

theorem shift_perm145 (n : Nat) (μ : List Bool) (hμ : μ.length = n) :
    ((allMasks n).map (fun w => xorM145 w μ)).Perm (allMasks n) := by
  refine perm_of_nodup_subset145 _ _ (nodup_map_on_gen145 _ _ (nodup_allMasks145 _)
    (fun a ha b hb h => ?_)) (fun a ha => ?_) (by simp)
  · have hal : a.length = μ.length := by rw [hμ]; exact mem_allMasks_iff145.mp ha
    have hbl : b.length = μ.length := by rw [hμ]; exact mem_allMasks_iff145.mp hb
    rw [← xor_xor145 a μ hal, ← xor_xor145 b μ hbl, h]
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    have hwl : w.length = μ.length := by rw [hμ]; exact mem_allMasks_iff145.mp hw
    exact mem_allMasks_iff145.mpr (by rw [length_xorM145 hwl, hwl, hμ])

theorem spec_shift145 (n : Nat) (μ : List Bool) (hμ : μ.length = n) (c : List Bool → Int)
    (y : List Bool) :
    spec145 n (shift145 μ c) y = chiZ μ y * spec145 n c y := by
  unfold spec145 shift145
  have hp := shift_perm145 n μ hμ
  have e : ((allMasks n).map (fun w => chiZ μ y * (c (xorM145 w μ) * chiZ (xorM145 w μ) y))).sum
      = chiZ μ y * ((allMasks n).map (fun w => c w * chiZ w y)).sum := by
    rw [← sum_map_mul_left_int]
    have := sum_map_perm_int145 (fun w' => chiZ μ y * (c w' * chiZ w' y)) hp
    rw [List.map_map] at this
    exact this
  rw [← e]
  apply congrArg
  apply List.map_congr_left
  intro w hw
  have hwl : w.length = μ.length := by rw [hμ]; exact mem_allMasks_iff145.mp hw
  have hm : chiZ (xorM145 w μ) y = chiZ w y * chiZ μ y := (chiZ_mul w μ y hwl).symm
  rw [hm]
  rcases chiZ_pm μ y with e1 | e1 <;> rcases chiZ_pm w y with e2 | e2 <;> rw [e1, e2] <;> omega

theorem supp_shift145 (n : Nat) (μ : List Bool) (hμ : μ.length = n) (c : List Bool → Int) :
    supp145 n (shift145 μ c) = supp145 n c := by
  unfold supp145 shift145
  have := (shift_perm145 n μ hμ).countP_eq (fun w => decide (c w % 3 ≠ 0))
  rw [List.countP_map] at this
  exact this

theorem spec_add37 (n : Nat) (f g : List Bool → Int) (y : List Bool) :
    spec145 n (fun w => f w + g w) y = spec145 n f y + spec145 n g y := by
  unfold spec145
  rw [← sum_map_add_int]
  congr 1
  apply List.map_congr_left
  intro w _
  rw [Int.add_mul]

theorem spec_scale145 (n : Nat) (r : Int) (c : List Bool → Int) (y : List Bool) :
    spec145 n (fun w => r * c w) y = r * spec145 n c y := by
  simp only [spec145, Int.mul_assoc, sum_map_mul_left_int]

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

/-- The terms of the spectrum fixed by translation by `v`: `λ(v) = 0`, the constant included. -/
def fixPart37 (v : List Bool) (c : List Bool → Int) : List Bool → Int :=
  fun w => if dotB w v = false then c w else 0

/-- The terms whose sign is changed by translation by `v`: `λ(v) = 1`. -/
def flipPart37 (v : List Bool) (c : List Bool → Int) : List Bool → Int :=
  fun w => if dotB w v = true then c w else 0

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

/-- Multiplication by a sign sends a nonzero residue to either nonzero residue. -/
theorem signed_match145 (a b : Int) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    ∃ s, (a * signZ s) % 3 = b % 3 := by
  by_cases same : a % 3 = b % 3
  · exact ⟨false, by simpa [signZ] using same⟩
  have sum : a % 3 + b % 3 = 3 := by omega
  refine ⟨true, ?_⟩
  simp [signZ]
  omega

/-- A family with no nonzero orthogonal vector contains `n` independent members. -/
theorem basis_of_ann0_37 (n : Nat) (V : List (List Bool)) (hV : ∀ v ∈ V, v.length = n)
    (hA : Ann0_145 n V) :
    ∃ B : List (List Bool), (∀ b ∈ B, b ∈ V) ∧ (∀ b ∈ B, b.length = n) ∧ Indep145 n B ∧
      B.length = n := by
  obtain ⟨C, _, _, _, _, hI, hrows, hspan⟩ := exists_basis145 n V hV
  obtain ⟨E0, hE0, hE0s⟩ := greedy_eq145 n V []
  have hann := ann0_of_span145 n (greedy145 n [] V) V hrows hA hspan
  refine ⟨greedy145 n [] V, ?_, hrows, hI, ?_⟩
  · intro b hb
    rw [hE0, List.append_nil] at hb
    exact hE0s b hb
  · exact Nat.le_antisymm (length_le_of_indep145 n _ hrows hI)
      (length_ge_of_ann0_145 n _ hrows hann)

theorem comb_map_false11 (n : Nat) : ∀ (B : List (List Bool)) (x : List Bool),
    comb145 (n + 1) (B.map (fun t => false :: t)) x = false :: comb145 n B x := by
  intro B
  induction B with
  | nil => intro x; simp [comb145, zerosM_succ145]
  | cons b bs ih =>
    intro x
    cases x with
    | nil => simp [comb145, zerosM_succ145]
    | cons p xs =>
      cases p
      · simp only [List.map_cons]
        rw [comb_cons_false145, comb_cons_false145, ih]
      · simp only [List.map_cons]
        rw [comb_cons_true145, comb_cons_true145, ih, xorM_cons145]
        simp

theorem indep_map_false11 (n : Nat) (G : List (List Bool)) (hI : Indep145 n G) :
    Indep145 (n + 1) (G.map (fun t => false :: t)) := by
  intro x hx h
  rw [comb_map_false11] at h
  rw [List.length_map] at hx ⊢
  have h' : comb145 n G x = zerosM145 n := by
    rw [zerosM_succ145] at h
    exact (List.cons.inj h).2
  exact hI x hx h'

theorem indep_lift145 (n : Nat) (w : List Bool) (hw : w.length = n) (G : List (List Bool)) (hG : ∀ g ∈ G, g.length = n)
    (hI : Indep145 n G) :
    Indep145 (n + 1) ((true :: w) :: G.map (fun t => false :: t)) := by
  have hB : ∀ b ∈ G.map (fun t => false :: t), b.length = n + 1 := by
    intro b hb
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb
    simp [hG g hg]
  refine indep_cons145 (n + 1) _ (true :: w) hB (by simp [hw])
    (indep_map_false11 n G hI) ?_
  rintro ⟨x, _, hx⟩
  rw [comb_map_false11] at hx
  exact Bool.noConfusion (List.cons.inj hx).1
