import KnuthConjecture.Charts.V14over5Layers
import KnuthConjecture.Charts.V14over5Spectrum

theorem dotB_append145 : ∀ (β α z u : List Bool), β.length = z.length →
    dotB (β ++ α) (z ++ u) = xor (dotB β z) (dotB α u)
  | [], α, z, u, h => by
    have : z = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
    subst this
    show dotB α u = xor (dotB [] []) (dotB α u)
    cases dotB α u <;> rfl
  | b :: bs, α, [], u, h => by simp at h
  | b :: bs, α, z₀ :: zs, u, h => by
    have h' : bs.length = zs.length := by simpa using h
    have ih := dotB_append145 bs α zs u h'
    cases z₀
    · have l : dotB (b :: (bs ++ α)) (false :: (zs ++ u)) = dotB (bs ++ α) (zs ++ u) := rfl
      have r : dotB (b :: bs) (false :: zs) = dotB bs zs := rfl
      show dotB (b :: (bs ++ α)) (false :: (zs ++ u)) = xor (dotB (b :: bs) (false :: zs)) (dotB α u)
      rw [l, r, ih]
    · have l : dotB (b :: (bs ++ α)) (true :: (zs ++ u))
          = xor b (dotB (bs ++ α) (zs ++ u)) := rfl
      have r : dotB (b :: bs) (true :: zs) = xor b (dotB bs zs) := rfl
      show dotB (b :: (bs ++ α)) (true :: (zs ++ u)) = xor (dotB (b :: bs) (true :: zs)) (dotB α u)
      rw [l, r, ih]
      cases b <;> cases dotB bs zs <;> cases dotB α u <;> rfl

theorem chiZ_append145 (β α z u : List Bool) (h : β.length = z.length) :
    chiZ (β ++ α) (z ++ u) = chiZ β z * chiZ α u := by
  unfold chiZ
  rw [dotB_append145 β α z u h, signZ_xor]

theorem zerosM_add145 : ∀ (h r : Nat), zerosM145 (h + r) = zerosM145 h ++ zerosM145 r
  | 0, r => by rw [Nat.zero_add]; rfl
  | h + 1, r => by
    rw [Nat.add_right_comm h 1 r, zerosM_succ145, zerosM_succ145, zerosM_add145 h r]
    rfl

theorem append_zeros_eq_iff145 (h r : Nat) (α : List Bool) :
    zerosM145 h ++ α = zerosM145 (h + r) ↔ α = zerosM145 r := by
  rw [zerosM_add145]
  constructor
  · intro e
    exact List.append_cancel_left e
  · intro e
    rw [e]

theorem allMasks_add145 : ∀ (h r : Nat), allMasks (h + r) =
    (allMasks h).flatMap (fun β => (allMasks r).map (fun α => β ++ α))
  | 0, r => by
    rw [Nat.zero_add]
    simp [allMasks]
  | h + 1, r => by
    rw [Nat.add_right_comm h 1 r]
    show (allMasks (h + r)).map (fun m => false :: m) ++ (allMasks (h + r)).map (fun m => true :: m)
      = ((allMasks h).map (fun m => false :: m) ++ (allMasks h).map (fun m => true :: m)).flatMap _
    rw [allMasks_add145 h r, List.flatMap_append, List.flatMap_map, List.flatMap_map,
      List.map_flatMap, List.map_flatMap]
    simp only [List.map_map, Function.comp_def, List.cons_append]

theorem sum_flatMap_int145 {α β : Type} (L : List α) (F : α → List β) (g : β → Int) :
    ((L.flatMap F).map g).sum = (L.map (fun a => ((F a).map g).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    simp

theorem sum_masks_add145 (h r : Nat) (f : List Bool → Int) :
    ((allMasks (h + r)).map f).sum
      = ((allMasks h).map (fun β => ((allMasks r).map (fun α => f (β ++ α))).sum)).sum := by
  rw [allMasks_add145, sum_flatMap_int145]
  congr 1
  apply List.map_congr_left
  intro β _
  rw [List.map_map]
  rfl

theorem countP_masks_add145 (h r : Nat) (p : List Bool → Bool) :
    (allMasks (h + r)).countP p
      = ((allMasks h).map (fun β => (allMasks r).countP (fun α => p (β ++ α)))).sum := by
  rw [allMasks_add145, List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro β _
  simp only [Function.comp_def]
  rw [List.countP_map]
  rfl

/-- The value of a function at a point `z ++ u`, as a sum over the hidden part `β` of the
    visible spectrum at `u` times the hidden character at `z`. -/
theorem spec_add145 (h r : Nat) (c : List Bool → Int) (z u : List Bool)
    (hz : z.length = h) :
    spec145 (h + r) c (z ++ u) =
      ((allMasks h).map (fun β => ((allMasks r).map (fun α => c (β ++ α) * chiZ α u)).sum
        * chiZ β z)).sum := by
  unfold spec145
  rw [sum_masks_add145]
  congr 1
  apply List.map_congr_left
  intro β hβ
  have hβl : β.length = z.length := by rw [hz]; exact mem_allMasks_iff145.mp hβ
  rw [← sum_map_mul_right145]
  apply congrArg
  apply List.map_congr_left
  intro α _
  rw [chiZ_append145 β α z u hβl, Int.mul_comm (chiZ β z) (chiZ α u), ← Int.mul_assoc]

theorem sum_map_zero_nat145 {α : Type} (L : List α) : (L.map (fun _ => (0 : Nat))).sum = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]

theorem sum_indicator_nat145 {α : Type} [DecidableEq α] (L : List α) (hL : L.Nodup) (u : α)
    (hu : u ∈ L) (g : α → Nat) :
    (L.map (fun w => if w = u then g w else 0)).sum = g u := by
  induction L with
  | nil => simp at hu
  | cons a L ih =>
    have hnd := List.nodup_cons.mp hL
    simp only [List.map_cons, List.sum_cons]
    by_cases hau : a = u
    · subst hau
      rw [ite_eq_left rfl]
      have h0 : (L.map (fun w => if w = a then g w else 0)).sum = 0 := by
        have : ∀ w ∈ L, (if w = a then g w else 0) = 0 := by
          intro w hw
          have : w ≠ a := fun h => hnd.1 (h ▸ hw)
          simp [this]
        rw [List.map_congr_left this]
        exact sum_map_zero_nat145 L
      rw [h0]
      omega
    · rw [ite_eq_right hau]
      have huL : u ∈ L := by
        rcases List.mem_cons.mp hu with h | h
        · exact absurd h.symm hau
        · exact h
      rw [ih hnd.2 huL]
      omega

theorem res3_145 (x : Int) : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega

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

theorem countP_two145 {α : Type} (L : List α) (p0 p1 q r s : α → Bool)
    (h : ∀ x ∈ L, (if p0 x = true then 1 else 0) + (if p1 x = true then 1 else 0)
      = (if q x = true then 1 else 0) + 2 * (if r x = true then 1 else 0)
        + 2 * (if s x = true then 1 else 0)) :
    L.countP p0 + L.countP p1 = L.countP q + 2 * L.countP r + 2 * L.countP s := by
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

/-- Counting along the last coordinate. -/
theorem countP_last145 (M : Nat) (p : List Bool → Bool) :
    (allMasks (M + 1)).countP p
      = (allMasks M).countP (fun β => p (β ++ [false]))
        + (allMasks M).countP (fun β => p (β ++ [true])) := by
  rw [countP_masks_add145 M 1 p]
  have e : allMasks 1 = [[false], [true]] := rfl
  rw [countP_eq_sum_ite145 (allMasks M) (fun β => p (β ++ [false])),
    countP_eq_sum_ite145 (allMasks M) (fun β => p (β ++ [true])), ← sum_map_add_nat145]
  congr 1
  apply List.map_congr_left
  intro β _
  rw [e]
  simp only [List.countP_cons, List.countP_nil]
  omega

theorem snoc_eq_zeros145 (M : Nat) (β : List Bool) (hβ : β.length = M) (b : Bool) :
    β ++ [b] = zerosM145 (M + 1) ↔ β = zerosM145 M ∧ b = false := by
  rw [zerosM_add145]
  constructor
  · intro e
    have := List.append_inj e (by rw [hβ, length_zerosM145])
    exact ⟨this.1, by simpa [zerosM145] using this.2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    rfl

/-- The splitting of the last coordinate: `nc` of a function on `F_2^(M+1)` from the two
    cofactors. -/
theorem nc_last145 (M : Nat) (c : List Bool → Int) :
    nc145 (M + 1) c
      = nc145 M (fun β => c (β ++ [false])) + supp145 M (fun β => c (β ++ [true])) := by
  unfold nc145 supp145
  rw [countP_last145]
  congr 1
  · apply List.countP_congr
    intro β hβ
    have hl : β.length = M := mem_allMasks_iff145.mp hβ
    have := snoc_eq_zeros145 M β hl false
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (this.mpr ⟨h, rfl⟩), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (this.mp h).1, h2⟩
  · apply List.countP_congr
    intro β hβ
    have hl : β.length = M := mem_allMasks_iff145.mp hβ
    have := snoc_eq_zeros145 M β hl true
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact h2
    · intro h2
      exact ⟨fun h => by have := (this.mp h).2; simp at this, h2⟩

/-- The counts of the three kinds of classes, with the parities `S + A ≡ 1`, `S + C ≡ 1` and the
    bounds of the visible and of the hidden part: either the goal of the induction step holds, or
    one of the three exceptional triples `(h, C, A) = (1,1,1), (2,2,2), (3,4,1)` occurs. -/
theorem core_arith145 (S A C h r c' : Nat) (hA : 1 ≤ A) (hp : (S + A) % 3 = 1)
    (hm : (S + C) % 3 = 1) (hvis : 3 * r ≤ S + A + 2) (hc1 : h ≤ c') (hc2 : 2 * h ≤ c' + 2)
    (hcc : c' ≤ C) :
    3 * (h + r + 1) ≤ S + 2 * A + 2 * C + 2 ∨
      (h = 1 ∧ C = 1 ∧ A = 1 ∧ c' = 1) ∨ (h = 2 ∧ C = 2 ∧ A = 2 ∧ c' = 2) ∨
      (h = 3 ∧ C = 4 ∧ A = 1 ∧ c' = 4) := by
  omega

/-- The combination with one unit coefficient picks that row. -/
theorem comb_unit145 (n : Nat) : ∀ (G : List (List Bool)), (∀ g ∈ G, g.length = n) →
    ∀ (j : Nat) (hj : j < G.length), comb145 n G (unitM145 G.length j) = G[j]'hj
  | [], _, j, hj => by simp at hj
  | g :: gs, hG, 0, _ => by
    have hg : g.length = n := hG g List.mem_cons_self
    show comb145 n (g :: gs) (true :: zerosM145 gs.length) = g
    rw [comb_cons_true145, comb_zerosM145, xorM_zerosM145 _ n hg]
  | g :: gs, hG, j + 1, hj => by
    have hgs : ∀ h ∈ gs, h.length = n := fun h hh => hG h (List.mem_cons_of_mem _ hh)
    have hj' : j < gs.length := by simpa using hj
    show comb145 n (g :: gs) (false :: unitM145 gs.length j) = (g :: gs)[j + 1]
    rw [comb_cons_false145]
    exact comb_unit145 n gs hgs j hj'

theorem eq_zeros_of_getD145 (n : Nat) (y : List Bool) (hy : y.length = n)
    (h : ∀ j, j < n → y.getD j false = false) : y = zerosM145 n := by
  apply List.ext_getElem (by rw [hy, length_zerosM145])
  intro j h1 h2
  have h3 := h j (by omega)
  have h4 : y.getD j false = y[j] := by simp [List.getD_eq_getElem?_getD, h1]
  rw [h4] at h3
  rw [h3]
  simp [zerosM145]

/-- A function whose support contains the `n` unit vectors is `Full`. -/
theorem full_of_units145 (n : Nat) (c : List Bool → Int)
    (h : ∀ j, j < n → c (unitM145 n j) % 3 ≠ 0) : Full145 n c := by
  intro y hy hort
  have hyl : y.length = n := mem_allMasks_iff145.mp hy
  apply eq_zeros_of_getD145 n y hyl
  intro j hj
  have hu : unitM145 n j ∈ allMasks n := mem_allMasks_iff145.mpr (length_unitM145 n j)
  have := hort _ hu (h j hj)
  rw [dotB_unitM145 n j y hyl] at this
  exact this

/-- The span of the rows `G` is closed under addition. -/
theorem span_xor145 (n : Nat) (G : List (List Bool)) (hG : ∀ g ∈ G, g.length = n)
    {w w' : List Bool} (hw : ∃ x ∈ allMasks G.length, comb145 n G x = w)
    (hw' : ∃ x ∈ allMasks G.length, comb145 n G x = w') :
    ∃ x ∈ allMasks G.length, comb145 n G x = xorM145 w w' := by
  obtain ⟨x, hx, rfl⟩ := hw
  obtain ⟨y, hy, rfl⟩ := hw'
  have hxl : x.length = G.length := mem_allMasks_iff145.mp hx
  have hyl : y.length = G.length := mem_allMasks_iff145.mp hy
  refine ⟨xorM145 x y, mem_allMasks_iff145.mpr (by rw [length_xorM145 (by rw [hxl, hyl]), hxl]),
    comb_xorM145 n G hG x y hxl hyl⟩

theorem span_zero145 (n : Nat) (G : List (List Bool)) :
    ∃ x ∈ allMasks G.length, comb145 n G x = zerosM145 n :=
  ⟨zerosM145 G.length, mem_allMasks_iff145.mpr (length_zerosM145 _), comb_zerosM145 n G⟩

/-- A combination of rows inside the span of `G` is inside the span of `G`. -/
theorem span_comb145 (n : Nat) (G : List (List Bool)) (hG : ∀ g ∈ G, g.length = n) :
    ∀ (B : List (List Bool)), (∀ b ∈ B, b.length = n) →
      (∀ b ∈ B, ∃ x ∈ allMasks G.length, comb145 n G x = b) →
      ∀ (x : List Bool), ∃ y ∈ allMasks G.length, comb145 n G y = comb145 n B x
  | [], _, _, x => by
    cases x <;> exact span_zero145 n G
  | b :: bs, hB, hs, x => by
    have hbs : ∀ c ∈ bs, c.length = n := fun c hc => hB c (List.mem_cons_of_mem _ hc)
    have hs' : ∀ c ∈ bs, ∃ y ∈ allMasks G.length, comb145 n G y = c :=
      fun c hc => hs c (List.mem_cons_of_mem _ hc)
    cases x with
    | nil => exact span_zero145 n G
    | cons p xs =>
      cases p
      · rw [comb_cons_false145]
        exact span_comb145 n G hG bs hbs hs' xs
      · rw [comb_cons_true145]
        exact span_xor145 n G hG (hs b List.mem_cons_self) (span_comb145 n G hG bs hbs hs' xs)

/-- Independent rows inside the span of `G` are at most `G.length`. -/
theorem indep_le_of_span145 (n : Nat) (B G : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hG : ∀ g ∈ G, g.length = n) (hI : Indep145 n B)
    (hs : ∀ b ∈ B, ∃ x ∈ allMasks G.length, comb145 n G x = b) : B.length ≤ G.length := by
  have hnd : ((allMasks B.length).map (comb145 n B)).Nodup :=
    nodup_map_on_gen145 _ _ (nodup_allMasks145 _)
      (fun a ha b hb h => comb_inj145 n B hB hI ha hb h)
  have hsub : ∀ a ∈ (allMasks B.length).map (comb145 n B),
      a ∈ (allMasks G.length).map (comb145 n G) := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, e⟩ := span_comb145 n G hG B hB hs x
    exact List.mem_map.mpr ⟨y, hy, e⟩
  have h := nodup_length_le_gen145 _ _ hnd hsub
  rw [List.length_map, List.length_map, length_allMasks145, length_allMasks145] at h
  exact (Nat.pow_le_pow_iff_right (by decide)).mp h

/-- The slice of `c` at the zero hidden part of the masks `β ++ α`. -/
def slice145 (h : Nat) (c : List Bool → Int) (α : List Bool) : Int := c (zerosM145 h ++ α)

theorem chiZ_zeros145 (h : Nat) (z : List Bool) : chiZ (zerosM145 h) z = 1 := by
  unfold chiZ
  rw [dotB_zerosM145]
  rfl

theorem spec_trunc145 (h r : Nat) (c : List Bool → Int)
    (hs : ∀ β ∈ allMasks h, ∀ α ∈ allMasks r, c (β ++ α) % 3 ≠ 0 → β = zerosM145 h)
    (z u : List Bool) (hz : z.length = h) :
    spec145 (h + r) c (z ++ u) % 3 = spec145 r (slice145 h c) u % 3 := by
  rw [spec_add145 h r c z u hz]
  have hzero : zerosM145 h ∈ allMasks h := mem_allMasks_iff145.mpr (length_zerosM145 h)
  have h1 := sum_emod145 (allMasks h)
    (fun β => ((allMasks r).map (fun α => c (β ++ α) * chiZ α u)).sum * chiZ β z)
    (fun β => if β = zerosM145 h then
      ((allMasks r).map (fun α => c (β ++ α) * chiZ α u)).sum * chiZ β z else 0) (by
      intro β hβ
      by_cases hb : β = zerosM145 h
      · simp only [hb, ite_true]
      · simp only [hb, ite_false]
        have h2 : ((allMasks r).map (fun α => c (β ++ α) * chiZ α u)).sum % 3
            = ((allMasks r).map (fun _ => (0 : Int))).sum % 3 := by
          apply sum_emod145
          intro α hα
          have : c (β ++ α) % 3 = 0 := by
            by_cases hne : c (β ++ α) % 3 = 0
            · exact hne
            · exact absurd (hs β hβ α hα hne) hb
          rcases chiZ_pm α u with e | e <;> rw [e] <;> omega
        rw [sum_map_zero_int] at h2
        rcases chiZ_pm β z with e | e <;> rw [e] <;> omega)
  rw [h1, sum_indicator_gen145 (allMasks h) (nodup_allMasks145 h) (zerosM145 h) hzero
    (fun β => ((allMasks r).map (fun α => c (β ++ α) * chiZ α u)).sum * chiZ β z)]
  show (((allMasks r).map (fun α => c (zerosM145 h ++ α) * chiZ α u)).sum
    * chiZ (zerosM145 h) z) % 3 = _
  rw [chiZ_zeros145, Int.mul_one]
  rfl

theorem never3_trunc145 (h r : Nat) (c : List Bool → Int)
    (hs : ∀ β ∈ allMasks h, ∀ α ∈ allMasks r, c (β ++ α) % 3 ≠ 0 → β = zerosM145 h)
    (hN : Never3_145 (h + r) c) : Never3_145 r (slice145 h c) := by
  intro u hu
  have hm : zerosM145 h ++ u ∈ allMasks (h + r) := by
    rw [mem_allMasks_iff145, List.length_append, length_zerosM145, mem_allMasks_iff145.mp hu]
  have := hN _ hm
  rw [spec_trunc145 h r c hs (zerosM145 h) u (length_zerosM145 h)] at this
  exact this

theorem slice_zero145 (h r : Nat) (c : List Bool → Int) :
    slice145 h c (zerosM145 r) = c (zerosM145 (h + r)) := by
  unfold slice145
  rw [zerosM_add145]

theorem nc_trunc145 (h r : Nat) (c : List Bool → Int)
    (hs : ∀ β ∈ allMasks h, ∀ α ∈ allMasks r, c (β ++ α) % 3 ≠ 0 → β = zerosM145 h) :
    nc145 (h + r) c = nc145 r (slice145 h c) := by
  unfold nc145
  rw [countP_masks_add145 h r]
  have hzero : zerosM145 h ∈ allMasks h := mem_allMasks_iff145.mpr (length_zerosM145 h)
  have h1 : ((allMasks h).map (fun β => (allMasks r).countP
        (fun α => decide (β ++ α ≠ zerosM145 (h + r) ∧ c (β ++ α) % 3 ≠ 0)))).sum
      = ((allMasks h).map (fun β => if β = zerosM145 h then
        (allMasks r).countP (fun α => decide (α ≠ zerosM145 r ∧ slice145 h c α % 3 ≠ 0))
        else 0)).sum := by
    congr 1
    apply List.map_congr_left
    intro β hβ
    by_cases hb : β = zerosM145 h
    · subst hb
      simp only [ite_true]
      apply List.countP_congr
      intro α _
      simp only [decide_eq_true_eq]
      rw [Ne, append_zeros_eq_iff145 h r α]
      rfl
    · simp only [hb, ite_false]
      rw [List.countP_eq_zero]
      intro α hα
      have : c (β ++ α) % 3 = 0 := by
        by_cases hne : c (β ++ α) % 3 = 0
        · exact hne
        · exact absurd (hs β hβ α hα hne) hb
      simp [this]
  rw [h1, sum_indicator_nat145 (allMasks h) (nodup_allMasks145 h) (zerosM145 h) hzero
    (fun _ => (allMasks r).countP (fun α => decide (α ≠ zerosM145 r ∧ slice145 h c α % 3 ≠ 0)))]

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

/-- A basis whose last `G.length` rows are independent and span the family `V`, inside `V`. -/
theorem exists_basis_G145 (n : Nat) (V : List (List Bool)) (hV : ∀ v ∈ V, v.length = n) :
    ∃ C G : List (List Bool), (∀ b ∈ C ++ G, b.length = n) ∧ (C ++ G).length = n ∧
      Indep145 n (C ++ G) ∧ Ann0_145 n (C ++ G) ∧ Indep145 n G ∧ (∀ g ∈ G, g.length = n) ∧
      (∀ v ∈ V, ∃ x ∈ allMasks G.length, comb145 n G x = v) ∧ (∀ g ∈ G, g ∈ V) := by
  obtain ⟨C, h1, h2, h3, h4, h5, h6, h7⟩ := exists_basis145 n V hV
  obtain ⟨E, hE, hEs⟩ := greedy_eq145 n V []
  refine ⟨C, greedy145 n [] V, h1, h2, h3, h4, h5, h6, h7, fun g hg => ?_⟩
  rw [hE, List.append_nil] at hg
  exact hEs g hg

/-- Reduction to full rank: a function whose support lies in the span of the last rows `G` of a
    basis `C ++ G`, with every row of `G` in the support, becomes a `Full` function on
    `F_2^(G.length)` with the same number of nonzero nonconstant coefficients. -/
theorem reduce3_145 (n : Nat) (C G : List (List Bool)) (hn : n = C.length + G.length)
    (hrows : ∀ b ∈ C ++ G, b.length = n) (hbI : Indep145 n (C ++ G))
    (hbA : Ann0_145 n (C ++ G)) (hGrows : ∀ g ∈ G, g.length = n)
    (c : List Bool → Int) (hN : Never3_145 n c)
    (hsupp : ∀ w ∈ allMasks n, c w % 3 ≠ 0 → ∃ x ∈ allMasks G.length, comb145 n G x = w)
    (hGc : ∀ g ∈ G, c g % 3 ≠ 0) (hz : c (zerosM145 n) % 3 ≠ 0) :
    ∃ v : List Bool → Int, Never3_145 G.length v ∧ Full145 G.length v ∧
      v (zerosM145 G.length) % 3 ≠ 0 ∧ nc145 G.length v = nc145 n c := by
  subst hn
  have hlen : (C ++ G).length = C.length + G.length := List.length_append
  have hN' := never3_reduce145 (C.length + G.length) (C ++ G) hrows hbI hbA hlen c hN
  have hnc := nc_reduce145 (C.length + G.length) (C ++ G) hrows hbI hlen c
  have hz' : c (comb145 (C.length + G.length) (C ++ G) (zerosM145 (C.length + G.length))) % 3 ≠ 0 := by
    have := comb_zerosM145 (C.length + G.length) (C ++ G)
    rw [hlen] at this
    rw [this]
    exact hz
  have hs' : ∀ β ∈ allMasks C.length, ∀ α ∈ allMasks G.length,
      c (comb145 (C.length + G.length) (C ++ G) (β ++ α)) % 3 ≠ 0 → β = zerosM145 C.length := by
    intro β hβ α hα hne
    have hβl : β.length = C.length := mem_allMasks_iff145.mp hβ
    have hαl : α.length = G.length := mem_allMasks_iff145.mp hα
    have hwm : comb145 (C.length + G.length) (C ++ G) (β ++ α) ∈ allMasks (C.length + G.length) :=
      mem_allMasks_iff145.mpr (length_comb145 _ _ hrows _)
    obtain ⟨x, hx, hxe⟩ := hsupp _ hwm hne
    have hxl : x.length = G.length := mem_allMasks_iff145.mp hx
    have e1 : comb145 (C.length + G.length) (C ++ G) (zerosM145 C.length ++ x)
        = comb145 (C.length + G.length) G x := comb_zeros_prefix145 _ C G hGrows x
    have hm1 : zerosM145 C.length ++ x ∈ allMasks (C ++ G).length :=
      mem_allMasks_iff145.mpr (by rw [List.length_append, length_zerosM145, hxl, hlen])
    have hm2 : β ++ α ∈ allMasks (C ++ G).length :=
      mem_allMasks_iff145.mpr (by rw [List.length_append, hβl, hαl, hlen])
    have := comb_inj145 _ (C ++ G) hrows hbI hm1 hm2 (by rw [e1, hxe])
    exact ((List.append_inj this (by rw [length_zerosM145, hβl])).1).symm
  refine ⟨slice145 C.length (fun x => c (comb145 (C.length + G.length) (C ++ G) x)),
    never3_trunc145 C.length G.length _ hs' hN', ?_, ?_, ?_⟩
  · apply full_of_units145
    intro j hj
    have hjG : j < G.length := hj
    have e1 : comb145 (C.length + G.length) (C ++ G) (zerosM145 C.length ++ unitM145 G.length j)
        = comb145 (C.length + G.length) G (unitM145 G.length j) :=
      comb_zeros_prefix145 _ C G hGrows _
    show c (comb145 (C.length + G.length) (C ++ G) (zerosM145 C.length ++ unitM145 G.length j))
      % 3 ≠ 0
    rw [e1, comb_unit145 _ G hGrows j hjG]
    exact hGc _ (List.getElem_mem hjG)
  · rw [slice_zero145]
    exact hz'
  · rw [← nc_trunc145 C.length G.length _ hs']
    exact hnc

theorem tc_of_pc145 (n : Nat) (hIH : ∀ N, N ≤ n → PC145 N) : TC145 n := by
  intro c B hN hz hB hI hBs
  obtain ⟨Ls, hLs⟩ : ∃ Ls : List (List Bool), ∀ w, w ∈ Ls ↔ w.length = n ∧ c w % 3 ≠ 0 :=
    ⟨(allMasks n).filter (fun w => decide (c w % 3 ≠ 0)), fun w => by
      rw [List.mem_filter, mem_allMasks_iff145, decide_eq_true_eq]⟩
  have hV : ∀ v ∈ B ++ Ls, v.length = n := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hB v hv
    · exact ((hLs v).mp hv).1
  obtain ⟨C, G, hrows, hlen, hbI, hbA, hGI, hGrows, hGspan, hGV⟩ := exists_basis_G145 n _ hV
  have hGc : ∀ g ∈ G, c g % 3 ≠ 0 := by
    intro g hg
    rcases List.mem_append.mp (hGV g hg) with h1 | h1
    · exact hBs g h1
    · exact ((hLs g).mp h1).2
  have hsupp : ∀ w ∈ allMasks n, c w % 3 ≠ 0 → ∃ x ∈ allMasks G.length, comb145 n G x = w := by
    intro w hw hne
    exact hGspan w (List.mem_append_right _ ((hLs w).mpr ⟨mem_allMasks_iff145.mp hw, hne⟩))
  have hn : n = C.length + G.length := by
    rw [← List.length_append]
    exact hlen.symm
  obtain ⟨v, hv1, hv2, hv3, hv4⟩ := reduce3_145 n C G hn hrows hbI hbA hGrows c hN hsupp hGc hz
  have hρ : G.length ≤ n := length_le_of_indep145 n G hGrows hGI
  have h1 := hIH G.length hρ v hv1 hv2 hv3
  have h2 : B.length ≤ G.length :=
    indep_le_of_span145 n B G hB hGrows hI (fun b hb => hGspan b (List.mem_append_left _ hb))
  omega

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

theorem never3_shift145 (n : Nat) (μ : List Bool) (hμ : μ.length = n) (c : List Bool → Int)
    (hN : Never3_145 n c) : Never3_145 n (shift145 μ c) := by
  intro y hy
  rw [spec_shift145 n μ hμ c y]
  have := hN y hy
  rcases chiZ_pm μ y with e | e <;> rw [e] <;> omega

theorem supp_shift145 (n : Nat) (μ : List Bool) (hμ : μ.length = n) (c : List Bool → Int) :
    supp145 n (shift145 μ c) = supp145 n c := by
  unfold supp145 shift145
  have := (shift_perm145 n μ hμ).countP_eq (fun w => decide (c w % 3 ≠ 0))
  rw [List.countP_map] at this
  exact this

theorem shift_zero145 (n : Nat) (μ : List Bool) (hμ : μ.length = n) (c : List Bool → Int) :
    shift145 μ c (zerosM145 n) = c μ := by
  unfold shift145
  rw [xorM_comm145, xorM_zerosM145 μ n hμ]

theorem nc_shift145 (n : Nat) (μ : List Bool) (hμ : μ.length = n) (c : List Bool → Int)
    (hc : c μ % 3 ≠ 0) : nc145 n (shift145 μ c) + 1 = supp145 n c := by
  have h1 := supp_nc145 n (shift145 μ c)
  rw [shift_zero145 n μ hμ, supp_shift145 n μ hμ, ite_eq_left hc] at h1
  exact h1.symm

/-- The parity of the number of ones. -/
def par145 : List Bool → Bool
  | [] => false
  | p :: xs => xor p (par145 xs)

theorem comb_map_xor145 (n : Nat) (μ : List Bool) (hμ : μ.length = n) :
    ∀ (B : List (List Bool)), (∀ b ∈ B, b.length = n) → ∀ x : List Bool, x.length = B.length →
      comb145 n (B.map (fun b => xorM145 μ b)) x = comb145 n (μ :: B) (par145 x :: x)
  | [], _, x, hx => by
    have : x = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
    subst this
    rfl
  | b :: bs, hB, [], hx => by simp at hx
  | b :: bs, hB, p :: xs, hx => by
    have hb : b.length = n := hB b List.mem_cons_self
    have hbs : ∀ c ∈ bs, c.length = n := fun c hc => hB c (List.mem_cons_of_mem _ hc)
    have hxs : xs.length = bs.length := by simpa using hx
    have ih := comb_map_xor145 n μ hμ bs hbs xs hxs
    have hK : (comb145 n bs xs).length = n := length_comb145 n bs hbs xs
    rw [List.map_cons]
    have hpar : par145 (p :: xs) = xor p (par145 xs) := rfl
    cases p
    · rw [comb_cons_false145, ih, hpar, Bool.false_xor]
      generalize par145 xs = q
      cases q <;> simp only [comb_cons_false145, comb_cons_true145]
    · rw [comb_cons_true145, ih, hpar, Bool.true_xor]
      generalize par145 xs = q
      cases q
      · simp only [comb_cons_false145, comb_cons_true145, Bool.not_false]
        rw [xorM_assoc145]
      · simp only [comb_cons_false145, comb_cons_true145, Bool.not_true]
        exact xorM_cancel145 μ b _ (by rw [hμ, hb]) (by rw [hb, hK])

theorem indep_map_xor145 (n : Nat) (μ : List Bool) (hμ : μ.length = n) (B : List (List Bool))
    (hB : ∀ b ∈ B, b.length = n) (hI : Indep145 n (μ :: B)) :
    Indep145 n (B.map (fun b => xorM145 μ b)) := by
  intro x hx hc
  have hxl : x.length = B.length := by
    have := mem_allMasks_iff145.mp hx
    simpa using this
  rw [comb_map_xor145 n μ hμ B hB x hxl] at hc
  have hm : par145 x :: x ∈ allMasks (μ :: B).length :=
    mem_allMasks_iff145.mpr (by simp [hxl])
  have := hI _ hm hc
  have hz : zerosM145 (μ :: B).length = false :: zerosM145 B.length := rfl
  rw [hz] at this
  rw [List.length_map]
  exact (List.cons.inj this).2

theorem tg_of_tc145 (n : Nat) (hTC : TC145 n) : TG145 n := by
  intro c B hN hB hI hBs
  cases B with
  | nil => simp
  | cons μ B0 =>
    have hμl : μ.length = n := hB μ List.mem_cons_self
    have hB0 : ∀ b ∈ B0, b.length = n := fun b hb => hB b (List.mem_cons_of_mem _ hb)
    have hcμ : c μ % 3 ≠ 0 := hBs μ List.mem_cons_self
    by_cases hz : c (zerosM145 n) % 3 = 0
    · have hN' := never3_shift145 n μ hμl c hN
      have hz' : shift145 μ c (zerosM145 n) % 3 ≠ 0 := by
        rw [shift_zero145 n μ hμl c]
        exact hcμ
      have hrows : ∀ b ∈ B0.map (fun b => xorM145 μ b), b.length = n := by
        intro b hb
        obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
        have hb0l : b0.length = n := hB0 b0 hb0
        rw [xorM_comm145, length_xorM145 (by rw [hb0l, hμl]), hb0l]
      have hsup : ∀ b ∈ B0.map (fun b => xorM145 μ b), shift145 μ c b % 3 ≠ 0 := by
        intro b hb
        obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
        have hb0l : b0.length = μ.length := by rw [hB0 b0 hb0, hμl]
        unfold shift145
        rw [xorM_comm145 μ b0, xor_xor145 b0 μ hb0l]
        exact hBs b0 (List.mem_cons_of_mem _ hb0)
      have h1 := hTC (shift145 μ c) (B0.map (fun b => xorM145 μ b)) hN' hz' hrows
        (indep_map_xor145 n μ hμl B0 hB0 hI) hsup
      have h2 := nc_shift145 n μ hμl c hcμ
      have h3 := supp_nc145 n c
      rw [ite_eq_right (by omega)] at h3
      rw [List.length_map] at h1
      simp only [List.length_cons]
      omega
    · have h1 := hTC c (μ :: B0) hN hz hB hI hBs
      omega
