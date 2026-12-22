import KnuthConjecture.Charts.V14over5Normalize

theorem sum_ones145 (L : List Nat) : (L.map (fun _ => 1)).sum = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons]
    omega

theorem length_filter_sum145 (L : List Nat) (P : Nat → Bool) :
    (L.filter P).length = (L.map (fun x => if P x then 1 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases hP : P a
    · rw [List.filter_cons_of_neg (by simp [hP]), ih]
      simp [hP]
    · rw [List.filter_cons_of_pos hP, List.length_cons, ih]
      simp [hP]
      omega

theorem sum_map_erase145 (f : Nat → Nat) : ∀ (L : List Nat) (a : Nat), a ∈ L →
    (L.map f).sum = f a + ((L.erase a).map f).sum
  | [], _, h => by cases h
  | b :: L, a, h => by
    by_cases e : b = a
    · subst e
      rw [List.erase_cons_head, List.map_cons, List.sum_cons]
    · have h' : a ∈ L := by
        rcases List.mem_cons.mp h with h1 | h1
        · exact absurd h1.symm e
        · exact h1
      rw [List.erase_cons_tail (by simpa using e)]
      simp only [List.map_cons, List.sum_cons]
      rw [sum_map_erase145 f L a h']
      omega

theorem sum_map_perm145 (f : Nat → Nat) : ∀ (L M : List Nat), L.Nodup → M.Nodup →
    (∀ x, x ∈ L ↔ x ∈ M) → (L.map f).sum = (M.map f).sum
  | [], M, _, _, h => by
    have : M = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by
      cases (h x).mpr hx)
    rw [this]
  | a :: L, M, hL, hM, h => by
    have haM : a ∈ M := (h a).mp List.mem_cons_self
    have ha : a ∉ L := (List.nodup_cons.mp hL).1
    have ih := sum_map_perm145 f L (M.erase a) (List.nodup_cons.mp hL).2 (hM.erase a)
      (fun x => by
        rw [List.Nodup.mem_erase_iff hM]
        constructor
        · intro hx
          exact ⟨fun e => ha (e ▸ hx), (h x).mp (List.mem_cons_of_mem _ hx)⟩
        · rintro ⟨hne, hx⟩
          exact (List.mem_cons.mp ((h x).mpr hx)).resolve_left hne)
    rw [List.map_cons, List.sum_cons, sum_map_erase145 f M a haM, ih]

theorem sum_map_split145 (f : Nat → Nat) (P : Nat → Bool) (L : List Nat) :
    (L.map f).sum = ((L.filter P).map f).sum + ((L.filter (fun x => !P x)).map f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases hP : P a
    · rw [List.filter_cons_of_neg (by simp [hP]), List.filter_cons_of_pos (by simp [hP])]
      simp only [List.map_cons, List.sum_cons]
      omega
    · rw [List.filter_cons_of_pos hP, List.filter_cons_of_neg (by simp [hP])]
      simp only [List.map_cons, List.sum_cons]
      omega

theorem length_filter_not145 (P : Nat → Bool) (L : List Nat) :
    L.length = (L.filter P).length + (L.filter (fun x => !P x)).length := by
  rw [← sum_ones145 L, sum_map_split145 (fun _ => 1) P L, sum_ones145, sum_ones145]

theorem bxor_false145 {a b : Bool} (h : xor a b = false) : a = b := by
  rw [show a = xor (xor a b) b by rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false], h,
    Bool.false_xor]

theorem parityOver_filter145 (v : Nat → Bool) (F : List Nat) :
    parityOver F v = decide ((F.filter v).length % 2 = 1) := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    show xor (v a) (parityOver F v) = _
    rw [ih]
    cases h : v a
    · rw [List.filter_cons_of_neg (by simp [h]), Bool.false_xor]
    · rw [List.filter_cons_of_pos h, List.length_cons, Bool.true_xor]
      by_cases e : (F.filter v).length % 2 = 1
      · rw [decide_eq_true e, decide_eq_false (show ¬ ((F.filter v).length + 1) % 2 = 1 by omega),
          Bool.not_true]
      · rw [decide_eq_false e, decide_eq_true (show ((F.filter v).length + 1) % 2 = 1 by omega),
          Bool.not_false]

theorem lin145_ones145 (F : List Nat) (dir : Nat → Nat → Bool) (v : Nat → Bool) (z : Nat)
    (h : ∀ p ∈ F, dir p z = true) : lin145 F dir v z = parityOver F v := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    rw [lin145_cons, h a List.mem_cons_self, Bool.and_true,
      ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    rfl

/-- The forms of the coordinates in `Z` span all forms of the chart: a direction vanishing on
    `Z` vanishes everywhere. -/
def Sep145 (F : List Nat) (dir : Nat → Nat → Bool) (Z : List Nat) : Prop :=
  ∀ v : Nat → Bool, (∀ z ∈ Z, lin145 F dir v z = false) → ∀ i, lin145 F dir v i = false

/-- Separation passes to a smaller coset. -/
theorem sep_sub145 {F F' : List Nat} {dir dir' : Nat → Nat → Bool} (hchart : DirectionChart F dir)
    (hsub : ∀ y, CosetPts (fun _ => false) (chartDirs F' dir') y →
      CosetPts (fun _ => false) (chartDirs F dir) y) {Z : List Nat} (h : Sep145 F dir Z) :
    Sep145 F' dir' Z := by
  intro v hv i
  obtain ⟨w, hw⟩ := lin_of_subset145 F F' dir dir' hchart hsub v
  rw [hw]
  exact h w (fun z hz => by rw [← hw]; exact hv z hz) i

theorem sep_coord145 {F : List Nat} {dir : Nat → Nat → Bool} {Z : List Nat}
    (hchart : DirectionChart F dir) (h : Sep145 F dir Z) (v : Nat → Bool)
    (hv : ∀ z ∈ Z, lin145 F dir v z = false) (p : Nat) (hp : p ∈ F) : v p = false := by
  rw [← lin145_pivot F dir hchart v p hp]
  exact h v hv p

/-- The pivots of a chart can be taken inside a separating set. -/
theorem exists_pivots_sep145 {F : List Nat} {dir : Nat → Nat → Bool} {Z : List Nat}
    (hchart : DirectionChart F dir) (h : Sep145 F dir Z) :
    ∃ F' dir', DirectionChart F' dir' ∧
      (∀ x0 y, CosetPts x0 (chartDirs F' dir') y ↔ CosetPts x0 (chartDirs F dir) y) ∧
      F'.length = F.length ∧ (∀ p ∈ F', p ∈ Z) := by
  obtain ⟨F', dir', hc, hs, hl, _, hm, _⟩ :=
    exists_max145 [] Z (by simp) _ F dir rfl hchart (fun _ _ _ _ hk => by cases hk)
  refine ⟨F', dir', hc, hs, hl, fun p hp => ?_⟩
  refine Classical.byContradiction (fun hpZ => ?_)
  have hsep : Sep145 F' dir' Z := sep_sub145 hchart (fun y hy => (hs _ y).mp hy) h
  have h0 : ∀ z ∈ Z, lin145 F' dir' (fun q => decide (q = p)) z = false := fun z hz => by
    rw [lin145_unit F' dir' hc.nodup p z hp]
    exact hm p hp hpZ z hz
  have := sep_coord145 hc hsep _ h0 p hp
  simp at this

/-- Two signed bits whose parity is `[c_p = c_z]` add to a constant mod `3`. -/
theorem pair_sum145 (a c : Nat) (u w : Bool) (ha : a % 3 ≠ 0) (hc : c % 3 ≠ 0)
    (h : xor u w = decide (a % 3 = c % 3)) :
    ((if u then a else 0) + (if w then c else 0)) % 3
      = (if decide (a % 3 = c % 3) then a else 0) % 3 := by
  have hw : w = xor u (decide (a % 3 = c % 3)) := by
    rw [← h, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  by_cases e : a % 3 = c % 3
  · rw [decide_eq_true e] at hw ⊢
    rw [hw, Bool.xor_true]
    have h1 := ite_not_add145 u a
    have h2 : (if !u then c else 0) % 3 = (if !u then a else 0) % 3 := by
      cases u <;> simp [e]
    simp only [ite_true]
    omega
  · rw [decide_eq_false e] at hw ⊢
    rw [hw, Bool.xor_false]
    cases u <;> simp <;> omega

/-- Setting the bit of every pivot to `[c = 2]`, flipped on `T`, gives the sum
    `2 #{c = 2} + #T` mod `3`. -/
theorem sum_target145 (coef : Nat → Nat) (T : Nat → Bool) (F : List Nat)
    (h : ∀ p ∈ F, coef p % 3 ≠ 0) :
    (F.map (fun p => if xor (decide (coef p % 3 = 2)) (T p) then coef p else 0)).sum % 3
      = (2 * (F.filter (fun p => decide (coef p % 3 = 2))).length + (F.filter T).length) % 3 := by
  rw [length_filter_sum145, length_filter_sum145]
  induction F with
  | nil => rfl
  | cons p F ih =>
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p List.mem_cons_self
    have key : (if xor (decide (coef p % 3 = 2)) (T p) then coef p else 0) % 3
        = (2 * (if decide (coef p % 3 = 2) then 1 else 0) + (if T p then 1 else 0)) % 3 := by
      by_cases e : coef p % 3 = 2
      · rw [decide_eq_true e]
        cases T p <;> simp <;> omega
      · rw [decide_eq_false e]
        cases T p <;> simp <;> omega
    simp only [List.map_cons, List.sum_cons]
    omega

/-- All residues, when the pivots lie among the bits. -/
theorem range_pivots145 (coef : Nat → Nat) : ∀ (n : Nat) (F : List Nat) (dir : Nat → Nat → Bool)
    (x0 : Nat → Bool) (Z : List Nat), F.length = n → DirectionChart F dir → Z.Nodup →
    (∀ z ∈ Z, coef z % 3 ≠ 0) → (∀ p ∈ F, p ∈ Z) → Z.length + 3 ≤ 2 * n → ∀ C : Nat,
    ∃ y, CosetPts x0 (chartDirs F dir) y ∧
      (Z.map (fun z => if y z then coef z else 0)).sum % 3 = C % 3 := by
  intro n
  induction n with
  | zero => intro F dir x0 Z _ _ _ _ _ h; omega
  | succ n ih =>
    intro F dir x0 Z hlen hchart hZ hcoef hFZ hbound C
    have hlen' : ∀ p ∈ F, (F.erase p).length = n := fun p hp => by
      rw [List.length_erase_of_mem hp, hlen]
      rfl
    rcases Classical.em (∃ z ∈ Z, z ∉ F ∧ ∃ p ∈ F, dir p z = false) with
      ⟨z, hz, hzF, p, hp, hpz⟩ | hA
    · -- a dependent bit misses the free bit `p`: cut by `y_p + y_z`
      have hpZ := hFZ p hp
      have hzp : z ≠ p := fun e => hzF (e ▸ hp)
      have hz' : z ∈ Z.erase p := (List.mem_erase_of_ne hzp).mpr hz
      have hlin := boolLinear_pair114 p z
      have hpell : xor (dir p p) (dir p z) = true := by
        rw [hchart.coordinate p hp p hp, unitDir_self, hpz, Bool.xor_false]
      have hF' : ∀ q ∈ F.erase p, q ∈ (Z.erase p).erase z := by
        intro q hq
        have hqF := List.mem_of_mem_erase hq
        have hqp : q ≠ p := ((List.Nodup.mem_erase_iff hchart.nodup).mp hq).1
        have hqz : q ≠ z := fun e => hzF (e ▸ hqF)
        exact (List.mem_erase_of_ne hqz).mpr ((List.mem_erase_of_ne hqp).mpr (hFZ q hqF))
      have hZlen : ((Z.erase p).erase z).length + 2 = Z.length := by
        have h1 : 0 < (Z.erase p).length := List.length_pos_of_mem hz'
        rw [List.length_erase_of_mem hpZ] at h1
        rw [List.length_erase_of_mem hz', List.length_erase_of_mem hpZ]
        omega
      obtain ⟨y, hy, hs⟩ := ih (F.erase p) (pivotDirection (fun v => xor (v p) (v z)) dir p)
        (pivotBase (fun v => xor (v p) (v z)) dir p (decide (coef p % 3 = coef z % 3)) x0)
        ((Z.erase p).erase z) (hlen' p hp) (directionChart_pivot F dir hchart p hp)
        ((hZ.erase p).erase z)
        (fun w hw => hcoef w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))) hF' (by omega)
        (C + 2 * (if decide (coef p % 3 = coef z % 3) then coef p else 0))
      obtain ⟨hyF, hell⟩ := (pivot_exact_a4 hlin F dir hchart p hp hpell _ x0 y).mp hy
      refine ⟨y, hyF, ?_⟩
      have h2 := pair_sum145 (coef p) (coef z) (y p) (y z) (hcoef p hpZ) (hcoef z hz) hell
      rw [sum_map_erase145 (fun w => if y w then coef w else 0) Z p hpZ,
        sum_map_erase145 (fun w => if y w then coef w else 0) (Z.erase p) z hz']
      generalize (if y p then coef p else 0) = u at h2 ⊢
      generalize (if y z then coef z else 0) = w at h2 ⊢
      generalize (if decide (coef p % 3 = coef z % 3) then coef p else 0) = k at h2 hs
      omega
    · -- every dependent bit contains all free bits
      have hB : ∀ z ∈ Z, z ∉ F → ∀ p ∈ F, dir p z = true := by
        intro z hz hzF p hp
        cases h : dir p z
        · exact absurd ⟨z, hz, hzF, p, hp, h⟩ hA
        · rfl
      have hsplit : ∀ y : Nat → Bool, (Z.map (fun z => if y z then coef z else 0)).sum
          = (F.map (fun z => if y z then coef z else 0)).sum
            + ((Z.filter (fun z => !decide (z ∈ F))).map (fun z => if y z then coef z else 0)).sum := by
        intro y
        have hperm := sum_map_perm145 (fun z => if y z then coef z else 0)
          (Z.filter (fun z => decide (z ∈ F))) F (hZ.filter _) hchart.nodup (fun x => by
            rw [List.mem_filter, decide_eq_true_eq]
            exact ⟨fun h => h.2, fun h => ⟨hFZ x h, h⟩⟩)
        rw [sum_map_split145 _ (fun z => decide (z ∈ F)) Z, hperm]
      have hpick : ∀ j ≤ n + 1, ∃ y, CosetPts x0 (chartDirs F dir) y ∧
          (F.map (fun z => if y z then coef z else 0)).sum % 3
            = (2 * (F.filter (fun p => decide (coef p % 3 = 2))).length + j) % 3 ∧
          (j % 2 = 0 → (Z.filter (fun z => !decide (z ∈ F))).map (fun z => if y z then coef z else 0)
            = (Z.filter (fun z => !decide (z ∈ F))).map (fun z =>
              if xor (x0 z) (xor (parityOver F x0) (parityOver F (fun p => decide (coef p % 3 = 2))))
              then coef z else 0)) := by
        intro j hj
        have hTlen : (F.filter (fun p => decide (p ∈ F.take j))).length = j := by
          have e := nodup_length_eq145 (F.filter (fun p => decide (p ∈ F.take j))) (F.take j)
            (hchart.nodup.filter _) (hchart.nodup.sublist (List.take_sublist j F)) (fun a => by
              rw [List.mem_filter, decide_eq_true_eq]
              exact ⟨fun h => h.2, fun h => ⟨List.mem_of_mem_take h, h⟩⟩)
          rw [e, List.length_take]
          omega
        let v : Nat → Bool := fun p =>
          xor (x0 p) (xor (decide (coef p % 3 = 2)) (decide (p ∈ F.take j)))
        have hyF : ∀ p ∈ F, pt145 F dir x0 v p
            = xor (decide (coef p % 3 = 2)) (decide (p ∈ F.take j)) := by
          intro p hp
          show xor (x0 p) (lin145 F dir v p) = _
          rw [lin145_pivot F dir hchart v p hp]
          show xor (x0 p) (xor (x0 p) _) = _
          rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
        refine ⟨pt145 F dir x0 v, pt145_mem _ _ _ _, ?_, fun hj2 => ?_⟩
        · have e : F.map (fun z => if pt145 F dir x0 v z then coef z else 0)
              = F.map (fun z => if xor (decide (coef z % 3 = 2)) (decide (z ∈ F.take j))
                then coef z else 0) :=
            List.map_congr_left (fun p hp => by rw [hyF p hp])
          rw [e, sum_target145 coef (fun p => decide (p ∈ F.take j)) F
            (fun p hp => hcoef p (hFZ p hp)), hTlen]
        · apply List.map_congr_left
          intro z hz
          obtain ⟨hzZ, hzF⟩ := List.mem_filter.mp hz
          have hzF' : z ∉ F := by simpa using hzF
          have hpar : parityOver F v
              = xor (parityOver F x0) (parityOver F (fun p => decide (coef p % 3 = 2))) := by
            have h1 : parityOver F v = xor (parityOver F x0) (parityOver F (fun p =>
                xor (decide (coef p % 3 = 2)) (decide (p ∈ F.take j)))) := parityOver_xor F x0 _
            have h2 : parityOver F (fun p => xor (decide (coef p % 3 = 2)) (decide (p ∈ F.take j)))
                = xor (parityOver F (fun p => decide (coef p % 3 = 2)))
                  (parityOver F (fun p => decide (p ∈ F.take j))) := parityOver_xor F _ _
            have h3 : parityOver F (fun p => decide (p ∈ F.take j)) = false := by
              rw [parityOver_filter145, hTlen, decide_eq_false (show ¬ j % 2 = 1 by omega)]
            rw [h1, h2, h3, Bool.xor_false]
          have hyz : pt145 F dir x0 v z
              = xor (x0 z) (xor (parityOver F x0) (parityOver F (fun p => decide (coef p % 3 = 2)))) := by
            show xor (x0 z) (lin145 F dir v z) = _
            rw [lin145_ones145 F dir v z (hB z hzZ hzF'), hpar]
          rw [hyz]
      rcases Classical.em (Z.filter (fun z => !decide (z ∈ F)) = []) with hD | hD
      · -- no dependent bit: weights `0, 1, 2`
        have hZF : ∀ x ∈ Z, x ∈ F := fun x hx => Classical.byContradiction (fun h => by
          have : x ∈ Z.filter (fun z => !decide (z ∈ F)) := List.mem_filter.mpr ⟨hx, by simpa using h⟩
          rw [hD] at this
          cases this)
        have hZlen : Z.length = n + 1 := by
          rw [nodup_length_eq145 Z F hZ hchart.nodup (fun a => ⟨hZF a, hFZ a⟩), hlen]
        obtain ⟨y, hy, hs, _⟩ := hpick ((C + (F.filter (fun p => decide (coef p % 3 = 2))).length) % 3)
          (by omega)
        refine ⟨y, hy, ?_⟩
        rw [hsplit y, hD, List.map_nil, List.sum_nil, Nat.add_zero, hs]
        omega
      · -- a dependent bit: weights `0, 2, 4` keep all dependent bits
        have hn3 : 3 ≤ n := by
          obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hD
          obtain ⟨hzZ, hzF⟩ := List.mem_filter.mp hz
          have : (z :: F).length ≤ Z.length := nodup_length_le145 _ _
            (List.nodup_cons.mpr ⟨by simpa using hzF, hchart.nodup⟩) (fun a ha => by
              rcases List.mem_cons.mp ha with h | h
              · rw [h]; exact hzZ
              · exact hFZ a h)
          rw [List.length_cons] at this
          omega
        obtain ⟨K, hK⟩ : ∃ K, K = ((Z.filter (fun z => !decide (z ∈ F))).map (fun z =>
            if xor (x0 z) (xor (parityOver F x0) (parityOver F (fun p => decide (coef p % 3 = 2))))
            then coef z else 0)).sum := ⟨_, rfl⟩
        obtain ⟨t, ht⟩ : ∃ t, t = (C + (F.filter (fun p => decide (coef p % 3 = 2))).length + 2 * K) % 3 :=
          ⟨_, rfl⟩
        have ht3 : t < 3 := by omega
        obtain ⟨y, hy, hs, hd⟩ := hpick (4 * t % 6) (by omega)
        refine ⟨y, hy, ?_⟩
        rw [hsplit y, hd (by omega), ← hK]
        omega

/-- A sum of signed bits spanning a chart of dimension `f` with at most `2 f - 3` bits takes
    all residues. -/
theorem range145 (coef : Nat → Nat) {F : List Nat} {dir : Nat → Nat → Bool} (x0 : Nat → Bool)
    {Z : List Nat} (hchart : DirectionChart F dir) (hZ : Z.Nodup) (hcoef : ∀ z ∈ Z, coef z % 3 ≠ 0)
    (hsep : Sep145 F dir Z) (hlen : Z.length + 3 ≤ 2 * F.length) (C : Nat) :
    ∃ y, CosetPts x0 (chartDirs F dir) y ∧
      (Z.map (fun z => if y z then coef z else 0)).sum % 3 = C % 3 := by
  obtain ⟨F', dir', hc, hs, hl, hsub⟩ := exists_pivots_sep145 hchart hsep
  obtain ⟨y, hy, h⟩ := range_pivots145 coef _ F' dir' x0 Z rfl hc hZ hcoef hsub (by omega) C
  exact ⟨y, (hs _ _).mp hy, h⟩

/-- A sum of spanning signed bits that misses a residue has `2 f ≤ |Z| + 2`. -/
theorem missed145 (coef : Nat → Nat) {F : List Nat} {dir : Nat → Nat → Bool} (x0 : Nat → Bool)
    {Z : List Nat} (hchart : DirectionChart F dir) (hZ : Z.Nodup) (hcoef : ∀ z ∈ Z, coef z % 3 ≠ 0)
    (hsep : Sep145 F dir Z) (C : Nat)
    (hmiss : ∀ y, CosetPts x0 (chartDirs F dir) y →
      (Z.map (fun z => if y z then coef z else 0)).sum % 3 ≠ C % 3) :
    2 * F.length ≤ Z.length + 2 := by
  refine Nat.le_of_not_lt (fun hlt => ?_)
  obtain ⟨y, hy, h⟩ := range145 coef x0 hchart hZ hcoef hsep (by omega) C
  exact hmiss y hy h
