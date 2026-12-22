import KnuthConjecture.Charts.V14over5Linear

/-- The function with the coefficients `c` on `F_2^n`. -/
def spec145 (n : Nat) (c : List Bool → Int) (y : List Bool) : Int :=
  ((allMasks n).map (fun w => c w * chiZ w y)).sum

/-- The function never vanishes mod `3`. -/
def Never3_145 (n : Nat) (c : List Bool → Int) : Prop :=
  ∀ y ∈ allMasks n, spec145 n c y % 3 ≠ 0

/-- The support of the coefficients is orthogonal to no nonzero vector. -/
def Full145 (n : Nat) (c : List Bool → Int) : Prop :=
  ∀ y ∈ allMasks n, (∀ w ∈ allMasks n, c w % 3 ≠ 0 → dotB w y = false) → y = zerosM145 n

/-- The number of nonzero coefficients. -/
def supp145 (n : Nat) (c : List Bool → Int) : Nat :=
  (allMasks n).countP (fun w => decide (c w % 3 ≠ 0))

/-- The number of nonzero coefficients at nonconstant characters. -/
def nc145 (n : Nat) (c : List Bool → Int) : Nat :=
  (allMasks n).countP (fun w => decide (w ≠ zerosM145 n ∧ c w % 3 ≠ 0))

theorem sum_emod145 {α : Type} (L : List α) (f g : α → Int)
    (h : ∀ x ∈ L, f x % 3 = g x % 3) : (L.map f).sum % 3 = (L.map g).sum % 3 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem sum_swap145 {α β : Type} (L : List α) (M : List β) (F : α → β → Int) :
    (L.map (fun a => (M.map (fun b => F a b)).sum)).sum
      = (M.map (fun b => (L.map (fun a => F a b)).sum)).sum := by
  induction L with
  | nil => simp [sum_map_zero_int]
  | cons a L ih =>
    have e : ∀ b, (List.map (fun a' => F a' b) (a :: L)).sum
        = F a b + (L.map (fun a' => F a' b)).sum := fun b => by simp
    simp only [e]
    rw [List.map_cons, List.sum_cons, ih, sum_map_add_int]

theorem sum_indicator_gen145 {α : Type} [DecidableEq α] (L : List α) (hL : L.Nodup) (u : α)
    (hu : u ∈ L) (g : α → Int) :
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
        exact sum_map_zero_int L
      rw [h0]
      omega
    · rw [ite_eq_right hau]
      have huL : u ∈ L := by
        rcases List.mem_cons.mp hu with h | h
        · exact absurd h.symm hau
        · exact h
      rw [ih hnd.2 huL]
      omega

theorem any_id_false_iff145 : ∀ (l : List Bool), l.any id = false ↔ l = zerosM145 l.length
  | [] => by simp [zerosM145]
  | x :: xs => by
    have ih := any_id_false_iff145 xs
    rw [List.length_cons, zerosM_succ145]
    cases x
    · simp [ih]
    · simp

theorem xorM_any_iff145 (w u : List Bool) (h : w.length = u.length) :
    (xorM145 w u).any id = false ↔ w = u := by
  rw [any_id_false_iff145, length_xorM145 h]
  constructor
  · intro h0
    exact eq_of_xorM_zeros145 w u h h0
  · intro h0
    subst h0
    exact xorM_self145 w

theorem chiZ_false_cons145 (w' : List Bool) (x : Bool) (y' : List Bool) :
    chiZ (false :: w') (x :: y') = chiZ w' y' := by
  cases x <;> simp [chiZ, dotB]

theorem chiZ_true_cons145 (w' : List Bool) (x : Bool) (y' : List Bool) :
    chiZ (true :: w') (x :: y') = signZ x * chiZ w' y' := by
  cases x
  · simp [chiZ, dotB, signZ]
  · have : dotB (true :: w') (true :: y') = xor true (dotB w' y') := rfl
    unfold chiZ
    rw [this, signZ_xor]

theorem spec_split145 (n : Nat) (c : List Bool → Int) (x : Bool) (y' : List Bool) :
    spec145 (n + 1) c (x :: y') =
      spec145 n (fun w' => c (false :: w') + signZ x * c (true :: w')) y' := by
  unfold spec145
  simp only [allMasks, List.map_append, List.sum_append, List.map_map]
  rw [← sum_map_add_int]
  congr 1
  apply List.map_congr_left
  intro w _
  simp only [Function.comp, chiZ_false_cons145, chiZ_true_cons145, Int.add_mul]
  rw [Int.mul_assoc, Int.mul_left_comm]

theorem spec_emod145 (n : Nat) (c c' : List Bool → Int)
    (h : ∀ w ∈ allMasks n, c w % 3 = c' w % 3) (y : List Bool) :
    spec145 n c y % 3 = spec145 n c' y % 3 := by
  unfold spec145
  apply sum_emod145
  intro w hw
  have := h w hw
  rcases chiZ_pm w y with e | e <;> rw [e] <;> omega

theorem sum_map_mul_right145 {α : Type} (L : List α) (f : α → Int) (k : Int) :
    (L.map (fun x => f x * k)).sum = (L.map f).sum * k := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

theorem sum_const_one145 {α : Type} (L : List α) :
    (L.map (fun _ => (1 : Int))).sum = (L.length : Int) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega

theorem sum_ite_countP145 {α : Type} (L : List α) (P : α → Prop) [DecidablePred P] :
    (L.map (fun x => if P x then (1 : Int) else 0)).sum
      = (L.countP (fun x => decide (P x)) : Int) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : P x <;> simp [h] <;> omega

theorem sum_chiZ_mul145 (n : Nat) (w u : List Bool) (hw : w.length = n) (hu : u.length = n) :
    ((allMasks n).map (fun y => chiZ w y * chiZ u y)).sum = if w = u then 2 ^ n else 0 := by
  have h1 : ∀ y ∈ allMasks n, chiZ w y * chiZ u y = chiZ (xorM145 w u) y := by
    intro y _
    exact chiZ_mul w u y (by rw [hw, hu])
  rw [List.map_congr_left h1, sum_chiZ_allMasks _ n (by rw [length_xorM145 (by rw [hw, hu]), hw])]
  by_cases h : w = u
  · subst h
    have : (xorM145 w w).any id = false := (xorM_any_iff145 w w rfl).mpr rfl
    rw [this]
    simp
  · have : ¬ (xorM145 w u).any id = false := fun h' => h ((xorM_any_iff145 w u (by rw [hw, hu])).mp h')
    have h2 : (xorM145 w u).any id = true := by
      cases hh : (xorM145 w u).any id
      · exact absurd hh this
      · rfl
    rw [h2, ite_eq_right h]
    rfl

/-- The coefficient of `χ_u` from the values of the function. -/
theorem spec_coeff145 (n : Nat) (c : List Bool → Int) (u : List Bool) (hu : u ∈ allMasks n) :
    ((allMasks n).map (fun y => spec145 n c y * chiZ u y)).sum = 2 ^ n * c u := by
  have hul : u.length = n := mem_allMasks_iff145.mp hu
  have h1 : ∀ y ∈ allMasks n, spec145 n c y * chiZ u y
      = ((allMasks n).map (fun w => c w * (chiZ w y * chiZ u y))).sum := by
    intro y _
    unfold spec145
    rw [← sum_map_mul_right145]
    apply congrArg
    apply List.map_congr_left
    intro w _
    rw [Int.mul_assoc]
  rw [List.map_congr_left h1, sum_swap145 (allMasks n) (allMasks n)
    (fun y w => c w * (chiZ w y * chiZ u y))]
  have h2 : ∀ w ∈ allMasks n, ((allMasks n).map (fun y => c w * (chiZ w y * chiZ u y))).sum
      = if w = u then 2 ^ n * c w else 0 := by
    intro w hw
    rw [sum_map_mul_left_int, sum_chiZ_mul145 n w u (mem_allMasks_iff145.mp hw) hul]
    by_cases h : w = u
    · rw [ite_eq_left h, ite_eq_left h, Int.mul_comm]
    · rw [ite_eq_right h, ite_eq_right h, Int.mul_zero]
  rw [List.map_congr_left h2]
  exact sum_indicator_gen145 (allMasks n) (nodup_allMasks145 n) u hu (fun w => 2 ^ n * c w)

theorem parseval145 (n : Nat) (c : List Bool → Int) :
    ((allMasks n).map (fun y => spec145 n c y * spec145 n c y)).sum
      = 2 ^ n * ((allMasks n).map (fun w => c w * c w)).sum := by
  have h1 : ∀ y ∈ allMasks n, spec145 n c y * spec145 n c y
      = ((allMasks n).map (fun u => c u * (spec145 n c y * chiZ u y))).sum := by
    intro y _
    have e : spec145 n c y * spec145 n c y
        = spec145 n c y * ((allMasks n).map (fun u => c u * chiZ u y)).sum := rfl
    rw [e, ← sum_map_mul_left_int]
    apply congrArg
    apply List.map_congr_left
    intro u _
    rw [← Int.mul_assoc, Int.mul_comm (spec145 n c y) (c u), Int.mul_assoc]
  rw [List.map_congr_left h1, sum_swap145 (allMasks n) (allMasks n)
    (fun y u => c u * (spec145 n c y * chiZ u y))]
  have h2 : ∀ u ∈ allMasks n, ((allMasks n).map (fun y => c u * (spec145 n c y * chiZ u y))).sum
      = 2 ^ n * (c u * c u) := by
    intro u hu
    rw [sum_map_mul_left_int, spec_coeff145 n c u hu, Int.mul_left_comm]
  rw [List.map_congr_left h2, sum_map_mul_left_int]

theorem sq_emod3_145 (x : Int) (h : x % 3 ≠ 0) : x * x % 3 = 1 := by
  rw [Int.mul_emod]
  have : x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h1 | h1 <;> rw [h1] <;> omega

theorem sq_emod3_zero145 (x : Int) (h : x % 3 = 0) : x * x % 3 = 0 := by
  rw [Int.mul_emod, h]
  omega

theorem supp_sq_mod145 (n : Nat) (c : List Bool → Int) :
    ((allMasks n).map (fun w => c w * c w)).sum % 3 = (supp145 n c : Int) % 3 := by
  have h := sum_emod145 (allMasks n) (fun w => c w * c w)
    (fun w => if c w % 3 ≠ 0 then (1 : Int) else 0) (by
      intro w _
      by_cases hw : c w % 3 = 0
      · rw [ite_eq_right (fun h' => h' hw)]
        have := sq_emod3_zero145 _ hw
        omega
      · rw [ite_eq_left hw]
        have := sq_emod3_145 _ hw
        omega)
  rw [h, sum_ite_countP145]
  rfl

theorem mul_cancel_pow2_145 (n : Nat) (s : Int) (h : (2 : Int) ^ n * s % 3 = (2 : Int) ^ n % 3) :
    s % 3 = 1 := by
  rw [Int.mul_emod] at h
  rcases two_pow_mod3 n with hp | hp <;> rw [hp] at h <;> omega

/-- A function with all values nonzero mod `3` has `1` mod `3` nonzero coefficients. -/
theorem parity145 (n : Nat) (c : List Bool → Int) (hN : Never3_145 n c) :
    supp145 n c % 3 = 1 := by
  have h1 : ((allMasks n).map (fun y => spec145 n c y * spec145 n c y)).sum % 3
      = ((allMasks n).map (fun _ => (1 : Int))).sum % 3 := by
    apply sum_emod145
    intro y hy
    have := sq_emod3_145 _ (hN y hy)
    omega
  rw [parseval145, sum_const_one145, length_allMasks145] at h1
  have h2 : (2 : Int) ^ n * ((allMasks n).map (fun w => c w * c w)).sum % 3
      = (2 : Int) ^ n * (supp145 n c : Int) % 3 := by
    rw [Int.mul_emod, supp_sq_mod145, ← Int.mul_emod]
  have h3 : (2 : Int) ^ n * (supp145 n c : Int) % 3 = (2 : Int) ^ n % 3 := by
    rw [← h2, h1]
    simp
  have := mul_cancel_pow2_145 n _ h3
  omega

/-- A function that vanishes mod `3` everywhere has all coefficients zero mod `3`. -/
theorem spec_zero145 (n : Nat) (c : List Bool → Int)
    (h : ∀ y ∈ allMasks n, spec145 n c y % 3 = 0) : ∀ u ∈ allMasks n, c u % 3 = 0 := by
  intro u hu
  have h1 := spec_coeff145 n c u hu
  have h2 : ((allMasks n).map (fun y => spec145 n c y * chiZ u y)).sum % 3
      = ((allMasks n).map (fun _ => (0 : Int))).sum % 3 := by
    apply sum_emod145
    intro y hy
    have := h y hy
    rcases chiZ_pm u y with e | e <;> rw [e] <;> omega
  rw [h1, sum_map_zero_int] at h2
  rw [Int.mul_emod] at h2
  rcases two_pow_mod3 n with hp | hp <;> rw [hp] at h2 <;> omega

/-- The coordinates of the point `y` along the rows `B`. -/
def phi145 (B : List (List Bool)) (y : List Bool) : List Bool := B.map (fun b => dotB b y)

theorem sum_comb145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hI : Indep145 n B) (hlen : B.length = n) (f : List Bool → Int) :
    ((allMasks n).map (fun x => f (comb145 n B x))).sum = ((allMasks n).map f).sum := by
  have h := sum_map_perm_int145 f (comb_perm145 n B hB hI hlen)
  rw [List.map_map] at h
  exact h

theorem countP_comb145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hI : Indep145 n B) (hlen : B.length = n) (p : List Bool → Bool) :
    (allMasks n).countP (fun x => p (comb145 n B x)) = (allMasks n).countP p := by
  have h := (comb_perm145 n B hB hI hlen).countP_eq p
  rw [List.countP_map] at h
  exact h

theorem comb_surj145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hI : Indep145 n B) (hlen : B.length = n) {w : List Bool} (hw : w ∈ allMasks n) :
    ∃ x ∈ allMasks n, comb145 n B x = w := by
  have := (comb_perm145 n B hB hI hlen).mem_iff.mpr hw
  obtain ⟨x, hx, e⟩ := List.mem_map.mp this
  exact ⟨x, hx, e⟩

theorem phi_surj145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hA : Ann0_145 n B) (hlen : B.length = n) {y' : List Bool} (hy' : y' ∈ allMasks n) :
    ∃ y ∈ allMasks n, phi145 B y = y' := by
  have := (phi_perm145 n B hB hA hlen).mem_iff.mpr hy'
  obtain ⟨y, hy, e⟩ := List.mem_map.mp this
  exact ⟨y, hy, e⟩

theorem phi_zeros145 (n : Nat) (B : List (List Bool)) (hlen : B.length = n) :
    phi145 B (zerosM145 n) = zerosM145 n := by
  have h := map_dotB_zero145 (B := B) (y := zerosM145 n)
    (fun b _ => dotB_zerosM_right145 b n)
  rw [hlen] at h
  exact h

/-- The values are unchanged by a change of coordinates. -/
theorem spec_reduce145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hI : Indep145 n B) (hlen : B.length = n) (c : List Bool → Int) (y : List Bool)
    (hy : y.length = n) :
    spec145 n c y = spec145 n (fun x => c (comb145 n B x)) (phi145 B y) := by
  unfold spec145
  rw [← sum_comb145 n B hB hI hlen (fun w => c w * chiZ w y)]
  apply congrArg
  apply List.map_congr_left
  intro x hx
  have hxl : x.length = B.length := by rw [hlen]; exact mem_allMasks_iff145.mp hx
  show c (comb145 n B x) * chiZ (comb145 n B x) y = c (comb145 n B x) * chiZ x (phi145 B y)
  unfold chiZ phi145
  rw [dotB_comb145 n B hB x y hxl hy]

theorem never3_reduce145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hI : Indep145 n B) (hA : Ann0_145 n B) (hlen : B.length = n) (c : List Bool → Int)
    (hN : Never3_145 n c) : Never3_145 n (fun x => c (comb145 n B x)) := by
  intro y' hy'
  obtain ⟨y, hy, rfl⟩ := phi_surj145 n B hB hA hlen hy'
  rw [← spec_reduce145 n B hB hI hlen c y (mem_allMasks_iff145.mp hy)]
  exact hN y hy

theorem full_reduce145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hI : Indep145 n B) (hA : Ann0_145 n B) (hlen : B.length = n) (c : List Bool → Int)
    (hF : Full145 n c) : Full145 n (fun x => c (comb145 n B x)) := by
  intro y' hy' hort
  obtain ⟨y, hy, rfl⟩ := phi_surj145 n B hB hA hlen hy'
  have h0 : y = zerosM145 n := by
    apply hF y hy
    intro w hw hcw
    obtain ⟨x, hx, rfl⟩ := comb_surj145 n B hB hI hlen hw
    have h1 := hort x hx hcw
    have hxl : x.length = B.length := by rw [hlen]; exact mem_allMasks_iff145.mp hx
    rw [dotB_comb145 n B hB x y hxl (mem_allMasks_iff145.mp hy)]
    exact h1
  rw [h0, phi_zeros145 n B hlen]

theorem nc_reduce145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hI : Indep145 n B) (hlen : B.length = n) (c : List Bool → Int) :
    nc145 n (fun x => c (comb145 n B x)) = nc145 n c := by
  unfold nc145
  rw [← countP_comb145 n B hB hI hlen (fun w => decide (w ≠ zerosM145 n ∧ c w % 3 ≠ 0))]
  apply List.countP_congr
  intro x hx
  have hxl : x.length = n := mem_allMasks_iff145.mp hx
  have hiff : comb145 n B x ≠ zerosM145 n ↔ x ≠ zerosM145 n := by
    constructor
    · intro h h'
      apply h
      rw [h']
      have hz := comb_zerosM145 n B
      rw [hlen] at hz
      exact hz
    · intro h h'
      exact h (hI x (by rw [hlen]; exact hx) h' |>.trans (by rw [hlen]))
  simp only [decide_eq_true_eq]
  rw [hiff]

theorem supp_reduce145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hI : Indep145 n B) (hlen : B.length = n) (c : List Bool → Int) :
    supp145 n (fun x => c (comb145 n B x)) = supp145 n c := by
  unfold supp145
  exact countP_comb145 n B hB hI hlen (fun w => decide (c w % 3 ≠ 0))
