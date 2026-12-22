import KnuthConjecture.Charts.V14over5Step
import KnuthConjecture.Charts.V3n7Skeleton

set_option autoImplicit false

/-- The linear form of coordinate `i` on a chart: its coefficients at the pivots. -/
def form37 (Fp : List Nat) (dir : Nat → Nat → Bool) (i : Nat) : List Bool :=
  Fp.map (fun p => dir p i)

/-- The coefficient `±1` of coordinate `i` in the target, as the representative `1` or `2`. -/
def wt37 (sign : Nat → Bool) (i : Nat) : Int := if sign i then 2 else 1

/-- The coefficients of `H = ∑_i a_i x_i - r` on the chart, in the characters `χ_w`: the constant
    `-(∑ a_i + r)` at the zero frequency, and at each frequency the signs `a_i (-1)^{x0 i}` of
    the real coordinates `i` whose form it is. -/
def coef37 (sign : Nat → Bool) (r : Nat) (x0 : Nat → Bool) (Re Fp : List Nat)
    (dir : Nat → Nat → Bool) (w : List Bool) : Int :=
  (if w = zerosM145 Fp.length then -((Re.map (wt37 sign)).sum + (r : Int)) else 0) +
    ((Re.filter (fun i => form37 Fp dir i == w)).map
      (fun i => wt37 sign i * signZ (x0 i))).sum

theorem length_form37 (Fp : List Nat) (dir : Nat → Nat → Bool) (i : Nat) :
    (form37 Fp dir i).length = Fp.length := by
  simp [form37]

/-- The shift of the chart point is the value of the form of the coordinate. -/
theorem spanShift_chart37 (Fp : List Nat) (dir : Nat → Nat → Bool) (y : List Bool) (i : Nat) :
    spanShift (chartDirs Fp dir) y i = dotB (form37 Fp dir i) y := by
  rw [spanShift_eq_dotB]
  simp [chartDirs, form37, List.map_map, Function.comp_def]

/-- The weighted sum of the target at the chart point `y`, as an integer. -/
theorem wsum_int37 (sign : Nat → Bool) (x0 : Nat → Bool) (Fp : List Nat)
    (dir : Nat → Nat → Bool) (y : List Bool) : ∀ (Re : List Nat),
    (wsumOver sign Re (fun i => xor (x0 i) (spanShift (chartDirs Fp dir) y i)) : Int)
      = (Re.map (fun i => wt37 sign i *
          bitZ (xor (x0 i) (dotB (form37 Fp dir i) y)))).sum := by
  intro Re
  induction Re with
  | nil => rfl
  | cons i is ih =>
    have h1 : (wcontrib sign i (fun k => xor (x0 k) (spanShift (chartDirs Fp dir) y k)) : Int)
        = wt37 sign i * bitZ (xor (x0 i) (dotB (form37 Fp dir i) y)) := by
      unfold wcontrib wt37 bitZ
      simp only [spanShift_chart37]
      cases h : xor (x0 i) (dotB (form37 Fp dir i) y) <;> cases sign i <;> simp
    unfold wsumOver at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [← ih, ← h1]
    omega

/-- Grouping the coordinates of a list by their form. -/
theorem sum_class37 (n : Nat) (y : List Bool) (form : Nat → List Bool) (g : Nat → Int) :
    ∀ (Re : List Nat), (∀ i ∈ Re, (form i).length = n) →
    ((allMasks n).map (fun w =>
        ((Re.filter (fun i => form i == w)).map g).sum * chiZ w y)).sum
      = (Re.map (fun i => g i * chiZ (form i) y)).sum := by
  intro Re
  induction Re with
  | nil => intro _; simp [sum_map_zero_int]
  | cons i is ih =>
    intro hlen
    have hi : (form i).length = n := hlen i List.mem_cons_self
    have ih' := ih (fun j hj => hlen j (List.mem_cons_of_mem _ hj))
    have e : ∀ w : List Bool,
        (((i :: is).filter (fun j => form j == w)).map g).sum * chiZ w y
          = (if w = form i then g i * chiZ w y else 0) +
            ((is.filter (fun j => form j == w)).map g).sum * chiZ w y := by
      intro w
      by_cases h : w = form i
      · subst h
        simp [Int.add_mul]
      · have h' : ¬ form i = w := fun h2 => h h2.symm
        simp [h, h']
    simp only [e, sum_map_add_int, ih']
    rw [sum_indicator_gen145 (allMasks n) (nodup_allMasks145 n) (form i)
      (mem_allMasks_iff145.mpr hi) (fun w => g i * chiZ w y)]
    simp

/-- The spectrum of `H` on the chart, exactly: `H(y) = -r - 2 W(y)`, which is `W(y) - r` mod 3. -/
theorem spec_coef37 (sign : Nat → Bool) (r : Nat) (x0 : Nat → Bool) (Re Fp : List Nat)
    (dir : Nat → Nat → Bool) (y : List Bool) :
    spec145 Fp.length (coef37 sign r x0 Re Fp dir) y
      = -(r : Int) - 2 * (wsumOver sign Re
          (fun i => xor (x0 i) (spanShift (chartDirs Fp dir) y i)) : Int) := by
  have hz : zerosM145 Fp.length ∈ allMasks Fp.length :=
    mem_allMasks_iff145.mpr (length_zerosM145 _)
  have h0 : ((allMasks Fp.length).map (fun w =>
      (if w = zerosM145 Fp.length then -((Re.map (wt37 sign)).sum + (r : Int)) else 0) *
        chiZ w y)).sum = -((Re.map (wt37 sign)).sum + (r : Int)) := by
    have e : ∀ w : List Bool,
        (if w = zerosM145 Fp.length then -((Re.map (wt37 sign)).sum + (r : Int)) else 0) *
          chiZ w y
        = if w = zerosM145 Fp.length then
            -((Re.map (wt37 sign)).sum + (r : Int)) * chiZ w y else 0 := by
      intro w
      by_cases h : w = zerosM145 Fp.length <;> simp [h]
    simp only [e]
    rw [sum_indicator_gen145 (allMasks Fp.length) (nodup_allMasks145 _) (zerosM145 Fp.length) hz
      (fun w => -((Re.map (wt37 sign)).sum + (r : Int)) * chiZ w y)]
    simp [chiZ, dotB_zerosM145, signZ]
  have h1 := sum_class37 Fp.length y (form37 Fp dir) (fun i => wt37 sign i * signZ (x0 i)) Re
    (fun i _ => length_form37 Fp dir i)
  have h2 := sum_sign_expand Re (form37 Fp dir) (wt37 sign) x0 y
  rw [← wsum_int37 sign x0 Fp dir y Re] at h2
  unfold spec145 coef37
  simp only [Int.add_mul, sum_map_add_int]
  rw [h0, h1]
  omega

/-- The target holds at the chart point `y` iff `H(y) ≡ 0` (mod 3). -/
theorem gmod3_iff_spec37 (sign : Nat → Bool) (r : Nat) (x0 : Nat → Bool) (Re Fp : List Nat)
    (dir : Nat → Nat → Bool) (y : List Bool) :
    GMOD3 sign r Re (fun i => xor (x0 i) (spanShift (chartDirs Fp dir) y i)) = true ↔
      spec145 Fp.length (coef37 sign r x0 Re Fp dir) y % 3 = 0 := by
  rw [spec_coef37 sign r x0 Re Fp dir y]
  unfold GMOD3
  rw [decide_eq_true_iff]
  omega

theorem spanShift_nil_right37 (D : List (Nat → Bool)) : spanShift D [] = fun _ => false := by
  cases D <;> rfl

/-- Only the first `D.length` entries of a mask matter. -/
theorem spanShift_take37 : ∀ (D : List (Nat → Bool)) (mask : List Bool),
    spanShift D mask = spanShift D (mask.take D.length) := by
  intro D
  induction D with
  | nil => intro mask; rfl
  | cons d ds ih =>
    intro mask
    cases mask with
    | nil => rfl
    | cons m ms =>
      funext i
      show (if m then xor (d i) (spanShift ds ms i) else spanShift ds ms i) =
        (if m then xor (d i) (spanShift ds (ms.take ds.length) i)
          else spanShift ds (ms.take ds.length) i)
      rw [← congrFun (ih ms) i]

/-- Padding a mask with zeros changes nothing. -/
theorem spanShift_pad37 : ∀ (D : List (Nat → Bool)) (mask : List Bool) (k : Nat),
    spanShift D (mask ++ zerosM145 k) = spanShift D mask := by
  intro D
  induction D with
  | nil => intro mask k; rfl
  | cons d ds ih =>
    intro mask k
    cases mask with
    | nil =>
      cases k with
      | zero => rfl
      | succ k =>
        funext i
        have h := congrFun (ih [] k) i
        rw [spanShift_nil_right37] at h
        exact h
    | cons m ms =>
      funext i
      show (if m then xor (d i) (spanShift ds (ms ++ zerosM145 k) i)
          else spanShift ds (ms ++ zerosM145 k) i) =
        (if m then xor (d i) (spanShift ds ms i) else spanShift ds ms i)
      rw [ih ms k]

/-- Every combination of the directions is the combination of a mask of full length. -/
theorem exists_len_mask37 (D : List (Nat → Bool)) (mask : List Bool) :
    ∃ y : List Bool, y.length = D.length ∧ spanShift D y = spanShift D mask := by
  refine ⟨mask.take D.length ++ zerosM145 (D.length - (mask.take D.length).length), ?_, ?_⟩
  · simp only [List.length_append, length_zerosM145, List.length_take]
    omega
  · rw [spanShift_pad37, ← spanShift_take37]

/-- The state accepts iff `H` has a zero on the chart. -/
theorem accepting_iff_spec37 (σ : State145)
    (hc : CorrectOnCoset σ.sign σ.r σ.Re σ.c σ.x0 (chartDirs σ.Fp σ.dir)) :
    σ.Accepting ↔ ∃ y ∈ allMasks σ.Fp.length,
      spec145 σ.Fp.length (coef37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir) y % 3 = 0 := by
  constructor
  · rintro ⟨mask, hm⟩
    obtain ⟨y, hyl, hy⟩ := exists_len_mask37 (chartDirs σ.Fp σ.dir) mask
    have hyl' : y.length = σ.Fp.length := by simpa [chartDirs] using hyl
    refine ⟨y, mem_allMasks_iff145.mpr hyl', ?_⟩
    rw [← gmod3_iff_spec37]
    have hpt : (fun i => xor (σ.x0 i) (spanShift (chartDirs σ.Fp σ.dir) y i)) =
        σ.point mask := by
      funext i
      rw [hy]
      rfl
    rw [← hc y, hpt]
    exact hm
  · rintro ⟨y, _, h0⟩
    refine ⟨y, ?_⟩
    have h1 := (gmod3_iff_spec37 σ.sign σ.r σ.x0 σ.Re σ.Fp σ.dir y).mpr h0
    show circuitOutput σ.c
      (fun i => xor (σ.x0 i) (spanShift (chartDirs σ.Fp σ.dir) y i)) = true
    rw [hc y, h1]

/-- A direction list all of whose members vanish at `i` shifts nothing at `i`. -/
theorem spanShift_false_of_all37 (i : Nat) : ∀ (D : List (Nat → Bool)) (mask : List Bool),
    (∀ d ∈ D, d i = false) → spanShift D mask i = false := by
  intro D
  induction D with
  | nil => intro mask _; rfl
  | cons d ds ih =>
    intro mask h
    cases mask with
    | nil => rfl
    | cons m ms =>
      have hd : d i = false := h d List.mem_cons_self
      have hr : spanShift ds ms i = false :=
        ih ms (fun e he => h e (List.mem_cons_of_mem _ he))
      show (if m then xor (d i) (spanShift ds ms i) else spanShift ds ms i) = false
      rw [hd, hr]
      cases m <;> rfl

/-- On a chart the pivots read off the mask: a mask whose combination vanishes at every pivot is
    zero. -/
theorem spanShift_pivots37 : ∀ (Fp : List Nat) (dir : Nat → Nat → Bool), Fp.Nodup →
    (∀ i ∈ Fp, ∀ j ∈ Fp, dir i j = unitDir i j) → ∀ y : List Bool, y.length = Fp.length →
    (∀ p ∈ Fp, spanShift (Fp.map dir) y p = false) → y = zerosM145 Fp.length := by
  intro Fp
  induction Fp with
  | nil =>
    intro dir _ _ y hy _
    have : y = [] := List.eq_nil_of_length_eq_zero (by simpa using hy)
    subst this
    rfl
  | cons p0 rest ih =>
    intro dir hnd hcoord y hy hall
    have hnd' := List.nodup_cons.mp hnd
    cases y with
    | nil => simp at hy
    | cons m ms =>
      have hms : ms.length = rest.length := by simpa using hy
      have hdd : ∀ d ∈ rest.map dir, d p0 = false := by
        intro d hd
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
        rw [hcoord q (List.mem_cons_of_mem _ hq) p0 List.mem_cons_self]
        have : p0 ≠ q := fun h => hnd'.1 (h ▸ hq)
        simp [unitDir, this]
      have h0 := hall p0 List.mem_cons_self
      have hself : dir p0 p0 = true := by
        rw [hcoord p0 List.mem_cons_self p0 List.mem_cons_self]
        simp [unitDir]
      have hm : m = false := by
        change (if m then xor (dir p0 p0) (spanShift (rest.map dir) ms p0)
          else spanShift (rest.map dir) ms p0) = false at h0
        rw [hself, spanShift_false_of_all37 p0 _ ms hdd] at h0
        cases m
        · rfl
        · simp at h0
      subst hm
      have hrest : ms = zerosM145 rest.length := by
        refine ih dir hnd'.2 (fun i hi j hj =>
          hcoord i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)) ms hms ?_
        intro p hp
        exact hall p (List.mem_cons_of_mem _ hp)
      rw [hrest]
      rfl

/-- Real forms with no common nonzero kernel vector have no nonzero orthogonal vector. -/
theorem ann0_forms37 (Fp Re : List Nat) (dir : Nat → Nat → Bool) (hch : DirectionChart Fp dir)
    (hspan : ∀ mask : List Bool, (∀ i ∈ Re, spanShift (chartDirs Fp dir) mask i = false) →
      ∀ p ∈ Fp, spanShift (chartDirs Fp dir) mask p = false) :
    Ann0_145 Fp.length (Re.map (form37 Fp dir)) := by
  intro y hy hort
  have hl : y.length = Fp.length := mem_allMasks_iff145.mp hy
  refine spanShift_pivots37 Fp dir hch.nodup hch.coordinate y hl ?_
  exact hspan y (fun i hi => by
    rw [spanShift_chart37]
    exact hort _ (List.mem_map.mpr ⟨i, hi, rfl⟩))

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

theorem filter_single37 (p : Nat → Bool) : ∀ (Re : List Nat) (i : Nat), Re.Nodup → i ∈ Re →
    p i = true → (∀ j ∈ Re, j ≠ i → p j = false) → Re.filter p = [i] := by
  intro Re
  induction Re with
  | nil => intro i _ hi; simp at hi
  | cons a rest ih =>
    intro i hnd hi hpi hothers
    have hnd' := List.nodup_cons.mp hnd
    by_cases hai : a = i
    · subst hai
      have hnil : rest.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        have hja : j ≠ a := fun h => hnd'.1 (h ▸ hj)
        simp [hothers j (List.mem_cons_of_mem _ hj) hja]
      simp [hpi, hnil]
    · have hpa : p a = false := hothers a List.mem_cons_self hai
      have hir : i ∈ rest := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h.symm hai
        · exact h
      rw [List.filter_cons, ite_eq_right (by simp [hpa])]
      exact ih i hnd'.2 hir hpi (fun j hj hji => hothers j (List.mem_cons_of_mem _ hj) hji)

/-- The coefficient at the form of a real coordinate of a distinct nonzero class is `±1`. -/
theorem coef_form37 (sign : Nat → Bool) (r : Nat) (x0 : Nat → Bool) (Re Fp : List Nat)
    (dir : Nat → Nat → Bool) (hRe : Re.Nodup) (i : Nat) (hi : i ∈ Re)
    (hnz : ∃ p ∈ Fp, dir p i = true)
    (hdist : ∀ j ∈ Re, j ≠ i → ∃ p ∈ Fp, dir p i ≠ dir p j) :
    coef37 sign r x0 Re Fp dir (form37 Fp dir i) % 3 ≠ 0 := by
  have hne : form37 Fp dir i ≠ zerosM145 Fp.length := by
    intro h
    obtain ⟨p, hp, hd⟩ := hnz
    have hmem : true ∈ form37 Fp dir i := List.mem_map.mpr ⟨p, hp, hd⟩
    rw [h] at hmem
    simp [zerosM145] at hmem
  have hsingle : Re.filter (fun j => form37 Fp dir j == form37 Fp dir i) = [i] := by
    refine filter_single37 _ Re i hRe hi (by simp) (fun j hj hji => ?_)
    obtain ⟨p, hp, hpd⟩ := hdist j hj hji
    have hne' : form37 Fp dir j ≠ form37 Fp dir i := by
      intro h
      have := (List.map_eq_map_iff.mp h) p hp
      exact hpd this.symm
    simpa using hne'
  unfold coef37
  rw [ite_eq_right hne, hsingle]
  unfold wt37
  cases hs : sign i <;> cases hx : x0 i <;> simp [signZ, hs, hx]

/-- At most one nonconstant frequency per real coordinate. -/
theorem nc_coef_le37 (sign : Nat → Bool) (r : Nat) (x0 : Nat → Bool) (Re Fp : List Nat)
    (dir : Nat → Nat → Bool) :
    nc145 Fp.length (coef37 sign r x0 Re Fp dir) ≤ Re.length := by
  unfold nc145
  rw [List.countP_eq_length_filter]
  have hnd : ((allMasks Fp.length).filter (fun w => decide (w ≠ zerosM145 Fp.length ∧
      coef37 sign r x0 Re Fp dir w % 3 ≠ 0))).Nodup :=
    List.Pairwise.filter _ (nodup_allMasks145 Fp.length)
  have hsub : ∀ w ∈ (allMasks Fp.length).filter (fun w => decide (w ≠ zerosM145 Fp.length ∧
      coef37 sign r x0 Re Fp dir w % 3 ≠ 0)), w ∈ Re.map (form37 Fp dir) := by
    intro w hw
    rw [List.mem_filter] at hw
    have h2 := hw.2
    simp only [decide_eq_true_eq] at h2
    obtain ⟨hne, hc⟩ := h2
    unfold coef37 at hc
    rw [ite_eq_right hne, Int.zero_add] at hc
    cases hf : Re.filter (fun i => form37 Fp dir i == w) with
    | nil =>
      rw [hf] at hc
      simp at hc
    | cons a rest =>
      have ha : a ∈ Re.filter (fun i => form37 Fp dir i == w) := by
        rw [hf]
        exact List.mem_cons_self
      rw [List.mem_filter] at ha
      exact List.mem_map.mpr ⟨a, ha.1, by simpa using ha.2⟩
  have h := nodup_length_le_gen145 _ _ hnd hsub
  simpa using h
