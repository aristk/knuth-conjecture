import KnuthConjecture.Charts.AffineChartDisperserProof
import KnuthConjecture.Charts.V11over4Exclusions

/-- (C0) An element of the span of a chart's directions that vanishes on every pivot is zero.
    Induction on the pivot list: the head pivot `i` sees only the head direction (the other chart
    directions vanish at `i`, and `dir i i = true`), so the head mask bit is `false`. -/
theorem chart_span_zero_a1 (dir : Nat → Nat → Bool) :
    ∀ (F : List Nat), DirectionChart F dir → ∀ m : List Bool,
      (∀ j ∈ F, spanShift (chartDirs F dir) m j = false) →
      spanShift (chartDirs F dir) m = fun _ => false := by
  intro F
  induction F with
  | nil =>
      intro _ m _
      rfl
  | cons i rest ih =>
      intro hchart m hzero
      have hiF : i ∈ i :: rest := List.mem_cons_self
      have hrest : DirectionChart rest dir := by
        refine ⟨hchart.nodup.tail, ?_⟩
        intro a ha b hb
        exact hchart.coordinate a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb)
      cases m with
      | nil => rfl
      | cons c ms =>
          have htail : spanShift (chartDirs rest dir) ms i = false := by
            apply linearForm_spanShift (coordinateEvaluation_boolLinear i)
            intro z hz
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
            have hki : k ≠ i := by
              intro h
              subst h
              exact (List.nodup_cons.mp hchart.nodup).1 hk
            show dir k i = false
            rw [hchart.coordinate k (List.mem_cons_of_mem i hk) i hiF, unitDir_ne k i hki]
          cases c with
          | true =>
              exfalso
              have h1 : spanShift (chartDirs (i :: rest) dir) (true :: ms) i =
                  xor (dir i i) (spanShift (chartDirs rest dir) ms i) := rfl
              have h2 := hzero i hiF
              rw [h1, htail, hchart.coordinate i hiF i hiF, unitDir_self] at h2
              exact absurd h2 (by decide)
          | false =>
              have h1 : spanShift (chartDirs (i :: rest) dir) (false :: ms) =
                  spanShift (chartDirs rest dir) ms := rfl
              rw [h1]
              apply ih hrest ms
              intro j hj
              have h2 := hzero j (List.mem_cons_of_mem i hj)
              rw [h1] at h2
              exact h2

/-- (U) Two points of a chart coset that agree on every pivot are equal. -/
theorem coset_unique_a1 (F : List Nat) (dir : Nat → Nat → Bool) (hchart : DirectionChart F dir)
    (x0 : Nat → Bool) (y1 y2 : Nat → Bool)
    (h1 : CosetPts x0 (chartDirs F dir) y1) (h2 : CosetPts x0 (chartDirs F dir) y2)
    (hagree : ∀ j ∈ F, y1 j = y2 j) : y1 = y2 := by
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  obtain ⟨m, hm⟩ := spanShift_xor (chartDirs F dir) m1 m2
  have e1 : ∀ j, y1 j = xor (x0 j) (spanShift (chartDirs F dir) m1 j) :=
    fun j => congrFun hm1 j
  have e2 : ∀ j, y2 j = xor (x0 j) (spanShift (chartDirs F dir) m2 j) :=
    fun j => congrFun hm2 j
  have e3 : ∀ j, spanShift (chartDirs F dir) m j =
      xor (spanShift (chartDirs F dir) m1 j) (spanShift (chartDirs F dir) m2 j) :=
    fun j => congrFun hm j
  have hz : spanShift (chartDirs F dir) m = fun _ => false := by
    apply chart_span_zero_a1 dir F hchart m
    intro j hj
    have h4 := hagree j hj
    rw [e1 j, e2 j] at h4
    rw [e3 j]
    revert h4
    generalize spanShift (chartDirs F dir) m1 j = a
    generalize spanShift (chartDirs F dir) m2 j = c
    generalize x0 j = e
    cases a <;> cases c <;> cases e <;> decide
  funext k
  have hk : spanShift (chartDirs F dir) m k = false := congrFun hz k
  rw [e3 k] at hk
  rw [e1 k, e2 k]
  revert hk
  generalize spanShift (chartDirs F dir) m1 k = a
  generalize spanShift (chartDirs F dir) m2 k = c
  generalize x0 k = e
  cases a <;> cases c <;> cases e <;> decide

theorem pivotCoset_supset {ell : (Nat → Bool) → Bool} (hlin : BoolLinearForm ell)
    (F : List Nat) (dir : Nat → Nat → Bool) (hchart : DirectionChart F dir) (p : Nat)
    (hpF : p ∈ F) (hpivot : ell (dir p) = true) (b : Bool) (x0 : Nat → Bool) :
    ∀ y, CosetPts x0 (chartDirs F dir) y → ell y = b →
      CosetPts (pivotBase ell dir p b x0) (chartDirs (F.erase p) (pivotDirection ell dir p)) y := by
  intro y hy hely
  have hchart' : DirectionChart (F.erase p) (pivotDirection ell dir p) :=
    directionChart_pivot F dir hchart p hpF
  have hwnew : CosetPts (pivotBase ell dir p b x0)
      (chartDirs (F.erase p) (pivotDirection ell dir p))
      (chartPoint (F.erase p) (pivotDirection ell dir p) (pivotBase ell dir p b x0) y) :=
    ⟨chartMask (F.erase p) (pivotBase ell dir p b x0) y, rfl⟩
  have hwpiv : ∀ q ∈ F.erase p,
      chartPoint (F.erase p) (pivotDirection ell dir p) (pivotBase ell dir p b x0) y q = y q :=
    fun q hq => chartPoint_coordinate (F.erase p) (pivotDirection ell dir p) hchart'
      (pivotBase ell dir p b x0) y q hq
  have hwhyp : ell (chartPoint (F.erase p) (pivotDirection ell dir p)
      (pivotBase ell dir p b x0) y) = b :=
    pivotCoset_on_hyperplane hlin F dir p hpivot b x0
      (chartMask (F.erase p) (pivotBase ell dir p b x0) y)
  generalize chartPoint (F.erase p) (pivotDirection ell dir p) (pivotBase ell dir p b x0) y = w
    at hwnew hwpiv hwhyp
  have hwold : CosetPts x0 (chartDirs F dir) w := pivotCoset_subset ell F dir p hpF b x0 w hwnew
  have hall : ∀ q ∈ F, q ≠ p → w q = y q := by
    intro q hq hqp
    exact hwpiv q ((List.mem_erase_of_ne hqp).2 hq)
  by_cases hpp : y p = w p
  · have hyw : y = w := by
      apply coset_unique_a1 F dir hchart x0 y w hy hwold
      intro j hj
      by_cases hjp : j = p
      · rw [hjp]
        exact hpp
      · exact (hall j hj hjp).symm
    rw [hyw]
    exact hwnew
  · exfalso
    have hy2 : CosetPts x0 (chartDirs F dir) (xorDir y (dir p)) :=
      coset_xor_span_fl x0 (chartDirs F dir) y (dir p) hy
        (inDirectionSpan_of_mem _ _ (List.mem_map.mpr ⟨p, hpF, rfl⟩))
    have hy2w : xorDir y (dir p) = w := by
      apply coset_unique_a1 F dir hchart x0 _ w hy2 hwold
      intro j hj
      by_cases hjp : j = p
      · rw [hjp]
        show xor (y p) (dir p p) = w p
        rw [hchart.coordinate p hpF p hpF, unitDir_self]
        revert hpp
        generalize y p = a
        generalize w p = c
        cases a <;> cases c <;> decide
      · show xor (y j) (dir p j) = w j
        rw [hchart.coordinate p hpF j hj, unitDir_ne p j (Ne.symm hjp), hall j hj hjp]
        cases y j <;> rfl
    have hell2 : ell (xorDir y (dir p)) = b := by
      rw [hy2w]
      exact hwhyp
    rw [hlin.map_xor, hely, hpivot] at hell2
    revert hell2
    cases b <;> decide

/-- The pivoted coset is exactly the old coset cut by the hyperplane `ell y = b`. -/
theorem pivot_exact_a4 {ell : (Nat → Bool) → Bool} (hlin : BoolLinearForm ell)
    (F : List Nat) (dir : Nat → Nat → Bool) (hchart : DirectionChart F dir) (p : Nat)
    (hpF : p ∈ F) (hpell : ell (dir p) = true) (b : Bool) (x0 : Nat → Bool) (y : Nat → Bool) :
    CosetPts (pivotBase ell dir p b x0) (chartDirs (F.erase p) (pivotDirection ell dir p)) y ↔
      CosetPts x0 (chartDirs F dir) y ∧ ell y = b := by
  constructor
  · intro hy
    refine ⟨pivotCoset_subset ell F dir p hpF b x0 y hy, ?_⟩
    obtain ⟨mask, hmask⟩ := hy
    have h := pivotCoset_on_hyperplane hlin F dir p hpell b x0 mask
    rw [hmask]
    exact h
  · rintro ⟨hy, hell⟩
    exact pivotCoset_supset hlin F dir hchart p hpF hpell b x0 y hy hell
