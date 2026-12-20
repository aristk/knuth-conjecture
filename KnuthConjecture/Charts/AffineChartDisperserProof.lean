import KnuthConjecture.Charts.AffineChartDisperser

/-- The mask which makes the chart pivot coordinates equal `value`. -/
def chartMask (F : List Nat) (x0 value : Nat → Bool) : List Bool :=
  F.map (fun i => xor (x0 i) (value i))

/-- A chart point with prescribed values on every pivot coordinate. -/
def chartPoint (F : List Nat) (dir : Nat → Nat → Bool)
    (x0 value : Nat → Bool) : Nat → Bool :=
  xorDir x0 (spanShift (chartDirs F dir) (chartMask F x0 value))

theorem spanShift_chartMask_coordinate (F : List Nat)
    (dir : Nat → Nat → Bool) (hchart : DirectionChart F dir)
    (x0 value : Nat → Bool) (j : Nat) (hj : j ∈ F) :
    spanShift (chartDirs F dir) (chartMask F x0 value) j =
      xor (x0 j) (value j) := by
  induction F with
  | nil => simp at hj
  | cons i rest ih =>
      have hiF : i ∈ i :: rest := List.mem_cons_self
      have hrest : DirectionChart rest dir := by
        refine ⟨hchart.nodup.tail, ?_⟩
        intro a ha b hb
        exact hchart.coordinate a (List.mem_cons_of_mem i ha) b
          (List.mem_cons_of_mem i hb)
      simp only [chartDirs, chartMask, List.map_cons, spanShift]
      rcases List.mem_cons.mp hj with rfl | hj
      · have hzero : spanShift (rest.map dir)
            (rest.map (fun k => xor (x0 k) (value k))) j = false := by
          let ell : (Nat → Bool) → Bool := fun z => z j
          have hlin : BoolLinearForm ell := coordinateEvaluation_boolLinear j
          apply linearForm_spanShift hlin
          intro z hz
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
          have hki : k ≠ j := by
            intro h
            subst k
            exact (List.nodup_cons.mp hchart.nodup).1 hk
          dsimp [ell]
          rw [hchart.coordinate k (List.mem_cons_of_mem j hk) j hiF,
            unitDir_ne k j hki]
        rw [hzero, hchart.coordinate j hiF j hiF, unitDir_self]
        cases x0 j <;> cases value j <;> rfl
      · have hii : i ≠ j := by
          intro h
          subst j
          exact (List.nodup_cons.mp hchart.nodup).1 hj
        have ih' := ih hrest hj
        unfold chartDirs chartMask at ih'
        rw [hchart.coordinate i hiF j (List.mem_cons_of_mem i hj),
          unitDir_ne i j hii, ih']
        cases x0 i <;> cases value i <;> cases x0 j <;>
          cases value j <;> rfl

theorem chartPoint_coordinate (F : List Nat)
    (dir : Nat → Nat → Bool) (hchart : DirectionChart F dir)
    (x0 value : Nat → Bool) (j : Nat) (hj : j ∈ F) :
    chartPoint F dir x0 value j = value j := by
  unfold chartPoint xorDir
  rw [spanShift_chartMask_coordinate F dir hchart x0 value j hj]
  cases x0 j <;> cases value j <;> rfl
