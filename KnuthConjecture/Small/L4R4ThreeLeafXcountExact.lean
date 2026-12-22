import KnuthConjecture.Small.L4R4ThreeLeafDegreeOneBound

set_option autoImplicit false
namespace L4R4ThreeLeafXcountExact
open L4Canonical
open L4Parity
open L4R4PrimaryTree
open L4R4ThreeLeafEquality
open L4R1Counting

/-- A list's filter-count agrees whether computed directly or via a
    range-indexed `getD`. -/
theorem filter_gen_eq_filter_range
    {α : Type} (d : α) (p : α → Bool) : ∀ (l : List α),
    (l.filter p).length =
      ((List.range l.length).filter (fun k => p (l.getD k d))).length := by
  intro l
  induction l with
  | nil => rfl
  | cons a rest ih =>
      rw [List.filter_cons, List.length_cons, List.range_succ_eq_map,
          List.filter_cons]
      have h0 : ((a :: rest).getD 0 d) = a := rfl
      simp only [h0]
      rw [List.filter_map]
      have hshift :
          (List.filter
              ((fun k => p ((a :: rest).getD k d)) ∘ Nat.succ)
              (List.range rest.length)) =
            (List.filter (fun k => p (rest.getD k d)) (List.range rest.length)) := by
        apply List.filter_congr
        intro k hk
        simp [Function.comp]
      rw [hshift]
      cases p a <;> simp [ih]

theorem Xcount_eq_filter_range : ∀ (c : Circuit),
    Xcount c =
      ((List.range c.length).filter
        (fun k => L4Parity.isXorGateB (c.getD k GATE_DEFAULT))).length := by
  intro c
  exact filter_gen_eq_filter_range GATE_DEFAULT L4Parity.isXorGateB c

/-- A membership witness that fails a predicate strictly shrinks the
    filtered length below the whole list's length. -/
theorem filter_length_lt_of_mem_false
    {α : Type} (q : α → Bool) : ∀ (l : List α) {x : α},
    x ∈ l → q x = false → (l.filter q).length < l.length := by
  intro l
  induction l with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
      intro x hx hqx
      rw [List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp hx with heq | hmem
      · subst heq
        rw [ite_eq_right (by simp [hqx])]
        have hle := List.length_filter_le q rest
        omega
      · cases hqa : q a with
        | false =>
            rw [ite_eq_right (by simp)]
            have := ih hmem hqx
            omega
        | true =>
            rw [ite_eq_left (by simp), List.length_cons]
            have := ih hmem hqx
            omega

theorem canonical40_Xcount_le_three
    (c : Circuit) (hcan : Canonical40 c) :
    Xcount c ≤ 3 := by
  have hA : 3 ≤ Acount c :=
    Acount_ge_of_computes_MOD3 c hcan.1.1 4 0 (by omega) (by decide) hcan.1.2.1
  have hXA : Xcount c + Acount c = c.length := Xcount_Acount_length c
  have hlen6 : c.length = 6 := hcan.1.2.2
  omega

/-- The 3-leaf tree's guaranteed private child is a genuine XOR gate with
    out-degree one, hence not a member of `bxPositions` -- distinct from
    every gate `BX` counts, so it is strictly extra. -/
theorem canonical40_Xcount_ge_BX_add_one_of_three_leaf
    (c : Circuit) (hcan : Canonical40 c)
    (T : SelectedPrimaryParityTree c)
    (hlen : T.leaves.length = 3) :
    BX c + 1 ≤ Xcount c := by
  obtain ⟨k, _hklt, hkC, ⟨a, hfn⟩, hdeg⟩ :=
    three_leaf_private_child_lt_root c hcan T hlen
  have hBXeq :
      bxPositions c =
        ((List.range c.length).filter
          (fun q => L4Parity.isXorGateB (c.getD q GATE_DEFAULT))).filter
          (fun q => decide (2 ≤ gateOutDeg c q)) := by
    unfold bxPositions
    rw [List.filter_filter]
    apply List.filter_congr
    intro q _
    exact Bool.and_comm _ _
  have hkS :
      k ∈ (List.range c.length).filter
        (fun q => L4Parity.isXorGateB (c.getD q GATE_DEFAULT)) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hkC, ?_⟩
    unfold L4Parity.isXorGateB
    rw [hfn]
  have hkfail : decide (2 ≤ gateOutDeg c k) = false := by
    rw [hdeg]; simp
  have hcard :
      (bxPositions c).length <
        ((List.range c.length).filter
          (fun q => L4Parity.isXorGateB (c.getD q GATE_DEFAULT))).length := by
    rw [hBXeq]
    exact filter_length_lt_of_mem_false _ _ hkS hkfail
  rw [bxPositions_length c] at hcard
  rw [← Xcount_eq_filter_range] at hcard
  omega

/-- With a three-leaf tree, `d1 ≤ Xcount ≤ 3` and
    `Acount = 6 - Xcount`. Equality `Xcount = d1` is proved below only when
    `d1 = 3`; at `d1 = 2`, both `Xcount ∈ {2, 3}` remain possible. -/
theorem canonical40_three_leaf_Xcount_bounds
    (c : Circuit) (hcan : Canonical40 c)
    (T : SelectedPrimaryParityTree c)
    (hlen : T.leaves.length = 3) :
    d1 c ≤ Xcount c ∧ Xcount c ≤ 3 ∧ Acount c = 6 - Xcount c := by
  have hge := canonical40_Xcount_ge_BX_add_one_of_three_leaf c hcan T hlen
  have hle := canonical40_Xcount_le_three c hcan
  have heqD1 :=
    L4R4ThreeLeafDegreeOneBound.canonical40_d1_eq_BX_add_one c hcan
  have hXA : Xcount c + Acount c = c.length := Xcount_Acount_length c
  have hlen6 : c.length = 6 := hcan.1.2.2
  refine ⟨by omega, hle, by omega⟩

/-- At `d1 = 3` (equivalently `BX = 2`) the bound above is tight:
    `Xcount c = 3 = d1 c` and `Acount c = 3` exactly. -/
theorem canonical40_three_leaf_d1_three_Xcount_eq
    (c : Circuit) (hcan : Canonical40 c)
    (T : SelectedPrimaryParityTree c)
    (hlen : T.leaves.length = 3)
    (hd1 : d1 c = 3) :
    Xcount c = 3 ∧ Acount c = 3 := by
  obtain ⟨hge, hle, hAc⟩ :=
    canonical40_three_leaf_Xcount_bounds c hcan T hlen
  refine ⟨by omega, by omega⟩

end L4R4ThreeLeafXcountExact
