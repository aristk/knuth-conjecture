import KnuthConjecture.Small.L4GraphReducedMinimal

set_option autoImplicit false
namespace L4MODGraphProfile
open L4ActualGraphCounts
open L4GraphReducedMinimal

def bits4
    (b0 b1 b2 b3 : Bool) : Nat → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | _ => false

theorem essential_of_update_change
    (f : (Nat → Bool) → Bool)
    (i : Nat)
    (x : Nat → Bool)
    (b : Bool)
    (hchange : f x ≠ f (upd x i b)) :
    ∃ y z : Nat → Bool,
      (∀ k, k ≠ i → y k = z k) ∧
      f y ≠ f z := by
  refine ⟨x, upd x i b, ?_, hchange⟩
  intro k hk
  simp [upd, hk]

theorem MOD3_4_essential
    (r i : Nat)
    (hr : r < 3)
    (hi : i < 4) :
    ∃ x y : Nat → Bool,
      (∀ k, k ≠ i → x k = y k) ∧
      MOD 3 r 4 x ≠ MOD 3 r 4 y := by
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hr' with rfl | rfl | rfl <;> rcases hi' with rfl | rfl | rfl | rfl
  · exact essential_of_update_change (MOD 3 0 4) 0
      (bits4 false false false false) true (by decide)
  · exact essential_of_update_change (MOD 3 0 4) 1
      (bits4 false false false false) true (by decide)
  · exact essential_of_update_change (MOD 3 0 4) 2
      (bits4 false false false false) true (by decide)
  · exact essential_of_update_change (MOD 3 0 4) 3
      (bits4 false false false false) true (by decide)
  · exact essential_of_update_change (MOD 3 1 4) 0
      (bits4 false true false false) true (by decide)
  · exact essential_of_update_change (MOD 3 1 4) 1
      (bits4 true false false false) true (by decide)
  · exact essential_of_update_change (MOD 3 1 4) 2
      (bits4 true false false false) true (by decide)
  · exact essential_of_update_change (MOD 3 1 4) 3
      (bits4 true false false false) true (by decide)
  · exact essential_of_update_change (MOD 3 2 4) 0
      (bits4 false true true false) true (by decide)
  · exact essential_of_update_change (MOD 3 2 4) 1
      (bits4 true false true false) true (by decide)
  · exact essential_of_update_change (MOD 3 2 4) 2
      (bits4 true true false false) true (by decide)
  · exact essential_of_update_change (MOD 3 2 4) 3
      (bits4 true true false false) true (by decide)

theorem not_const_of_essential4
    (f : (Nat → Bool) → Bool)
    (hessential :
      ∀ i, i < 4 →
        ∃ x y : Nat → Bool,
          (∀ k, k ≠ i → x k = y k) ∧
          f x ≠ f y) :
    ∀ b : Bool, ∃ x : Nat → Bool, f x ≠ b := by
  intro b
  obtain ⟨x, y, _hagree, hdiff⟩ :=
    hessential 0 (by omega)
  by_cases hx : f x = b
  · refine ⟨y, ?_⟩
    intro hy
    apply hdiff
    exact hx.trans hy.symm
  · exact ⟨x, hx⟩

theorem not_proj_of_essential4
    (f : (Nat → Bool) → Bool)
    (hessential :
      ∀ i, i < 4 →
        ∃ x y : Nat → Bool,
          (∀ k, k ≠ i → x k = y k) ∧
          f x ≠ f y) :
    ∀ i : Nat, ∀ s : Bool,
      ∃ x : Nat → Bool, f x ≠ xor (x i) s := by
  intro i s
  let j : Nat := if i = 0 then 1 else 0
  have hj : j < 4 := by
    dsimp [j]
    split <;> omega
  have hij : i ≠ j := by
    dsimp [j]
    split <;> omega
  obtain ⟨x, y, hagree, hdiff⟩ :=
    hessential j hj
  have hxy : x i = y i :=
    hagree i hij
  by_cases hx : f x = xor (x i) s
  · refine ⟨y, ?_⟩
    intro hy
    apply hdiff
    calc
      f x = xor (x i) s := hx
      _ = xor (y i) s := by rw [hxy]
      _ = f y := hy.symm
  · exact ⟨x, hx⟩

theorem MOD3_4_ignores_above
    (r i : Nat)
    (hi : 4 ≤ i)
    (x : Nat → Bool)
    (b : Bool) :
    MOD 3 r 4 (upd x i b) =
      MOD 3 r 4 x := by
  unfold MOD
  rw [popcountBelow_upd_ge 4 i hi b x]

theorem MOD3_4_graphTargetProfile
    (r : Nat)
    (hr : r < 3) :
    GraphTargetProfile 4 (MOD 3 r 4) := by
  have hessential :
      ∀ i, i < 4 →
        ∃ x y : Nat → Bool,
          (∀ k, k ≠ i → x k = y k) ∧
          MOD 3 r 4 x ≠ MOD 3 r 4 y :=
    fun i hi => MOD3_4_essential r i hr hi
  exact
    { not_const :=
        not_const_of_essential4
          (MOD 3 r 4) hessential
      not_proj :=
        not_proj_of_essential4
          (MOD 3 r 4) hessential
      essential := hessential
      ignores_above := by
        intro i hi x b
        exact MOD3_4_ignores_above r i hi x b }

theorem graphReduced_of_lengthMinimal_MOD3_4
    (r : Nat)
    (hr : r < 3)
    (c : Circuit)
    (hmin :
      LengthMinimalFor (MOD 3 r 4) c) :
    GraphReduced 4 c := by
  exact
    graphReduced_of_lengthMinimal
      hmin
      (MOD3_4_graphTargetProfile r hr)

theorem actual_g4_size_lower_bound_of_lengthMinimal_MOD3_4
    (r : Nat)
    (hr : r < 3)
    (c : Circuit)
    (hmin :
      LengthMinimalFor (MOD 3 r 4) c)
    (hq :
      L4Parity.d1 c ≤ L4Parity.BX c + 1) :
    6 ≤ c.length := by
  exact
    actual_g4_size_lower_bound_four
      c
      hmin.wf
      (graphReduced_of_lengthMinimal_MOD3_4
        r hr c hmin)
      hq

end L4MODGraphProfile
