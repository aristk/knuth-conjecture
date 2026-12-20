import KnuthConjecture.Network.Matrix

set_option autoImplicit false

/-!
# Counting positions by name

A list of positions may repeat names. The list of names used to
count them has no repetitions. The identities also apply to short
equations and to output ports treated as additional row positions.
-/

namespace KnuthMatrix

variable {U V P : List Nat} {q : Nat}

theorem count_once (hd : U.Nodup) (hq : q ∈ U) : U.count q = 1 := by
  rw [(List.perm_cons_erase hq).count_eq, List.count_cons_self,
      List.count_eq_zero.mpr hd.not_mem_erase]

#print axioms count_once

theorem sum_pos_at {α : Type} {L : List α} {x : α} (f : α → Nat) (hx : x ∈ L) :
    f x ≤ (L.map f).sum := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with e | hx
    · rw [e]; omega
    · have := ih hx; omega

#print axioms sum_pos_at

theorem sum_le_of_mem {α : Type} {L : List α} {f g : α → Nat}
    (h : ∀ i ∈ L, f i ≤ g i) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

#print axioms sum_le_of_mem

theorem count_over_names (hu : U.Nodup) (hs : ∀ i ∈ P, i ∈ U) :
    (U.map (fun i => P.count i)).sum = P.length := by
  induction P with
  | nil =>
    simp only [List.count_nil, List.length_nil]
    induction U with
    | nil => rfl
    | cons a U ih => simpa using ih (List.nodup_cons.mp hu).2 (by simp)
  | cons x P ih =>
    have e : (U.map (fun i => if x == i then 1 else 0)).sum = 1 := by
      have hh := count_once hu (hs x List.mem_cons_self)
      rw [List.count_eq_countP] at hh
      have eq : ∀ a : Nat, (x == a) = (a == x) := fun a => by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
      simp only [eq]
      rw [← countP_eq_sum_ite145, hh]
    simp only [List.count_cons, List.length_cons]
    rw [sum_map_add_nat145, ih (fun i hi => hs i (List.mem_cons_of_mem _ hi)), e]

#print axioms count_over_names

theorem count_rows (R : Rows) (i : Nat) :
    R.flatten.count i = (R.map (fun r => r.count i)).sum := by
  induction R with
  | nil => rfl
  | cons r R ih => simp only [List.flatten_cons, List.count_append, List.map_cons,
      List.sum_cons, ih]

#print axioms count_rows

theorem count_unit (r : Row) (i : Nat) :
    parityOver r (unitDir i) = decide (r.count i % 2 = 1) := by
  rw [parityOver_filter145, List.count_eq_countP, List.countP_eq_length_filter]
  have hf : unitDir i = fun j => j == i := by
    funext j
    rw [Bool.eq_iff_iff]
    simp [unitDir]
  rw [hf]

#print axioms count_unit

theorem Isolates.odd {Y : List Nat} {I : Rows} (hi : Isolates Y I q) {i : Nat}
    (hm : i ∈ Y) : I.flatten.count i % 2 = 1 ↔ q = i := by
  have he := hi _ (support_unit hm)
  rw [count_unit, unitDir] at he
  exact decide_eq_decide.mp he

#print axioms Isolates.odd

theorem Isolates.mem {Y : List Nat} {I : Rows} (hi : Isolates Y I q)
    (hq : q ∈ Y) : q ∈ I.flatten := by
  have h := (hi.odd hq).mpr rfl
  exact List.count_pos_iff.mp (by omega)

#print axioms Isolates.mem

theorem Isolates.two {Y : List Nat} {I : Rows} (hi : Isolates Y I q) {i : Nat}
    (hm : i ∈ Y) (hp : i ∈ I.flatten) (hne : q ≠ i) : 2 ≤ I.flatten.count i := by
  have he := mt (hi.odd hm).mp hne
  have := List.count_pos_iff.mpr hp
  omega

#print axioms Isolates.two

theorem Detect.mem {Y : List Nat} {R : Rows} (h : Detect Y R)
    (hq : q ∈ Y) : q ∈ R.flatten := by
  apply Classical.byContradiction
  intro hn
  have hh := h _ (support_unit hq)
    (fun r hr => parityOver_unitDir_not_mem r q (fun hq' => hn
      (List.mem_flatten.mpr ⟨r, hr, hq'⟩))) q
  simp [unitDir] at hh

#print axioms Detect.mem

/-- Total uses beyond the baseline d, one for primaries and gates,
two for auxiliary names. -/
def excess (P U : List Nat) (d : Nat) : Nat := (U.map (fun i => P.count i - d)).sum

theorem excess_count (P U : List Nat) (d : Nat) (h : ∀ i ∈ U, d ≤ P.count i) :
    (U.map (fun i => P.count i)).sum = d * U.length + excess P U d := by
  induction U with
  | nil => simp [excess]
  | cons a U ih =>
    have ha := h a List.mem_cons_self
    have hh := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    unfold excess at *
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons,
      Nat.mul_succ, hh]
    omega

#print axioms excess_count

theorem excess_at {d : Nat} (hu : q ∈ U) : P.count q ≤ d + excess P U d := by
  have h : P.count q - d ≤ excess P U d := sum_pos_at (fun i => P.count i - d) hu
  omega

#print axioms excess_at

theorem excess_upper {d k : Nat} (hu : q ∈ U) (hk : excess P U d ≤ k) :
    P.count q ≤ d + k := Nat.le_trans (excess_at hu) (Nat.add_le_add_left hk _)

#print axioms excess_upper

theorem excess_pair {d : Nat} (hnd : U.Nodup) {i j : Nat} (hi : i ∈ U) (hj : j ∈ U)
    (hne : i ≠ j) : P.count i + P.count j ≤ 2 * d + excess P U d := by
  have hh := excess_at (P := P) (d := d)
    ((List.Nodup.mem_erase_iff hnd).mpr ⟨Ne.symm hne, hj⟩)
  unfold excess at *
  rw [sum_map_erase145 _ U i hi]
  omega

#print axioms excess_pair

theorem excess_three {X Y G : List Nat} (hd : (X ++ Y ++ G).Nodup)
    (hcov : ∀ i ∈ P, i ∈ X ++ Y ++ G)
    (hx : ∀ i ∈ X, 1 ≤ P.count i) (hy : ∀ i ∈ Y, 2 ≤ P.count i)
    (hg : ∀ i ∈ G, 1 ≤ P.count i) :
    P.length = X.length + 2 * Y.length + G.length +
      excess P X 1 + excess P Y 2 + excess P G 1 := by
  have he := count_over_names hd hcov
  simp only [List.map_append, List.sum_append, excess_count P X 1 hx, excess_count P Y 2 hy,
    excess_count P G 1 hg] at he
  omega

#print axioms excess_three

end KnuthMatrix
