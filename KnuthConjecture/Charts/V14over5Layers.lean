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
