import KnuthConjecture.Network.Incidence

set_option autoImplicit false

namespace KnuthMatrix

variable {Y P : List Nat} {q p : Nat}

theorem excess_erase (P : List Nat) (d : Nat) (hq : q ∈ Y) :
    excess P Y d = (P.count q - d) + excess P (Y.erase q) d :=
  sum_map_erase145 (fun i => P.count i - d) Y q hq

#print axioms excess_erase

theorem excess_mono {T : List Nat} {d : Nat} (h : ∀ i ∈ Y, P.count i ≤ T.count i) :
    excess P Y d ≤ excess T Y d :=
  sum_le_of_mem (fun i hi => Nat.sub_le_sub_right (h i hi) d)

#print axioms excess_mono

theorem count_merge (h : q ≠ p) (P : List Nat) :
    (P.map (fun i => if i = q then p else i)).count p = P.count p + P.count q := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    by_cases hx : x = q <;> simp [hx, ih, List.count_cons, h] <;> omega

#print axioms count_merge

theorem count_merge_ne {i : Nat} (hi : i ≠ p) (hj : i ≠ q) (P : List Nat) :
    (P.map (fun i => if i = q then p else i)).count i = P.count i := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    by_cases hx : x = q <;> simp [hx, ih, List.count_cons, Ne.symm hi, Ne.symm hj]

#print axioms count_merge_ne

/-- After deleting a two-position row and identifying q with p, the increase
    in excess at p is covered by the former excess at q. -/
theorem excess_merge {d : Nat} (hd : d ≤ 2) (hy : Y.Nodup) (hq : q ∉ Y) (hp : p ∈ Y) :
    excess (P.map (fun i => if i = q then p else i)) Y d ≤
      excess (q :: p :: P) Y d + ((q :: p :: P).count q - 2) := by
  have hqp : q ≠ p := fun e => hq (e.symm ▸ hp)
  have hrest : excess (P.map (fun i => if i = q then p else i)) (Y.erase p) d ≤
      excess (q :: p :: P) (Y.erase p) d := by
    apply excess_mono
    intro i hi
    obtain ⟨hip, hiY⟩ := (List.Nodup.mem_erase_iff hy).mp hi
    have hiq : i ≠ q := fun e => hq (e ▸ hiY)
    rw [count_merge_ne hip hiq]
    simp [Ne.symm hip, Ne.symm hiq]
  rw [excess_erase _ d hp, excess_erase (q :: p :: P) d hp, count_merge hqp]
  simp [hqp, Ne.symm hqp]
  omega

#print axioms excess_merge

end KnuthMatrix

namespace KnuthMatrix

variable {R : Rows} {q : Nat}

/-- Bring the unique occurrence to the first position of the first row. -/
theorem places_one (h : R.flatten.count q = 1) :
    ∃ (r : Row) (S : Rows) (a : Row),
      R.Perm (r :: S) ∧ r.Perm (q :: a) ∧ q ∉ a ∧ q ∉ S.flatten := by
  have hq : q ∈ R.flatten := List.count_pos_iff.mp (by omega)
  obtain ⟨r, hr, hqr⟩ := List.mem_flatten.mp hq
  have hp := List.perm_cons_erase hr
  have ha := List.perm_cons_erase hqr
  rw [hp.flatten.count_eq, List.flatten_cons, List.count_append, ha.count_eq,
    List.count_cons_self] at h
  exact ⟨r, R.erase r, r.erase q, hp, ha, List.count_eq_zero.mp (by omega),
    List.count_eq_zero.mp (by omega)⟩

#print axioms places_one

/-- When every row has distinct entries, two occurrences occupy two rows. -/
theorem places_two (h : R.flatten.count q = 2) (hn : ∀ r ∈ R, r.Nodup) :
    ∃ (r s : Row) (S : Rows) (a b : Row), R.Perm (r :: s :: S) ∧
      r.Perm (q :: a) ∧ s.Perm (q :: b) ∧ q ∉ a ∧ q ∉ b ∧ q ∉ S.flatten := by
  have hq : q ∈ R.flatten := List.count_pos_iff.mp (by omega)
  obtain ⟨r, hr, hqr⟩ := List.mem_flatten.mp hq
  have hp := List.perm_cons_erase hr
  rw [hp.flatten.count_eq, List.flatten_cons, List.count_append, count_once (hn r hr) hqr] at h
  have hrest : (R.erase r).flatten.count q = 1 := by omega
  obtain ⟨s, S, b, hs, hb, hqb, hqS⟩ := places_one hrest
  exact ⟨r, s, S, r.erase q, b, hp.trans (hs.cons r), List.perm_cons_erase hqr,
    hb, (hn r hr).not_mem_erase, hqb, hqS⟩

#print axioms places_two

/-- A row with a repeated name permutes to a cancellable pair followed by the rest. -/
theorem places_dup {r : Row} (h : ¬r.Nodup) : ∃ (q : Nat) (a : Row), r.Perm (q :: q :: a) := by
  induction r with
  | nil => exact (h List.nodup_nil).elim
  | cons i r ih =>
    by_cases hi : i ∈ r
    · exact ⟨i, r.erase i, (List.perm_cons_erase hi).cons i⟩
    obtain ⟨q, a, hp⟩ := ih (fun hr => h (List.nodup_cons.mpr ⟨hi, hr⟩))
    have hm : ([q, q] ++ i :: a).Perm (i :: ([q, q] ++ a)) := List.perm_middle
    exact ⟨q, i :: a, (hp.cons i).trans hm.symm⟩

#print axioms places_dup

end KnuthMatrix
