import KnuthConjecture.Network.Move

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {X Y P : List Nat} {R : Rows} {D : Domain} {v : Values}

/-- A name with fewer than two occurrences has one row and no output port.
    Dropping that row removes at least two positions, so the original
    position count still pays for the surviving system. -/
theorem Lin.retire (h : Lin X Y R P) (hv : Holds D v R) (hw : ∀ a ∈ R, 2 ≤ a.length) :
    ∃ Z S, Move D v X Y R P X Z S P ∧ Solvent Z S P ∧ (∀ a ∈ S, 2 ≤ a.length) ∧
      cost X Z S P + 2 * R.length ≤ X.length + R.flatten.length + P.length := by
  generalize hn : R.length = n
  induction n using Nat.strongRecOn generalizing Y R
  rename_i n ih
  subst n
  by_cases hs : Solvent Y R P
  · exact ⟨Y, R, Move.refl h hv, hs, hw, Nat.le_of_eq (h.formula hs)⟩
  obtain ⟨i, hi, hl⟩ : ∃ i ∈ Y, (R.flatten ++ P).count i < 2 := by
    apply Classical.byContradiction
    intro hn
    exact hs (fun i hi => Nat.le_of_not_gt (fun ht => hn ⟨i, hi, ht⟩))
  rw [List.count_append] at hl
  have hpos := List.count_pos_iff.mpr (h.square.det.mem hi)
  obtain ⟨a, S, _, hp, _, _, hr⟩ := places_one (q := i) (R := R) (by omega)
  have ht := (Simplifies.refl h hv).perm hp
  have hlin := (ht.lin.drop_private hi hr (List.count_eq_zero.mp (by omega))).1
  have hm : Move D v X Y R P X (Y.erase i) S P :=
    ⟨hlin, ht.holds.subset (fun _ hj => List.mem_cons_of_mem _ hj),
      fun _ hj => hj, fun _ hj => List.mem_of_mem_erase hj, ht.route⟩
  have hwide : ∀ b ∈ S, 2 ≤ b.length := fun b hb =>
    hw b (hp.mem_iff.mpr (List.mem_cons_of_mem _ hb))
  have hlt : S.length < R.length := by rw [hp.length_eq, List.length_cons]; omega
  obtain ⟨Z, T, hm', hs', hw', hc⟩ := ih S.length hlt hlin hm.holds hwide rfl
  refine ⟨Z, T, hm.trans hm', hs', hw', ?_⟩
  have ha := hw a (hp.mem_iff.mpr List.mem_cons_self)
  rw [hp.length_eq, hp.flatten.length_eq, List.length_cons, List.flatten_cons, List.length_append]
  omega

#print axioms Lin.retire

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {X Y P : List Nat} {R I J : Rows} {q p : Nat}

/-- Clear q and move p from the inputs to the unknowns. -/
theorem Lin.swap (h : Lin X Y R P) (hq : q ∈ Y) (hp : p ∈ X)
    (hi : Isolates Y I q) (hr : R.Perm (I ++ J))
    (hu : parityOver I.flatten (unitDir p) = true) :
    Lin (X.erase p) (p :: Y.erase q) (R.map (fun r => r.filter (fun i => i != q)))
      (P.filter (fun i => i != q)) := by
  have pe : (X ++ Y.erase q).Perm (X.erase p ++ p :: Y.erase q) :=
    ((List.perm_cons_erase hp).append_right _).trans List.perm_middle.symm
  have keep {i : Nat} (hm : i ∈ X ++ Y) (hne : (i != q) = true) :
      i ∈ X.erase p ++ p :: Y.erase q := by
    apply pe.mem_iff.mp
    rw [List.mem_append, List.mem_erase_of_ne (by simpa using hne : i ≠ q)]
    exact List.mem_append.mp hm
  refine ⟨pe.nodup_iff.mp (h.names.sublist (List.erase_sublist.append_left X)), ?_, ?_,
    h.square.swap_clear hq (h.avoid hp) hi hr hu⟩
  · rw [flat_filter_names]
    intro i hm
    obtain ⟨hm, hk⟩ := List.mem_filter.mp hm
    exact keep (h.rows i hm) hk
  · intro i hm
    obtain ⟨hm, hk⟩ := List.mem_filter.mp hm
    exact keep (h.ports i hm) hk

#print axioms Lin.swap

/-- A row has no repeated names, so clearing one name removes at most one position. -/
theorem Normal.filtered_wide (hn : Normal Y R P) (q : Nat) :
    ∀ a ∈ R.map (fun r => r.filter (fun i => i != q)), 2 ≤ a.length := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  have hw := hn.wide r hr
  rw [← (hn.distinct r hr).erase_eq_filter q, List.length_erase]
  split <;> omega

#print axioms Normal.filtered_wide

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {X Y P : List Nat} {R I J : Rows} {q p : Nat} {D : Domain} {v : Values}

theorem filtered_count (L : List Nat) (q : Nat) :
    (L.filter (fun i => i != q)).length + L.count q = L.length := by
  have he := (List.filter_append_perm (fun i => i == q) L).length_eq
  rw [List.length_append] at he
  rw [Nat.add_comm, List.count_eq_countP, List.countP_eq_length_filter]
  exact he

#print axioms filtered_count

/-- An input is converted into an unknown after an auxiliary is fixed.
    The input charge and every occurrence of the auxiliary are saved.
    Any separate surcharge for the input may also be removed. -/
theorem Lin.swap_cost (h : Lin X Y R P) (hn : Normal Y R P) (hv : Holds D v R)
    (hq : q ∈ Y) (hp : p ∈ X) (hi : Isolates Y I q) (hr : R.Perm (I ++ J))
    (hu : parityOver I.flatten (unitDir p) = true) (hf : Fixed D (wire v q)) :
    ∃ Z S Q, Lin (X.erase p) Z S Q ∧ Holds D v S ∧ Routes D v v P Q ∧
      (∀ i ∈ Z, i ∈ p :: Y.erase q) ∧
      cost (X.erase p) Z S Q + 1 + (R.flatten ++ P).count q ≤ cost X Y R P := by
  have hl := h.swap hq hp hi hr hu
  obtain ⟨Z, S, hm, _, _, hc⟩ := hl.retire (hv.fix hf) (hn.filtered_wide q)
  refine ⟨Z, S, _, hm.lin, hm.holds, Routes.fix hf P, hm.names, ?_⟩
  have ha := h.formula hn.paid
  have hb := filtered_count (R.flatten ++ P) q
  rw [List.filter_append, List.length_append, List.length_append] at hb
  rw [List.length_map, List.length_erase_of_mem hp, flat_filter_names] at hc
  have := List.length_pos_of_mem hp
  omega

#print axioms Lin.swap_cost

end KnuthNet
