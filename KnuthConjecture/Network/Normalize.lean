import KnuthConjecture.Network.Simplify

set_option autoImplicit false

/-!
# Termination and correctness of linear normalization

The measure is independent of port order and of the choice of
phases. A minimum below the starting system exists by induction.
The four strict reductions force the local normal form.
-/

namespace KnuthNet

open KnuthMatrix

def Minimal (D : Domain) (v : Values) (X Y : List Nat) (R : Rows) (P : List Nat) : Prop :=
  ∀ Z S Q, Simplifies D v X Y R P Z S Q → size R ≤ size S

variable {X Y P : List Nat} {R S : Rows} {q p : Nat} {D : Domain} {v : Values}

theorem Lin.minimal (h : Lin X Y R P) (hv : Holds D v R) :
    ∃ Z S Q, Simplifies D v X Y R P Z S Q ∧ Minimal D v X Z S Q := by
  induction n : size R using Nat.strongRecOn generalizing Y R P with
  | ind n ih =>
    by_cases hm : Minimal D v X Y R P
    · exact ⟨Y, R, P, Simplifies.refl h hv, hm⟩
    obtain ⟨Z, S, Q, hs, hl⟩ :
        ∃ Z S Q, Simplifies D v X Y R P Z S Q ∧ size S < size R := by
      apply Classical.byContradiction
      intro hn
      exact hm (fun Z S Q hh => Nat.le_of_not_gt (fun hl => hn ⟨Z, S, Q, hh, hl⟩))
    obtain ⟨W, T, L, ht, hm'⟩ := ih (size S) (by omega) hs.lin hs.holds rfl
    exact ⟨W, T, L, hs.trans ht, hm'⟩

#print axioms Lin.minimal

theorem Minimal.distinct (hm : Minimal D v X Y R P) (h : Lin X Y R P) (hv : Holds D v R) :
    ∀ a ∈ R, a.Nodup := by
  intro a ha
  apply Classical.byContradiction
  intro hn
  obtain ⟨i, b, he⟩ := places_dup hn
  obtain ⟨hs, hl⟩ := ((Simplifies.refl h hv).front ha he).cancel
  exact Nat.not_lt_of_ge (hm _ _ _ hs) hl

#print axioms Minimal.distinct

theorem Minimal.no_one (hm : Minimal D v X Y R P)
    (h : Simplifies D v X Y R P Y ([q] :: S) P) (hq : q ∈ Y) : False := by
  obtain ⟨hl, hc⟩ := h.lin.short_one hq
  have ht := h.holds.single
  have hr := h.holds.subset (S := S) (fun _ hi => List.mem_cons_of_mem _ hi)
  have he : Holds D v (S.map (fun r => r.filter (fun i => i != q))) := by
    apply hr.trim
    intro i _ hi
    have := show i = q by simpa using hi
    exact this.symm ▸ ht
  have hp : Routes D v v P (P.filter (fun i => i != q)) := by
    apply Routes.filter
    intro i _ hi
    have := show i = q by simpa using hi
    exact this.symm ▸ ht
  have hs : size (S.map (fun r => r.filter (fun i => i != q))) < size ([q] :: S) := by
    unfold size
    rw [List.length_map, flat_filter_names]
    have := List.length_filter_le (fun i => i != q) S.flatten
    simp only [List.flatten_cons, List.length_cons, List.length_append, List.length_nil]
    omega
  have hh := Nat.lt_of_lt_of_le hs h.size_le
  exact Nat.not_lt_of_ge (hm _ _ _ ⟨hl, he, fun _ hi => List.mem_of_mem_erase hi,
    h.route.trans hp, Nat.le_trans hc h.cost_le, Nat.le_of_lt hh⟩) hh

#print axioms Minimal.no_one

theorem Minimal.no_two (hm : Minimal D v X Y R P)
    (h : Simplifies D v X Y R P Y ([q,p] :: S) P) (hq : q ∈ Y) (hp : q ≠ p) : False := by
  obtain ⟨hl, hc⟩ := h.lin.short_two hq hp
  let f := fun i : Nat => if i = q then p else i
  have ha (i : Nat) : Same D (wire v i) (wire v (f i)) := by
    unfold f
    split
    · rename_i e; subst i; exact h.holds.pair
    · exact Same.refl _ _
  have hr := h.holds.subset (S := S) (fun _ hi => List.mem_cons_of_mem _ hi)
  have he := hr.rename (f := f) (fun i _ => (ha i).symm)
  have ht := Routes.map (P := P) (f := f) (fun i _ => ha i)
  have hs : size (S.map (fun r => r.map f)) < size ([q,p] :: S) := by
    unfold size
    rw [List.length_map, flat_map_names, List.length_map]
    simp
    omega
  have hh := Nat.lt_of_lt_of_le hs h.size_le
  exact Nat.not_lt_of_ge (hm _ _ _ ⟨hl, he, fun _ hi => List.mem_of_mem_erase hi,
    h.route.trans ht, Nat.le_trans hc h.cost_le, Nat.le_of_lt hh⟩) hh

#print axioms Minimal.no_two

theorem Minimal.wide (hm : Minimal D v X Y R P) (h : Lin X Y R P) (hv : Holds D v R) :
    ∀ a ∈ R, 3 ≤ a.length := by
  intro a ha
  have hs := (Simplifies.refl h hv).perm (List.perm_cons_erase ha)
  apply Nat.le_of_not_gt
  intro hw
  rcases short_case hs.lin.square (hm.distinct h hv a ha) hw with
    ⟨i, hi, rfl⟩ | ⟨i, hi, j, hn, he⟩
  · exact hm.no_one hs hi
  exact hm.no_two (hs.row he) hi hn

#print axioms Minimal.wide

theorem Minimal.paid (hm : Minimal D v X Y R P) (h : Lin X Y R P) (hv : Holds D v R) :
    Solvent Y R P := by
  intro i hi
  apply Nat.le_of_not_gt
  intro hl
  have he := List.count_pos_iff.mpr (h.square.det.mem hi)
  rw [List.count_append] at hl
  obtain ⟨a, S, b, hp, _, _, hr⟩ := places_one (q := i) (R := R) (by omega)
  have ht := (Simplifies.refl h hv).perm hp
  obtain ⟨hl', hc⟩ := ht.lin.drop_private hi hr (List.count_eq_zero.mp (by omega))
  have hs : size S < size (a :: S) := by simp [size]; omega
  have hh := Nat.lt_of_lt_of_le hs ht.size_le
  exact Nat.not_lt_of_ge (hm _ _ _ ⟨hl', ht.holds.subset (fun _ hj =>
    List.mem_cons_of_mem _ hj), fun _ hj => List.mem_of_mem_erase hj, ht.route,
    Nat.le_trans hc ht.cost_le, Nat.le_of_lt hh⟩) hh

#print axioms Minimal.paid

theorem Minimal.branch (hm : Minimal D v X Y R P) (h : Lin X Y R P) (hv : Holds D v R) :
    ∀ i ∈ Y, 2 ≤ R.flatten.count i → 3 ≤ (R.flatten ++ P).count i := by
  intro i hi hi2
  apply Nat.le_of_not_gt
  intro hl
  rw [List.count_append] at hl
  obtain ⟨r, s, S, a, b, hp, e, f, ha, hb, hr⟩ :=
    places_two (q := i) (by omega) (hm.distinct h hv)
  have hu := ((Simplifies.refl h hv).perm hp).row e
  have ht := ((hu.perm (List.Perm.swap _ _ _)).row f).perm (List.Perm.swap _ _ _)
  obtain ⟨hl', hc⟩ := ht.lin.glue hi ha hb hr (List.count_eq_zero.mp (by omega))
  have hs : size ((a ++ b) :: S) < size ((i :: a) :: (i :: b) :: S) := by
    simp [size]
    omega
  have hh := Nat.lt_of_lt_of_le hs ht.size_le
  exact Nat.not_lt_of_ge (hm _ _ _ ⟨hl', ht.holds.glue, fun _ hj => List.mem_of_mem_erase hj,
    ht.route, Nat.le_trans hc ht.cost_le, Nat.le_of_lt hh⟩) hh

#print axioms Minimal.branch

theorem Lin.normalize (h : Lin X Y R P) (hv : Holds D v R) :
    ∃ Z S Q, Simplifies D v X Y R P Z S Q ∧ Normal Z S Q := by
  obtain ⟨Z, S, Q, hs, hm⟩ := h.minimal hv
  exact ⟨Z, S, Q, hs, hm.distinct hs.lin hs.holds, hm.wide hs.lin hs.holds,
    hm.paid hs.lin hs.holds, hm.branch hs.lin hs.holds⟩

#print axioms Lin.normalize

end KnuthNet
