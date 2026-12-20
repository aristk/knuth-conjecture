import KnuthConjecture.Network.Lin

set_option autoImplicit false

/-!
# Ordering rows for normalization

The measure counts both equations and positions. It is invariant
under row permutations and drops when a repeated pair is removed.
-/

namespace KnuthNet

open KnuthMatrix

def size (R : Rows) : Nat := R.length + R.flatten.length

structure Simplifies (D : Domain) (v : Values) (X Y : List Nat) (R : Rows) (P : List Nat)
    (Z : List Nat) (S : Rows) (Q : List Nat) : Prop where
  lin : Lin X Z S Q
  holds : Holds D v S
  names : ∀ i ∈ Z, i ∈ Y
  route : Routes D v v P Q
  cost_le : cost X Z S Q ≤ cost X Y R P
  size_le : size S ≤ size R

variable {X Y Z W P Q T : List Nat} {R S U : Rows} {a b : Row} {q : Nat}
  {D : Domain} {v : Values}

theorem Simplifies.refl (h : Lin X Y R P) (hv : Holds D v R) :
    Simplifies D v X Y R P Y R P :=
  ⟨h, hv, fun _ hi => hi, Routes.refl _ _ _, Nat.le_refl _, Nat.le_refl _⟩

#print axioms Simplifies.refl

theorem Simplifies.trans (h : Simplifies D v X Y R P Z S Q)
    (k : Simplifies D v X Z S Q W U T) : Simplifies D v X Y R P W U T :=
  ⟨k.lin, k.holds, fun i hi => h.names i (k.names i hi), h.route.trans k.route,
    Nat.le_trans k.cost_le h.cost_le, Nat.le_trans k.size_le h.size_le⟩

#print axioms Simplifies.trans

theorem Simplifies.length (h : Simplifies D v X Y R P Z S Q) (h0 : Lin X Y R P) :
    S.length ≤ R.length := by
  rw [h.lin.square.size]
  exact (h0.square.det.subset h.names).length_le h.lin.square.cols

#print axioms Simplifies.length

theorem Simplifies.perm (h : Simplifies D v X Y R P Z S Q)
    (hp : S.Perm U) : Simplifies D v X Y R P Z U Q := by
  have hc : cost X Z S Q = cost X Z U Q := charge_perm (hp.flatten.append_right Q)
  have he : size S = size U := by unfold size; rw [hp.length_eq, hp.flatten.length_eq]
  exact ⟨⟨h.lin.names, fun i hi => h.lin.rows i (hp.flatten.mem_iff.mpr hi), h.lin.ports,
      h.lin.square.perm hp⟩, h.holds.subset (fun _ => hp.mem_iff.mpr), h.names, h.route,
    hc ▸ h.cost_le, he ▸ h.size_le⟩

#print axioms Simplifies.perm

theorem Simplifies.row (h : Simplifies D v X Y R P Z (a :: S) Q)
    (hp : a.Perm b) : Simplifies D v X Y R P Z (b :: S) Q := by
  have ht : (a :: S).flatten.Perm (b :: S).flatten := hp.append_right _
  have hc : cost X Z (a :: S) Q = cost X Z (b :: S) Q := charge_perm (ht.append_right Q)
  have he : size (a :: S) = size (b :: S) := by unfold size; rw [ht.length_eq]; rfl
  exact ⟨⟨h.lin.names, fun i hi => h.lin.rows i (ht.mem_iff.mpr hi), h.lin.ports,
      h.lin.square.perm_row hp⟩, h.holds.perm_row hp, h.names, h.route,
    hc ▸ h.cost_le, he ▸ h.size_le⟩

#print axioms Simplifies.row

theorem Simplifies.front (h : Simplifies D v X Y R P Z S Q)
    (ha : a ∈ S) (hp : a.Perm b) : Simplifies D v X Y R P Z (b :: S.erase a) Q :=
  (h.perm (List.perm_cons_erase ha)).row hp

#print axioms Simplifies.front

theorem Simplifies.cancel (h : Simplifies D v X Y R P Z ((q :: q :: a) :: U) Q) :
    Simplifies D v X Y R P Z (a :: U) Q ∧ size (a :: U) < size R := by
  have hlt : size (a :: U) < size ((q :: q :: a) :: U) := by simp [size]; omega
  have hc : cost X Z (a :: U) Q ≤ cost X Z ((q :: q :: a) :: U) Q := by
    apply charge_mono
    intro i _
    simp only [List.flatten_cons, List.cons_append, List.count_cons]
    omega
  have hh : Lin X Z (a :: U) Q := by
    refine ⟨h.lin.names, ?_, h.lin.ports, h.lin.square.cancel⟩
    intro i hi
    apply h.lin.rows
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)
  have hs := Nat.lt_of_lt_of_le hlt h.size_le
  exact ⟨⟨hh, h.holds.cancel, h.names, h.route, Nat.le_trans hc h.cost_le, Nat.le_of_lt hs⟩, hs⟩

#print axioms Simplifies.cancel

theorem short_case (h : Square Y (a :: S)) (hd : a.Nodup) (hw : a.length < 3) :
    (∃ i ∈ Y, a = [i]) ∨ ∃ i ∈ Y, ∃ j, i ≠ j ∧ a.Perm [i, j] := by
  obtain ⟨i, hi, hm, _⟩ := h.pick
  have ep := List.perm_cons_erase hm
  rw [ep.length_eq, List.length_cons] at hw
  cases e : a.erase i with
  | nil =>
    rw [e] at ep
    exact Or.inl ⟨i, hi, by simpa using ep⟩
  | cons j l =>
    rw [e, List.length_cons] at hw
    have hl := List.length_eq_zero_iff.mp (show l.length = 0 by omega)
    rw [e, hl] at ep
    have hn := (List.nodup_cons.mp (ep.nodup_iff.mp hd)).1
    exact Or.inr ⟨i, hi, j, by simpa using hn, ep⟩

#print axioms short_case

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {X Y P : List Nat} {R : Rows} {q p : Nat}

private theorem name_after_erase {i : Nat} (hi : i ∈ X ++ Y) (hne : i ≠ q) :
    i ∈ X ++ Y.erase q := by
  rcases List.mem_append.mp hi with hi | hi
  · exact List.mem_append_left _ hi
  exact List.mem_append_right _ ((List.mem_erase_of_ne hne).mpr hi)

#print axioms name_after_erase

private theorem Lin.after_erase (h : Lin X Y R P) {S : Rows} {Q : List Nat}
    (hs : Square (Y.erase q) S) (hc : ∀ i ∈ S.flatten ++ Q, i ∈ X ++ Y.erase q) :
    Lin X (Y.erase q) S Q :=
  ⟨List.nodup_append.mpr ⟨h.inputs, hs.cols, fun _ hi _ hj =>
      h.sep hi (List.mem_of_mem_erase hj)⟩,
    fun i hi => hc i (List.mem_append_left _ hi),
    fun i hi => hc i (List.mem_append_right _ hi), hs⟩

#print axioms Lin.after_erase

theorem Lin.short_one (h : Lin X Y ([q] :: R) P) (hq : q ∈ Y) :
    Lin X (Y.erase q) (R.map (fun r => r.filter (fun i => i != q))) (P.filter (fun i => i != q)) ∧
    cost X (Y.erase q) (R.map (fun r => r.filter (fun i => i != q))) (P.filter (fun i => i != q)) ≤
      cost X Y ([q] :: R) P := by
  constructor
  · apply h.after_erase (h.square.short_one hq)
    rw [flat_filter_names, ← List.filter_append]
    intro i hi
    obtain ⟨hm, hn⟩ := List.mem_filter.mp hi
    exact name_after_erase (h.cover i (List.mem_cons_of_mem q hm)) (by simpa using hn)
  unfold cost
  rw [flat_filter_names, ← List.filter_append, charge_erase hq]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  apply charge_mono
  intro i _
  refine Nat.le_trans (count_filter_le _ _ _) ?_
  simp only [List.flatten_cons, List.cons_append, List.nil_append, List.count_cons]
  omega

#print axioms Lin.short_one

theorem Lin.short_two (h : Lin X Y ([q,p] :: R) P) (hq : q ∈ Y) (hp : q ≠ p) :
    Lin X (Y.erase q) (R.map (fun r => r.map (fun i => if i = q then p else i)))
      (P.map (fun i => if i = q then p else i)) ∧
    cost X (Y.erase q) (R.map (fun r => r.map (fun i => if i = q then p else i)))
      (P.map (fun i => if i = q then p else i)) ≤ cost X Y ([q,p] :: R) P := by
  have hp' : p ∈ X ++ Y.erase q := name_after_erase (h.rows p (by simp)) (Ne.symm hp)
  have hq' : q ∉ X ++ Y.erase q := fun hm =>
    (List.mem_append.mp hm).elim (h.out hq) h.square.cols.not_mem_erase
  have hs : Lin X (Y.erase q) (R.map (fun r => r.map (fun i => if i = q then p else i)))
      (P.map (fun i => if i = q then p else i)) := by
    apply h.after_erase (h.square.short_two hq hp)
    rw [flat_map_names, ← List.map_append]
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    split
    · exact hp'
    · rename_i hn
      exact name_after_erase (h.cover j (List.mem_cons_of_mem q (List.mem_cons_of_mem p hj))) hn
  refine ⟨hs, ?_⟩
  unfold cost
  rw [flat_map_names, ← List.map_append, charge_erase hq]
  exact charge_merge hs.names hq' hp'

#print axioms Lin.short_two

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {X Y P : List Nat} {R : Rows} {a b : Row} {q : Nat}

/-- Deleting positions and an unused name cannot raise the charge. -/
private theorem Lin.erase_sublist {S : Rows} (h : Lin X Y R P) (hq : q ∈ Y)
    (hs : Square (Y.erase q) S) (sub : S.flatten.Sublist R.flatten)
    (hr : q ∉ S.flatten) (hp : q ∉ P) :
    Lin X (Y.erase q) S P ∧ cost X (Y.erase q) S P ≤ cost X Y R P := by
  have keep {i : Nat} (hi : i ∈ X ++ Y) (hne : i ≠ q) : i ∈ X ++ Y.erase q := by
    rw [List.mem_append, List.mem_erase_of_ne hne]
    exact List.mem_append.mp hi
  refine ⟨⟨h.names.sublist (List.erase_sublist.append_left X), ?_, ?_, hs⟩, ?_⟩
  · intro i hi
    exact keep (h.rows i (sub.subset hi)) (fun e => hr (e ▸ hi))
  · intro i hi
    exact keep (h.ports i hi) (fun e => hp (e ▸ hi))
  · unfold cost
    rw [charge_erase hq]
    exact Nat.le_trans (charge_mono (fun i _ => (sub.append_right P).count_le i))
      (Nat.le_add_right _ _)

#print axioms Lin.erase_sublist

theorem Lin.drop_private (h : Lin X Y (a :: R) P) (hq : q ∈ Y)
    (hr : q ∉ R.flatten) (hp : q ∉ P) :
    Lin X (Y.erase q) R P ∧ cost X (Y.erase q) R P ≤ cost X Y (a :: R) P := by
  refine h.erase_sublist hq (h.square.drop_private hq hr) ?_ hr hp
  rw [List.flatten_cons]
  exact List.sublist_append_right _ _

#print axioms Lin.drop_private

theorem Lin.glue (h : Lin X Y ((q :: a) :: (q :: b) :: R) P) (hq : q ∈ Y)
    (ha : q ∉ a) (hb : q ∉ b) (hr : q ∉ R.flatten) (hp : q ∉ P) :
    Lin X (Y.erase q) ((a ++ b) :: R) P ∧
      cost X (Y.erase q) ((a ++ b) :: R) P ≤ cost X Y ((q :: a) :: (q :: b) :: R) P := by
  refine h.erase_sublist hq (h.square.glue hq ha hb hr) ?_ ?_ hp
  · simp only [List.flatten_cons, List.cons_append, List.append_assoc]
    exact (((List.Sublist.refl (b ++ R.flatten)).cons q).append_left a).cons q
  · simp [ha, hb, hr]

#print axioms Lin.glue

end KnuthNet
