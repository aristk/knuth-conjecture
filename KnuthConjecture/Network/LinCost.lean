import KnuthConjecture.Network.Lin

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {X Y P : List Nat} {R : Rows} {q p : Nat}

private theorem Lin.erase_names (h : Lin X Y R P) (q : Nat) : (X.erase q ++ Y).Nodup := by
  obtain ⟨hx, hy, hd⟩ := List.nodup_append.mp h.names
  exact List.nodup_append.mpr ⟨hx.erase _, hy, fun i hi => hd i (List.mem_of_mem_erase hi)⟩

#print axioms Lin.erase_names

private theorem mem_erase_input {i : Nat} (hi : i ∈ X ++ Y) (hne : i ≠ q) :
    i ∈ X.erase q ++ Y := by
  rcases List.mem_append.mp hi with hx | hy
  · exact List.mem_append_left _ ((List.mem_erase_of_ne hne).mpr hx)
  · exact List.mem_append_right _ hy

#print axioms mem_erase_input

/-- Fixing an input removes its unit charge and all of its occurrences. -/
theorem Lin.fix_input (h : Lin X Y R P) (hq : q ∈ X) :
    Lin (X.erase q) Y (R.map (fun r => r.filter (fun i => i != q))) (P.filter (fun i => i != q)) ∧
    cost (X.erase q) Y (R.map (fun r => r.filter (fun i => i != q))) (P.filter (fun i => i != q))
      + 1 + (R.flatten ++ P).count q = cost X Y R P := by
  have hx : ∀ i ∈ X.erase q, (i != q) = true := by
    intro i hi
    simpa using ((List.Nodup.mem_erase_iff h.inputs).mp hi).1
  have hy : ∀ i ∈ Y, (i != q) = true := by
    intro i hi
    simpa using Ne.symm (h.sep hq hi)
  have keep {L : List Nat} (hl : ∀ i ∈ L, i ∈ X ++ Y) :
      ∀ i ∈ L.filter (fun j => j != q), i ∈ X.erase q ++ Y := by
    intro i hi
    obtain ⟨hi, hne⟩ := List.mem_filter.mp hi
    exact mem_erase_input (hl i hi) (by simpa using hne)
  refine ⟨⟨h.erase_names q, ?_, keep h.ports, ?_⟩, ?_⟩
  · rw [flat_filter_names]
    exact keep h.rows
  · have he : (fun i => ![q].contains i) = (fun i => i != q) := by
      funext i
      rw [Bool.eq_iff_iff]
      simp [ne_comm]
    rw [← he]
    exact h.square.clear (fun i hi => by simpa using Ne.symm (h.sep hq hi))
  · unfold cost
    rw [flat_filter_names, ← List.filter_append, charge_input hq]
    unfold charge
    rw [excess_filter hx, excess_filter hy]

#print axioms Lin.fix_input

/-- At the two input names the total number of occurrences is unchanged.
All the other names keep their individual counts. -/
private theorem Lin.charge_join_inputs (h : Lin X Y R P) (hq : q ∈ X) (hp : p ∈ X)
    (hne : q ≠ p) (L : List Nat) :
    charge (X.erase q) Y (L.map (fun i => if i = q then p else i)) + 1 = charge X Y L := by
  have hp' : p ∈ X.erase q := (List.mem_erase_of_ne (Ne.symm hne)).mpr hp
  have hc : ∀ i ∈ (X.erase q).erase p ++ Y,
      (L.map (fun j => if j = q then p else j)).count i = L.count i := by
    intro i hi
    rcases List.mem_append.mp hi with hx | hy
    · obtain ⟨hip, hi⟩ := (List.Nodup.mem_erase_iff (h.inputs.erase q)).mp hx
      exact count_merge_ne hip ((List.Nodup.mem_erase_iff h.inputs).mp hi).1 L
    · exact count_merge_ne (Ne.symm (h.sep hp hy)) (Ne.symm (h.sep hq hy)) L
  have he : charge ((X.erase q).erase p) Y (L.map (fun i => if i = q then p else i)) =
      charge ((X.erase q).erase p) Y L :=
    Nat.le_antisymm (charge_mono (fun i hi => Nat.le_of_eq (hc i hi)))
      (charge_mono (fun i hi => Nat.le_of_eq (hc i hi).symm))
  rw [charge_input hq, charge_input hp', charge_input (L := L) hp', he, count_merge hne]
  omega

#print axioms Lin.charge_join_inputs

/-- Identifying two inputs removes one unit of charge. -/
theorem Lin.join_inputs (h : Lin X Y R P) (hq : q ∈ X) (hp : p ∈ X) (hne : q ≠ p) :
    Lin (X.erase q) Y (R.map (fun r => r.map (fun i => if i = q then p else i)))
      (P.map (fun i => if i = q then p else i)) ∧
    cost (X.erase q) Y (R.map (fun r => r.map (fun i => if i = q then p else i)))
      (P.map (fun i => if i = q then p else i)) + 1 = cost X Y R P := by
  have keep {L : List Nat} (hl : ∀ i ∈ L, i ∈ X ++ Y) :
      ∀ i ∈ L.map (fun j => if j = q then p else j), i ∈ X.erase q ++ Y := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    split
    · exact mem_erase_input (List.mem_append_left _ hp) (Ne.symm hne)
    · exact mem_erase_input (hl j hj) (by assumption)
  refine ⟨⟨h.erase_names q, ?_, keep h.ports, ?_⟩, ?_⟩
  · rw [flat_map_names]
    exact keep h.rows
  · apply h.square.rename_inputs
    · exact fun _ hi => ite_eq_right (Ne.symm (h.sep hq hi))
    · intro i hi
      split
      · exact h.avoid hp
      · exact hi
  · unfold cost
    rw [flat_map_names, ← List.map_append]
    exact h.charge_join_inputs hq hp hne _

#print axioms Lin.join_inputs

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {X Y P U : List Nat} {R : Rows}

private theorem split_inputs (hx : X.Nodup) (hu : U.Nodup) (hs : ∀ i ∈ U, i ∈ X) :
    (U ++ X.filter (fun i => !U.contains i)).Perm X := by
  have hp : U.Perm (X.filter (fun i => U.contains i)) := by
    apply List.perm_iff_count.mpr
    intro i
    by_cases hi : i ∈ U
    · have hj : i ∈ X.filter (fun j => U.contains j) := by simp [hi, hs i hi]
      rw [count_once hu hi, count_once (hx.sublist List.filter_sublist) hj]
    · have hj : i ∉ X.filter (fun j => U.contains j) := by simp [hi]
      rw [List.count_eq_zero.mpr hi, List.count_eq_zero.mpr hj]
  exact (hp.append_right _).trans (List.filter_append_perm (fun i => U.contains i) X)

#print axioms split_inputs

private theorem unused_excess {L : List Nat} (hm : ∀ i ∈ U, i ∉ L) :
    excess L U 0 = 0 := by
  induction U with
  | nil => rfl
  | cons i U ih =>
    change (L.count i - 0) + excess L U 0 = 0
    rw [List.count_eq_zero.mpr (hm i List.mem_cons_self),
      ih (fun j hj => hm j (List.mem_cons_of_mem _ hj))]

#print axioms unused_excess

/-- Every unused input contributes only its own unit charge. -/
theorem Lin.drop_inputs (h : Lin X Y R P) (hu : U.Nodup) (hs : ∀ i ∈ U, i ∈ X)
    (hm : ∀ i ∈ U, i ∉ R.flatten ++ P) :
    Lin (X.filter (fun i => !U.contains i)) Y R P ∧
      cost (X.filter (fun i => !U.contains i)) Y R P + U.length = cost X Y R P := by
  let T := X.filter (fun i => !U.contains i)
  have hcov (i : Nat) (hi : i ∈ R.flatten ++ P) : i ∈ T ++ Y := by
    rcases List.mem_append.mp (h.cover i hi) with hx | hy
    · have hn : i ∉ U := fun hu => hm i hu hi
      exact List.mem_append_left _ (by simp [T, hx, hn])
    · exact List.mem_append_right _ hy
  have ht : T.Sublist X := List.filter_sublist
  refine ⟨⟨h.names.sublist (ht.append_right Y),
    fun i hi => hcov i (List.mem_append_left _ hi),
    fun i hi => hcov i (List.mem_append_right _ hi), h.square⟩, ?_⟩
  have hp : (U ++ T).Perm X := split_inputs h.inputs hu hs
  have hl := hp.length_eq
  rw [List.length_append] at hl
  have he : excess (R.flatten ++ P) (U ++ T) 0 = excess (R.flatten ++ P) X 0 :=
    (hp.map (fun i => (R.flatten ++ P).count i - 0)).sum_nat
  unfold excess at he
  rw [List.map_append, List.sum_append] at he
  change excess (R.flatten ++ P) U 0 + excess (R.flatten ++ P) T 0 =
    excess (R.flatten ++ P) X 0 at he
  rw [unused_excess hm, Nat.zero_add] at he
  change cost T Y R P + U.length = _
  unfold cost charge
  rw [he, ← hl]
  omega

#print axioms Lin.drop_inputs

/-- Keep exactly the inputs occurring in a row or at a port. -/
theorem Lin.just_used (h : Lin X Y R P) :
    ∃ T : List Nat, T.Sublist X ∧ Lin T Y R P ∧ (∀ i ∈ T, i ∈ R.flatten ++ P) ∧
      cost T Y R P + X.length = cost X Y R P + T.length := by
  let U := X.filter (fun i => !(R.flatten ++ P).contains i)
  have hu : U.Nodup := h.inputs.sublist List.filter_sublist
  have hs : ∀ i ∈ U, i ∈ X := fun _ hi => (List.mem_filter.mp hi).1
  have hm : ∀ i ∈ U, i ∉ R.flatten ++ P := by
    intro i hi
    simpa using (List.mem_filter.mp hi).2
  obtain ⟨ht, hc⟩ := h.drop_inputs hu hs hm
  refine ⟨_, List.filter_sublist, ht, ?_, ?_⟩
  · intro i hi
    have hx := (List.mem_filter.mp hi).1
    have hn : i ∉ U := by simpa using (List.mem_filter.mp hi).2
    exact Classical.byContradiction fun hno => hn (List.mem_filter.mpr ⟨hx, by simpa using hno⟩)
  · have hl := (split_inputs h.inputs hu hs).length_eq
    rw [List.length_append] at hl
    omega

#print axioms Lin.just_used

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {X Y P : List Nat} {S : Rows} {a : Row} {q : Nat}

private theorem length_filter_add_count (L : List Nat) (q : Nat) :
    (L.filter (fun i => i != q)).length + L.count q = L.length := by
  have he := (List.filter_append_perm (fun i => i == q) L).length_eq
  rw [List.length_append] at he
  rw [Nat.add_comm, List.count_eq_countP, List.countP_eq_length_filter]
  exact he

#print axioms length_filter_add_count

theorem Lin.direct (h : Lin X Y (a :: S) P) (hn : Normal Y (a :: S) P) (hq : q ∈ Y)
    (hp : Square (Y.erase q) S) :
    Lin X (Y.erase q) (S.map (fun r => r.filter (fun i => i != q))) (P.filter (fun i => i != q)) ∧
    Solvent (Y.erase q) (S.map (fun r => r.filter (fun i => i != q))) (P.filter (fun i => i != q)) ∧
    cost X (Y.erase q) (S.map (fun r => r.filter (fun i => i != q))) (P.filter (fun i => i != q))
      + (a.length - 2) + (S.flatten ++ P).count q = cost X Y (a :: S) P := by
  have hclear : ∀ i ∈ Y.erase q, i ∉ [q] := by
    intro i hi
    simpa using (h.square.cols.mem_erase_iff.mp hi).1
  have hf : (fun i : Nat => ![q].contains i) = (fun i => i != q) := by
    funext i
    rw [Bool.eq_iff_iff]
    simp
  have hs := hp.clear hclear
  rw [hf] at hs
  have hcov : ∀ i ∈ (S.flatten ++ P).filter (fun j => j != q), i ∈ X ++ Y.erase q := by
    intro i hi
    obtain ⟨hm, hk⟩ := List.mem_filter.mp hi
    have hne : i ≠ q := by simpa using hk
    have hu := h.cover i (by
      rw [List.flatten_cons, List.append_assoc]
      exact List.mem_append_right _ hm)
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ hu
    exact List.mem_append_right _ ((List.mem_erase_of_ne hne).mpr hu)
  have hl : Lin X (Y.erase q) (S.map (fun r => r.filter (fun i => i != q)))
      (P.filter (fun i => i != q)) := by
    rw [List.filter_append] at hcov
    refine ⟨?_, ?_, fun i hi => hcov i (List.mem_append_right _ hi), hs⟩
    · rw [← List.erase_append_right Y (h.out hq)]
      exact h.names.erase q
    · rw [flat_filter_names]
      exact fun i hi => hcov i (List.mem_append_left _ hi)
  have hpaid : Solvent (Y.erase q) (S.map (fun r => r.filter (fun i => i != q)))
      (P.filter (fun i => i != q)) := by
    intro i hi
    obtain ⟨hne, hy⟩ := h.square.cols.mem_erase_iff.mp hi
    rw [flat_filter_names, ← List.filter_append,
      count_filter_keep (f := fun j => j != q) (i := i) (by simp [hne])]
    have hbase := hn.paid i hy
    have hbranch := hn.branch i hy
    simp only [List.flatten_cons, List.count_append] at hbase hbranch ⊢
    by_cases ha : i ∈ a
    · have h1 := count_once (hn.distinct a List.mem_cons_self) ha
      have hpos := List.count_pos_iff.mpr (hp.det.mem hi)
      omega
    rw [List.count_eq_zero.mpr ha] at hbase
    omega
  refine ⟨hl, hpaid, ?_⟩
  have hold := h.formula hn.paid
  have hnew := hl.formula hpaid
  have hlen := length_filter_add_count (S.flatten ++ P) q
  have hw := hn.wide a List.mem_cons_self
  rw [List.flatten_cons, List.length_append, List.length_cons] at hold
  rw [List.length_map, flat_filter_names] at hnew
  rw [List.filter_append, List.length_append, List.length_append] at hlen
  omega

#print axioms Lin.direct

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {X Y P U Z : List Nat} {I J : Rows}

/-- Temporarily expose the positions of I as ports and erase the names in U.
    The cost drops by exactly the excess on those names. -/
theorem Lin.temporary (h : Lin X Y (I ++ J) P) (hm : Minor Y I J U Z) :
    Lin X Z (J.map (fun r => r.filter (fun i => !U.contains i)))
      ((I.flatten ++ P).filter (fun i => !U.contains i)) ∧
    cost X Z (J.map (fun r => r.filter (fun i => !U.contains i)))
      ((I.flatten ++ P).filter (fun i => !U.contains i)) +
      excess ((I ++ J).flatten ++ P) U 2 = cost X Y (I ++ J) P := by
  let keep := fun i => !U.contains i
  let L := (I ++ J).flatten ++ P
  have subZ : ∀ i ∈ Z, i ∈ Y := fun _ hi => hm.1.mem_iff.mpr (List.mem_append_right _ hi)
  have dx : ∀ i ∈ X, i ∉ U := fun i hi hu =>
    h.avoid hi (hm.1.mem_iff.mpr (List.mem_append_left _ hu))
  have dz : ∀ i ∈ Z, i ∉ U := fun i hi hu =>
    (List.nodup_append.mp (hm.1.nodup_iff.mp h.square.cols)).2.2 i hu i hi rfl
  have perm : ((J.map (fun r => r.filter keep)).flatten ++ (I.flatten ++ P).filter keep).Perm
      (L.filter keep) := by
    rw [flat_filter_names, ← List.filter_append]
    apply List.Perm.filter
    unfold L
    rw [List.flatten_append, ← List.append_assoc]
    exact List.perm_append_comm.append_right P
  have cover (i : Nat) (hi : i ∈ L.filter keep) : i ∈ X ++ Z := by
    obtain ⟨hl, hk⟩ := List.mem_filter.mp hi
    have hn : i ∉ U := by simpa [keep] using hk
    rcases List.mem_append.mp (h.cover i hl) with hx | hy
    · exact List.mem_append_left _ hx
    exact List.mem_append_right _ ((List.mem_append.mp (hm.1.mem_iff.mp hy)).resolve_left hn)
  constructor
  · refine ⟨List.nodup_append.mpr ⟨h.inputs, hm.2.2.2.cols, ?_⟩, ?_, ?_, hm.2.2.2.clear dz⟩
    · exact fun i hi j hj => h.sep hi (subZ j hj)
    · exact fun i hi => cover i (perm.mem_iff.mp (List.mem_append_left _ hi))
    · exact fun i hi => cover i (perm.mem_iff.mp (List.mem_append_right _ hi))
  · have split : excess L Y 2 = excess L U 2 + excess L Z 2 := by
      unfold excess
      rw [(hm.1.map (fun i => L.count i - 2)).sum_nat, List.map_append, List.sum_append]
    have kx : ∀ i ∈ X, keep i = true := fun i hi => by simp [keep, dx i hi]
    have kz : ∀ i ∈ Z, keep i = true := fun i hi => by simp [keep, dz i hi]
    unfold cost
    rw [charge_perm perm]
    unfold charge
    rw [excess_filter kx, excess_filter kz, split]
    rw [Nat.add_assoc _ (excess L Z 2), Nat.add_comm (excess L Z 2)]

#print axioms Lin.temporary

end KnuthNet
