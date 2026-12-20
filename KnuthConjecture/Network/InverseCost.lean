import KnuthConjecture.Network.Restore

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {X Y P : List Nat} {I J : Rows} {q : Nat}

/-- At degree at least four, a pivot of price at most four must use q,
have minimum width and carry no private inputs. -/
theorem directPrice.tight {R : Rows} {a : Row} (hn : Normal Y R P) (ha : a ∈ R)
    (low : directPrice X R P q a ≤ 4) (hd : 4 ≤ (R.flatten ++ P).count q) :
    a.length = 3 ∧ (privateInputs X R P a).length = 0 ∧ q ∈ a ∧
      (R.flatten ++ P).count q = 4 := by
  have hw := hn.wide a ha
  unfold directPrice at low
  by_cases hm : q ∈ a
  · rw [count_once (hn.distinct a ha) hm] at low
    exact ⟨by omega, by omega, hm, by omega⟩
  · rw [List.count_eq_zero.mpr hm] at low
    omega

#print axioms directPrice.tight

/-- Two ports leave at most two row occurrences of q. The isolating sum
contains an odd number of them, and each eligible row contains one. -/
theorem inverse_singleton (h : Lin X Y (I ++ J) P) (hn : Normal Y (I ++ J) P)
    (hi : Isolates Y I q) (hq : q ∈ Y) (hp : 2 ≤ P.count q)
    (low : ∀ a ∈ I, directPrice X (I ++ J) P q a ≤ 4)
    (hd : 4 ≤ ((I ++ J).flatten ++ P).count q) :
    ∃ a : Row, I = [a] ∧ a.length = 3 ∧ (privateInputs X (I ++ J) P a).length = 0 ∧
      q ∈ a ∧ ∀ i ∈ a, i ≠ q → i ∈ X := by
  cases I with
  | nil =>
    have hm := hi.mem hq
    simp at hm
  | cons a I =>
    have ha : a ∈ (a :: I) ++ J := List.mem_append_left _ List.mem_cons_self
    have hnd := hn.distinct a ha
    obtain ⟨hw, hu, hqa, hc⟩ :=
      directPrice.tight hn ha (low a List.mem_cons_self) hd
    have hnone : q ∉ I.flatten := by
      apply List.count_eq_zero.mp
      have hodd := (hi.odd hq).mpr rfl
      rw [List.flatten_append, List.count_append, List.count_append] at hc
      rw [List.flatten_cons, List.count_append, count_once hnd hqa] at hc hodd
      omega
    have hI : I = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b hb
      have hm := List.mem_cons_of_mem a hb
      have hqb := (directPrice.tight hn (List.mem_append_left J hm) (low b hm) hd).2.2.1
      exact hnone (List.mem_flatten.mpr ⟨b, hb, hqb⟩)
    subst I
    refine ⟨a, rfl, hw, hu, hqa, ?_⟩
    intro i him hne
    have hxy := h.rows i (List.mem_flatten.mpr ⟨a, ha, him⟩)
    rcases List.mem_append.mp hxy with hx | hy
    · exact hx
    · have htwo := hi.two hy (List.mem_flatten.mpr ⟨a, List.mem_cons_self, him⟩)
        (Ne.symm hne)
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, count_once hnd him] at htwo
      omega

#print axioms inverse_singleton

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {X Y P : List Nat} {I J : Rows} {q : Nat}

/-- Sum the row bounds without changing the ambient list R used to test privacy. -/
private theorem sum_inverse_width {R : Rows}
    (hw : ∀ a ∈ I, 3 ≤ a.length)
    (hb : ∀ a ∈ I, a.length + (privateInputs X R P a).length ≤ 3 + a.count q) :
    3 * I.length ≤ I.flatten.length ∧
      I.flatten.length + (privateInputs X R P I.flatten).length ≤ 3 * I.length + I.flatten.count q := by
  induction I with
  | nil => simp [privateInputs]
  | cons a I ih =>
    have ha := hw a List.mem_cons_self
    have hp := hb a List.mem_cons_self
    obtain ⟨hl, hu⟩ := ih (fun r hr => hw r (List.mem_cons_of_mem _ hr))
      (fun r hr => hb r (List.mem_cons_of_mem _ hr))
    simp only [privateInputs, List.length_cons, List.flatten_cons, List.filter_append,
      List.length_append, List.count_append] at hp hu ⊢
    omega

#print axioms sum_inverse_width

theorem inverse_width (h : Lin X Y (I ++ J) P) (hn : Normal Y (I ++ J) P)
    (hi : Isolates Y I q) (hq : q ∈ Y) (hp : 2 ≤ P.count q)
    (low : ∀ a ∈ I, directPrice X (I ++ J) P q a ≤ 4)
    (hd : ((I ++ J).flatten ++ P).count q = 3) :
    I.flatten.count q = 1 ∧
      I.flatten.length + (privateInputs X (I ++ J) P I.flatten).length ≤ 3 * I.length + 1 ∧
      (privateInputs X (I ++ J) P I.flatten).length ≤ 1 := by
  have total : (I ++ J).flatten.count q = 1 := by
    have pos := List.count_pos_iff.mpr (h.square.det.mem hq)
    rw [List.count_append] at hd
    omega
  have one : I.flatten.count q = 1 := by
    have pos := List.count_pos_iff.mpr (hi.mem hq)
    rw [List.flatten_append, List.count_append] at total
    omega
  have hw : ∀ a ∈ I, 3 ≤ a.length := fun a ha => hn.wide a (List.mem_append_left _ ha)
  have hb : ∀ a ∈ I, a.length + (privateInputs X (I ++ J) P a).length ≤ 3 + a.count q := by
    intro a ha
    have hprice := low a ha
    rw [directPrice, hd] at hprice
    omega
  obtain ⟨hl, hu⟩ := sum_inverse_width hw hb
  omega

#print axioms inverse_width

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {X P : List Nat} {I R : Rows}

/-- More primary positions than rows force two distinct primary names in a row. -/
theorem primary_pair (hn : ∀ a ∈ I, a.Nodup)
    (hc : I.length < (I.flatten.filter (fun i => X.contains i)).length) :
    ∃ a ∈ I, ∃ p ∈ a, p ∈ X ∧ ∃ q ∈ a, q ∈ X ∧ p ≠ q := by
  induction I with
  | nil => simp at hc
  | cons a I ih =>
    rw [List.length_cons, List.flatten_cons, List.filter_append, List.length_append] at hc
    let B := a.filter (fun i => X.contains i)
    by_cases hB : 2 ≤ B.length
    · have nd : B.Nodup := (hn a List.mem_cons_self).filter _
      obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos (by omega : 0 < B.length)
      have hlen : 0 < (B.erase p).length := by rw [List.length_erase_of_mem hp]; omega
      obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos hlen
      obtain ⟨hne, hq⟩ := (List.Nodup.mem_erase_iff nd).mp hq
      obtain ⟨ha, hx⟩ := List.mem_filter.mp hp
      obtain ⟨hb, hy⟩ := List.mem_filter.mp hq
      exact ⟨a, List.mem_cons_self, p, ha, by simpa using hx, q, hb, by simpa using hy,
        Ne.symm hne⟩
    · unfold B at hB
      obtain ⟨b, hb, pair⟩ := ih (fun r hr => hn r (List.mem_cons_of_mem _ hr)) (by omega)
      exact ⟨b, List.mem_cons_of_mem _ hb, pair⟩

#print axioms primary_pair

theorem private_le_one (hp : (privateInputs X R P I.flatten).length ≤ 1) {a : Row}
    (ha : a ∈ I) {p q : Nat} (hi : p ∈ a) (hj : q ∈ a) (hx : p ∈ X) (hy : q ∈ X)
    (hne : p ≠ q) :
    2 ≤ (R.flatten ++ P).count p ∨ 2 ≤ (R.flatten ++ P).count q ∨
      (R.flatten ++ P).count p = 0 ∨ (R.flatten ++ P).count q = 0 := by
  apply Classical.byContradiction
  intro hn
  have hsub : ∀ i ∈ [p, q], i ∈ privateInputs X R P I.flatten := by
    intro i hi'
    rcases List.mem_cons.mp hi' with rfl | hi'
    · exact privateInputs.mem.mpr ⟨List.mem_flatten.mpr ⟨a, ha, hi⟩, hx, by omega⟩
    rw [List.mem_singleton.mp hi']
    exact privateInputs.mem.mpr ⟨List.mem_flatten.mpr ⟨a, ha, hj⟩, hy, by omega⟩
  have htwo : 2 ≤ (privateInputs X R P I.flatten).length :=
    nodup_length_le_gen145 [p, q] _ (by simp [hne]) hsub
  omega

#print axioms private_le_one

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {X Y P : List Nat} {R : Rows} {v : Values} {D : Domain} {p q : Nat}

theorem Lin.fix_pair (h : Lin X Y R P) (hv : Holds D v R) (hp : p ∈ X) (hq : q ∈ X)
    (hne : p ≠ q) (fp : Fixed D (wire v p)) (fq : Fixed D (wire v q)) :
    ∃ S Q, Move D v X Y R P ((X.erase p).erase q) Y S Q ∧
      cost ((X.erase p).erase q) Y S Q + 2 + (R.flatten ++ P).count p +
        (R.flatten ++ P).count q = cost X Y R P := by
  obtain ⟨hl, hc⟩ := h.fix_input hp
  have hm : Move D v X Y R P (X.erase p) Y (R.map (fun r => r.filter (fun i => i != p)))
      (P.filter (fun i => i != p)) :=
    ⟨hl, hv.fix fp, fun _ hi => List.mem_of_mem_erase hi, fun _ hi => hi, Routes.fix fp P⟩
  have hq' := (List.mem_erase_of_ne (Ne.symm hne)).mpr hq
  obtain ⟨S, Q, ht, he⟩ := hl.fix hm.holds hq' fq
  refine ⟨S, Q, hm.trans ht, ?_⟩
  rw [flat_filter_names, ← List.filter_append,
    count_filter_keep (f := fun i => i != p) (i := q) (by simp [Ne.symm hne])] at he
  omega

#print axioms Lin.fix_pair

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {X Y U Z P : List Nat} {I J : Rows} {q : Nat}

/-- Count just the positions whose names belong to X. -/
theorem count_over_subset (hx : X.Nodup) (L : List Nat) :
    (X.map (fun i => L.count i)).sum = (L.filter (fun i => X.contains i)).length := by
  have hc : ∀ i ∈ L.filter (fun j => X.contains j), i ∈ X :=
    fun _ hi => List.contains_iff_mem.mp (List.mem_filter.mp hi).2
  rw [← count_over_names hx hc]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact (count_filter_keep (f := fun j => X.contains j) (by simp [hi]) L).symm

#print axioms count_over_subset

/-- Each auxiliary name used by the isolating block costs two positions,
except for q which costs at least one. All removed names occur in the block. -/
theorem inverse_count (h : Lin X Y (I ++ J) P) (hi : Isolates Y I q)
    (hm : Minor Y I J U Z) (hu : q ∈ U) :
    (I.flatten.filter (fun i => X.contains i)).length + 2 * I.length +
      2 * (Z.filter (fun i => I.flatten.contains i)).length ≤ I.flatten.length + 1 := by
  let B := U ++ Z.filter (fun i => I.flatten.contains i)
  have sub : B.Sublist (U ++ Z) := List.filter_sublist.append_left U
  have nd : (X ++ B).Nodup :=
    ((hm.1.append_left X).nodup_iff.mp h.names).sublist (sub.append_left X)
  have cov : ∀ i ∈ I.flatten, i ∈ X ++ B := by
    intro i hin
    have hr := h.rows i (by rw [List.flatten_append]; exact List.mem_append_left _ hin)
    rcases List.mem_append.mp hr with hx | hy
    · exact List.mem_append_left _ hx
    apply List.mem_append_right
    rcases List.mem_append.mp (hm.1.mem_iff.mp hy) with hU | hZ
    · exact List.mem_append_left _ hU
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hZ, List.contains_iff_mem.mpr hin⟩)
  have hq : q ∈ B := List.mem_append_left _ hu
  have h2 : ∀ i ∈ B.erase q, 2 ≤ I.flatten.count i := by
    intro i he
    obtain ⟨hne, hb⟩ := (List.Nodup.mem_erase_iff (List.nodup_append.mp nd).2.1).mp he
    apply hi.two (hm.1.mem_iff.mpr (sub.subset hb)) _ (Ne.symm hne)
    rcases List.mem_append.mp hb with hU | hZ
    · exact hm.2.2.1 i hU
    · exact List.contains_iff_mem.mp (List.mem_filter.mp hZ).2
  have he := count_over_names nd cov
  rw [List.map_append, List.sum_append, count_over_subset h.inputs,
    sum_map_erase145 _ B q hq, excess_count _ _ 2 h2] at he
  have hpos := List.count_pos_iff.mpr (hm.2.2.1 q hu)
  have hl := List.length_erase_of_mem hq
  have hb : B.length = I.length + (Z.filter (fun i => I.flatten.contains i)).length := by
    simp only [B, List.length_append, hm.2.1]
  omega

#print axioms inverse_count

end KnuthNet
