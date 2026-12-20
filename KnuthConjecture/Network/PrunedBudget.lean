import KnuthConjecture.Network.PortBudget
import KnuthConjecture.Network.InverseCost

set_option autoImplicit false

/-! # Charging the positions lost after pruning -/

namespace KnuthNet

open KnuthMatrix

variable {f : Wiring} {G H J : Program} {P L R U X M : List Nat} {o r : Nat}

/-- All transmitted and discarded positions with a surviving primary
    name are charged. A primary removed by pruning is charged twice. -/
structure Payment (f : Wiring) (G J : Program) (X M P L K : List Nat) : Prop where
  route : Routing f G J P L
  charged : ∀ i ∈ X, P.count i + L.count i ≤ K.count i
  unused : ∀ i ∈ X, i ∉ M → 2 ≤ K.count i
  total : K.length + J.length + M.length ≤ G.length + X.length

private theorem lost_count {D : List Nat} (h : ∀ i ∈ D, i ∈ R) :
    D.length ≤ (D.map (fun i => R.count i)).sum := by
  induction D with
  | nil => simp
  | cons i D ih =>
    have := List.count_pos_iff.mpr (h i List.mem_cons_self)
    have := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem Routing.payment (h : Routing f G H P L)
    (ht : P.length + L.length + H.length ≤ G.length) (ho : f o = some r)
    (hl : Live G o) (hc : Chain X H r) (hx : X.Nodup)
    (hs : ∀ i ∈ X, ∃ j ∈ refs G o, f j = some i) (hj : J.Sublist H) (hm : M ⊆ X)
    (hn : M.Nodup) (hr : Chain M J r) :
    ∃ R K, Payment f G J X M P R K := by
  obtain ⟨D,R,hd,hR,h'⟩ := h.prune hj
  have he := hd.length_eq
  simp only [ids,List.length_append,List.length_map] at he
  have hu : (X ++ (ids J ++ D)).Nodup := (hd.append_left X).nodup_iff.mp (hc.names hx)
  obtain ⟨hj',ha,hdis⟩ := List.nodup_append.mp (List.nodup_append.mp hu).2.1
  have hD (i) (hi : i ∈ D) := hd.mem_iff.mpr (List.mem_append_right _ hi)
  have old (i) (hi : i ∈ D) : i ∈ P ++ R := by
    obtain ⟨hf,hh⟩ := h.kept (hD i hi)
    obtain ⟨g,hg,rfl⟩ := mem_ids.mp hf
    apply h'.used ho (hl _ hg) hh
    intro hm'
    rcases List.mem_append.mp (hr.cover _ hm') with hv | hv
    · exact hc.sep (hm hv) (hD _ hi)
    exact hdis _ hv _ hi rfl
  have hu' : (X ++ D).Nodup := List.nodup_append.mpr ⟨hx,ha,
    fun i hi j hj => (List.nodup_append.mp hu).2.2 i hi j (List.mem_append_right _ hj)⟩
  let W := (P ++ R).filter X.contains
  have hw : W.length + D.length ≤ P.length + R.length := by
    have hh := List.length_filter_le (X ++ D).contains (P ++ R)
    rw [← count_over_subset hu', List.map_append,List.sum_append, count_over_subset hx,
      List.length_append] at hh
    exact Nat.le_trans (Nat.add_le_add_left (lost_count old) _) hh
  let E := X.filter (fun i => !M.contains i)
  have hE : E.length + M.length ≤ X.length := by
    have hh := (List.filter_append_perm M.contains X).length_eq
    rw [List.length_append] at hh
    have hv := nodup_length_le145 M (X.filter M.contains) hn
      (fun i hi => List.mem_filter.mpr ⟨hm hi, List.contains_iff_mem.mpr hi⟩)
    unfold E
    omega
  have eq (i) (hi : i ∈ X) : W.count i = P.count i + R.count i := by
    rw [show W.count i = (P ++ R).count i from List.count_filter
      (List.contains_iff_mem.mpr hi), List.count_append]
  refine ⟨R,W ++ E,h',fun i hi => ?_,fun i hi hne => ?_,by rw [List.length_append]; omega⟩
  · rw [List.count_append,eq i hi]
    omega
  have hi' : i ∈ E := List.mem_filter.mpr ⟨hi,by simp [hne]⟩
  obtain ⟨j,hj,hf⟩ := hs i hi
  have hv : i ∉ refs J r := fun hv => (List.mem_append.mp (hr.cover _ hv)).elim hne
    (fun he => hc.sep hi (hd.mem_iff.mpr (List.mem_append_left _ he)))
  have hh := List.count_pos_iff.mpr (h'.used ho hj hf hv)
  have he := List.count_pos_iff.mpr hi'
  rw [List.count_append] at hh
  rw [List.count_append,eq i hi]
  omega

#print axioms Routing.payment

end KnuthNet
