import KnuthConjecture.Network.EightRank

set_option autoImplicit false

/-! # Counting occurrences with each label -/

namespace KnuthNet.Eight

open KnuthMatrix KnuthChart KnuthEquality

namespace Bad

variable {σ : State145} {n : Net} {a : Nat → Nat} {w : Bits} {L R : List Nat}
  {b : Nat → Sig} {i j : Nat} {g : Box} (h : Bad σ n a w L R)

include h

def moving (w : Bits) (g : Box) : Bool := w g.dst

omit h in
theorem count_move (w : Bits) {G : Program} {o : Nat} (out : w o = true)
    (flow : ∀ g ∈ G, w g.dst = xor (w g.a) (w g.b)) :
    ((refs G o).filter w).length =
      (G.filter (moving w)).length + 2 * (G.filter (meet w)).length + 1 := by
  induction G with
  | nil => simp [refs,out]
  | cons g G ih =>
    have e := ih (fun _ m => flow _ (List.mem_cons_of_mem _ m))
    rw [refs,List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
    simp only [moving,flow _ List.mem_cons_self,meet] at *
    rcases Bool.eq_false_or_eq_true (w g.a) with u|u <;>
      rcases Bool.eq_false_or_eq_true (w g.b) with v|v <;> simp [u,v] <;> omega

omit h in
private theorem count_fixed {G : Program} :
    ((ids G).filter (stays w)).length + (G.filter (moving w)).length = G.length := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    simp only [ids,List.map_cons,List.filter_cons,moving,stays] at *
    rcases Bool.eq_false_or_eq_true (w g.dst) with e|e <;> simp [e] <;> omega

theorem single_branch (fi : w i = false) (fj : w j = false)
    (mi : i ∈ branches n.G n.o) (mj : j ∈ branches n.G n.o) : i = j := by
  let V := n.X ++ ids n.G
  let F := V.filter (stays w)
  let P := refs n.G n.o
  have act := (h.toEquality.ordinary h.ordinary).1
  have used (i) (hi : i ∈ F) : 1 ≤ P.count i := by
    apply List.count_pos_iff.mpr
    rcases List.mem_append.mp (List.mem_filter.mp hi).1 with u|u
    · exact act.used _ u
    obtain ⟨g,hg,rfl⟩ := mem_ids.mp u
    exact act.live _ hg
  have nd : F.Nodup := (h.chain.names act.nd).filter _
  have card := count_over_subset nd P
  have v : P.filter (fun i => F.contains i) = P.filter (stays w) := by
    apply List.filter_congr
    intro i hi
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.mem_filter]
    exact and_iff_right (h.chain.cover _ hi)
  have size : F.length + (n.G.filter (moving w)).length = 11 := by
    rw [show F = _ from List.filter_append (p := stays w) (l₁ := n.X) (l₂ := ids n.G),
      List.length_append,h.stay.len,Nat.add_assoc,count_fixed,h.size]
  have sum : (P.filter w).length + (P.filter (stays w)).length = 17 := by
    have e := (List.filter_append_perm w P).length_eq
    rw [List.length_append,show P.length = 17 by rw [length_refs,h.size]] at e
    exact e
  have cost : P.count i ≥ 2 := of_decide_eq_true (List.mem_filter.mp mi).2
  have ci : i ∈ F := List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_filter.mp mi).1,
    by simp [stays,fi]⟩
  have cj : j ∈ F := List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_filter.mp mj).1,
    by simp [stays,fj]⟩
  apply Classical.byContradiction
  intro ne
  have cm : j ∈ F.erase i := (List.mem_erase_of_ne (Ne.symm ne)).mpr cj
  have hc : P.count j ≥ 2 := of_decide_eq_true (List.mem_filter.mp mj).2
  have u := ((List.perm_cons_erase ci).map (fun i => P.count i)).sum_nat
  rw [card,v,List.map_cons,List.sum_cons,excess_count _ _ 1 (fun _ m => used _ (List.erase_subset m)),
    List.length_erase_of_mem ci] at u
  have := excess_at (P := P) (d := 1) cm
  have := h.cancellations
  have step : (P.filter w).length = _ := count_move w h.result (fun _ m => (h.labels.gates _ m).1)
  omega

end Bad

end KnuthNet.Eight
