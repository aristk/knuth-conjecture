import KnuthConjecture.Network.TriangleBalance

set_option autoImplicit false

/-! # Lifting balance from the inexpensive side of a triangle -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {W : List Nat} {u i j t k r : Nat} {b : Bool}

theorem triple_swap (σ : State145) (u i j : Nat) : triple σ u i j = triple σ u j i :=
  par_perm ((List.Perm.swap _ _ _).cons _) _

theorem triple_turn (σ : State145) (u i j : Nat) : triple σ u i j = triple σ i u j :=
  par_perm (.swap _ _ _) _

theorem Direct.unique (h : Direct σ u i j) (hi : Inst37 σ) (hr : Relates σ [u,k,r]) :
    k = i ∧ r = j ∨ k = j ∧ r = i := by
  obtain ⟨z,hz,ha,hb,hc⟩ := h.right
  exact h.rel.pair.exclusive hi ⟨_,hz,hb,ha,fun _ e f g => hc _ e g f⟩ hr.pair

theorem Direct.group (h : Direct σ u i j) (hi : Inst37 σ)
    (ht : t ∈ [u,i,j]) (hr : Relates σ [t,k,r]) :
    k ∈ [u,i,j] ∧ r ∈ [u,i,j] ∧ triple σ t k r = triple σ u i j := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rcases h.unique hi hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [triple,parityOver,Bool.xor_comm]
  · rw [triple_turn σ u t j]
    rcases h.turn.unique hi hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [triple,parityOver,Bool.xor_comm]
  rw [triple_swap σ u i t,triple_turn σ u t i]
  rcases h.swap.turn.unique hi hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [triple,parityOver,Bool.xor_comm]

theorem Direct.linked (h : Direct σ u i j) (ht : t ∈ [u,i,j]) : ¬Isolated σ t := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact h.rel.not_isolated
  · exact h.turn.rel.not_isolated
  exact h.swap.turn.rel.not_isolated

theorem Direct.adjust (h : Direct σ u i j) (hi : Inst37 σ) (ht : t ∈ [u,i,j]) :
    Adjustment σ t (signZ (triple σ u i j)) :=
  ⟨fun e => (h.linked ht e).elim,fun _ _ hr => congrArg signZ (h.group hi ht hr).2.2.symm⟩

theorem Direct.closed (h : Direct σ u i j) (hi : Inst37 σ) (hw : σ.Re.Perm (u::i::j::W)) :
    Closed σ W := by
  have perm : σ.Re.Perm ([u,i,j] ++ W) := hw
  have nd := (List.nodup_append.mp (perm.nodup_iff.mp hi.normal.Renodup)).2.2
  intro t ht k r hr
  have rest (l m) (hl : Relates σ [l,t,m]) : l ∈ W :=
    (List.mem_append.mp (perm.mem_iff.mp (hl.real _ (by simp : l ∈ [l,t,m])))).resolve_left
      fun hm => nd t (h.group hi hm hl).1 t ht rfl
  exact ⟨rest k r (hr.perm (.swap _ _ _)),rest r k
    (hr.perm (((List.Perm.swap _ _ _).cons _).trans (.swap _ _ _)))⟩

theorem Slice.aligned (h : Slice σ τ W u i j (triple σ u i j))
    (hi : Inst37 σ) (hd : Direct σ u i j) (hw : σ.Re.Perm (u :: i :: j :: W))
    (ha : Aligned τ) : Aligned σ := by
  have perm : σ.Re.Perm ([u,i,j] ++ W) := hw
  have nd := (List.nodup_append.mp (perm.nodup_iff.mp hi.normal.Renodup)).2.2
  obtain ⟨z,hz,hf⟩ := ha.even
  constructor
  · refine ⟨z,hz.lift h.view.sub,?_⟩
    intro t ht hs
    have hm := (List.mem_append.mp (perm.mem_iff.mp ht)).resolve_left (fun e => hd.linked e hs)
    have adj := (h.view.adjustment hi h.clean (hd.closed hi hw) h.closed hm).mp
      (Adjustment.lone hs)
    apply hf _ (h.view.new hm)
    apply Classical.byContradiction
    intro hn
    obtain ⟨k,r,hr⟩ := triangle_of_linked h.clean (h.view.new hm) hn
    have := adj.2 _ _ hr
    unfold signZ at this
    split at this <;> contradiction
  obtain ⟨c,hc,he⟩ := ha.balance
  let d t := if t ∈ [u,i,j] then signZ (triple σ u i j) else c t
  have same (t) (ht : t ∈ W) : d t = c t := ite_eq_right fun e => nd _ e _ ht rfl
  refine ⟨d,?_,?_⟩
  · intro t ht
    rcases List.mem_append.mp (perm.mem_iff.mp ht) with hh | hh
    · rw [show d t = _ from ite_eq_left hh]
      exact hd.adjust hi hh
    rw [same _ hh]
    exact (h.view.adjustment hi h.clean (hd.closed hi hw) h.closed hh).mpr (hc _ (h.view.new hh))
  obtain ⟨_,hs⟩ := h.solo
  have hj := (hc _ hs.real).1 (hs.isolated h.clean)
  rw [h.real,List.map_cons,List.sum_cons,hj] at he
  rw [sum_map_perm_int145 _ hw,List.map_cons,List.map_cons,List.map_cons,
    List.map_congr_left same]
  simp only [List.sum_cons,d,List.mem_cons,or_true,true_or,ite_true]
  have := h.constant
  omega

theorem Exterior.not_aligned (h : Exterior σ ρ W u i j b)
    (hs : Slice σ τ W u i j (triple σ u i j))
    (hi : Inst37 σ) (hd : Direct σ u i j) (hw : σ.Re.Perm (u :: i :: j :: W))
    (ha : Aligned τ) : ¬Aligned ρ := by
  intro hn
  obtain ⟨c,hc,he⟩ := ha.balance
  obtain ⟨d,hb,hf⟩ := hn.balance
  have same (t) (ht : t ∈ W) : c t = d t := by
    have close := hd.closed hi hw
    have ac := (hs.view.adjustment hi hs.clean close hs.closed ht).mpr (hc _ (hs.view.new ht))
    have ad := (h.view.adjustment hi h.clean close (closed_all h.real) ht).mpr (hb _ (h.view.new ht))
    exact ac.unique ad hi (hs.view.old ht)
  obtain ⟨_,hz⟩ := hs.solo
  have hj := (hc _ hz.real).1 (hz.isolated hs.clean)
  rw [hs.real,List.map_cons,List.sum_cons,hj,List.map_congr_left same] at he
  rw [h.real] at hf
  have hp := h.constant
  have hp' := hs.constant
  cases eq : triple σ u i j <;> simp only [eq,signZ,ite_true,Bool.false_eq_true,ite_false] at hp hp' <;>
    omega

#print axioms Slice.aligned
#print axioms Exterior.not_aligned

end KnuthChart
