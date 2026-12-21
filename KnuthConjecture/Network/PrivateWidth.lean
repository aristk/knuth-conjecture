import KnuthConjecture.Network.PaidOperand

set_option autoImplicit false

/-! # A private column feeding a gate with a shared input -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

theorem three_perm (hr : r.length = 3) (hi : i ∈ r) (hj : j ∈ r) (ne : i ≠ j) :
    ∃ k, r.Perm [i,j,k] := by
  have hp := List.perm_cons_erase hi
  have ht := List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr hj)
  have he := hp.trans (ht.cons i)
  have hl := he.length_eq
  rw [hr,List.length_cons,List.length_cons] at hl
  obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp
    (show ((r.erase i).erase j).length = 1 by omega)
  rw [hk] at he
  exact ⟨_,he⟩

theorem Opt.private_width {D : Domain} {s : Sig} {A : Sig → Prop} (h : Opt D s A n)
    (hj : j ∈ n.Y) (h1 : n.R.flatten.count j = 1) (h2 : n.P.count j = 1)
    (hg : g ∈ n.G) (gi : g.reads i) (gj : g.reads j) (ne : i ≠ j)
    (hr : r ∈ n.R) (jr : j ∈ r) (ir : i ∈ r) : 4 ≤ r.length := by
  have hl := h.run.wide _ hr
  apply Nat.le_of_not_gt
  intro hn
  obtain ⟨k,hk⟩ := three_perm (by omega : r.length = 3) jr ir ne.symm
  let S := n.R.erase r
  have hp : n.R.Perm (r :: S) := List.perm_cons_erase hr
  let U := n.X ++ n.Y.erase j
  have hu : n.U.Perm (j :: U) :=
    ((List.perm_cons_erase hj).append_left n.X).trans List.perm_middle
  obtain ⟨nj,nd⟩ := List.nodup_cons.mp (hu.nodup_iff.mp h.run.lin.names)
  have tail : j ∉ S.flatten := by
    rw [hp.flatten.count_eq,List.flatten_cons,List.count_append] at h1
    have := List.count_pos_iff.mpr jr
    exact List.count_eq_zero.mp (by omega)
  have rows (u) (e : u ∈ S.flatten) : u ∈ U :=
    (List.mem_cons.mp (hu.mem_iff.mp (h.run.lin.rows u (hp.flatten.mem_iff.mpr
      (List.mem_append_right r e))))).resolve_left (fun eq => tail (eq ▸ e))
  have ki : k ≠ j := by
    intro e
    rw [hp.flatten.count_eq,List.flatten_cons,List.count_append,hk.count_eq,e] at h1
    simp [ne] at h1
    omega
  have hm (u) (e : u ∈ r) (neq : u ≠ j) : u ∈ U :=
    (List.mem_cons.mp (hu.mem_iff.mp (h.run.lin.rows u
      (List.mem_flatten.mpr ⟨_,hr,e⟩)))).resolve_left neq
  have old : Chain (j :: U) n.G n.o :=
    h.run.chain.change (fun _ _ e => hu.mem_iff.mp e) (fun _ e => h.run.chain.sep (hu.mem_iff.mpr e))
  let z : Box := ⟨j,i,k,false⟩
  have hc : Chain U (z::n.G) n.o := ⟨hm _ ir ne,hm k (hk.mem_iff.mpr (by simp)) ki,nj,old⟩
  have hs : Sound D n.v (z::n.G) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · have hrow : Holds D n.v (r :: S) := h.run.holds.subset fun _ e => hp.mem_iff.mpr e
      have hh : Same D (wire n.v j) (par n.v [i,k]) := hrow.perm_row hk _ List.mem_cons_self
      exact hh.trans (Same.of_eq (fun _ _ => by simp [par,parityOver,z,wire]))
    exact h.run.sound _ ht
  have cnt : (refs (z::n.G) n.o).count j ≤ 1 := by
    rw [Net.P,count_ports (show j ∈ n.U from List.mem_append_right _ hj)] at h2
    simp [refs,z,ne,ki,h2]
  obtain ⟨H,hc',hs',len⟩ := hc.shared_shorter hs List.mem_cons_self
    (List.mem_cons_of_mem _ hg) (show z.reads i from .inl rfl) gj gi cnt
  let m := {n with Y := n.Y.erase j, R := S,G := H}
  have run : Runs D s m := ⟨⟨nd,rows,fun _ e => (mem_ports.mp e).2,
    (h.run.lin.square.perm hp).drop_private hj tail⟩,
    h.run.holds.subset fun _ e => hp.mem_iff.mpr (List.mem_cons_of_mem _ e),
    fun _ e => h.run.wide _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ e)),hc',hs',h.run.result⟩
  apply h.no_drop
  refine ⟨m,run,rfl,rfl,?_⟩
  have hl := hp.length_eq
  have hf := hp.flatten.length_eq
  have he := h.run.price
  have ht := run.price
  simp only [Net.price,m,List.flatten_cons,List.length_append,List.length_cons] at he ht hl hf len ⊢
  omega

#print axioms Opt.private_width

end KnuthNet
