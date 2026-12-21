import KnuthConjecture.Network.ComparisonBlock

set_option autoImplicit false

/-! # A branching sum is possible only in the balanced case -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem no_triangle (hm : Mounted τ k a u x y) : False := by
  have hp := h.big
  have hc := h.both hm
  obtain ⟨W,hw⟩ := hm.direct.rel.split (W := σ.Re) (fun _ e => h.cmp.old _ (hm.direct.rel.real _ e))
  have mem (t) (ht : t ∈ σ.Re) (ne : t ∉ [u,a x,a y]) : t ∈ W := by
    have := hw.mem_iff.mp ht
    simp at ne this
    grind
  have hi := mem _ h.cmp.left (h.cmp.inside hm.direct.rel)
  have hj := mem _ h.cmp.right (fun e => h.cmp.lost (hm.direct.rel.real _ e))
  obtain ⟨ρ,he⟩ := h.cmp.equalize (by omega) hm.direct hw (by
    intro w _ ho
    simp [xor11,ho _ hi,ho _ hj])
  obtain ⟨ha,hb⟩ := Face.product h.cmp.toFace hm.direct he
  have hd (t) (ht : ρ.Dom t) := ((he.dom t).mp ht).1
  have run := (h.run.restrict hd).target (Same.of_eq he.answer)
  have read (t) (ht : t ∈ n.X) := (h.reads t ht).2.restrict hd
  have sig := (h.toRowPair.output.restrict hd).symm
  have hv := he.price
  obtain ⟨l,hr,hx,hl,fee⟩ := hc.remove run h.basic.live h.solvent (fun _ => h.linear hm)
    (nonconstant he.clean (by omega)) ((read _ (h.before hm.left).1).trans (ha.trans sig))
    ((read _ (h.before hm.right).1).trans (hb.trans sig))
  have fit : Fit ρ l := by
    refine ⟨inst11_of_inst37 he.clean,hr,?_⟩
    intro t ht
    have old := ht
    rw [hx] at old
    obtain ⟨htx,htn⟩ := mem_omit.mp old
    have ht' := (List.mem_cons.mp htx).resolve_left fun e => htn (by simp [e])
    have hn (s) (hs : s ∈ k.X) (he : s ∈ [q,x,y]) : a t ≠ a s := fun eq =>
      htn ((h.reads.injective h.opt (nonconstant h.inst (by omega)) ht' (h.before hs).1 eq).symm ▸ he)
    have hw' : a t ∈ W := mem _ (h.read_real (List.mem_map_of_mem ht')) (by
      simp [hn x hm.left (by simp),hn y hm.right (by simp),
        show a t ≠ u from fun e => h.unread hm (List.mem_map.mpr ⟨_,ht',e⟩)])
    refine atom_iff.mpr (.inr ⟨a t,he.clean.normal.realSub _ (he.real.symm ▸ hw'),?_⟩)
    change Same ρ.Dom (l.port t) _
    rw [hl _ ht]
    exact read _ ht'
  rw [h.turn_price] at fee
  have := he.rank
  have := h.lowerIH.large fit (by omega) (by omega)
  have := h.price
  omega

theorem free_after : TriangleFree τ := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,_,_,hr⟩ := exists_triple h.cmp.clean hn
  obtain ⟨_,_,_,hm,_⟩ := h.below.ports _ h.cmp.clean (by have := h.cmp.rank;omega)
    _ _ h.eq _ (hr.real _ List.mem_cons_self) hr.not_isolated
  exact h.no_triangle hm

theorem balanced : Balanced σ :=
  h.cmp.balanced.mp ((h.below.balance _ h.cmp.clean (by have := h.cmp.rank;omega)
    _ _ h.eq).balanced h.cmp.clean h.free_after)

end PairTrace

theorem BranchRow.balanced (h : BranchRow σ n a q i j r p) : Balanced σ := by
  obtain ⟨τ,b,hc | hc⟩ := h.exact
  · obtain ⟨_,_,_,_,ht⟩ := h.restrict hc
    exact ht.balanced
  obtain ⟨_,_,_,_,ht⟩ := h.swap.restrict hc
  exact ht.balanced

#print axioms PairTrace.free_after
#print axioms BranchRow.balanced
end KnuthNet
