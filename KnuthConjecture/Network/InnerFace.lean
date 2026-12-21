import KnuthConjecture.Network.PrivateRefund

set_option autoImplicit false

/-! # A private XOR on two auxiliary leaves -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

structure InnerFace (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (l : Sig) (g : Box)
    (i j : Nat) (r s : Row) (K : Rows) (t : Sig) (p : Nat) (b : Bool) (I J : Rows) : Prop
    extends PrivateFace σ n a q l g i j r s K t p b I J where
  len : r.length = 3
  inner : r ⊆ n.Y

theorem PrivateFace.shape (h : PrivateFace σ n a q l g i j r s K t p b I J) (hr : r.length = 3) :
    (∃ x ∈ n.X, ∃ y ∈ n.X, r.Perm [i,x,y]) ∨ InnerFace σ n a q l g i j r s K t p b I J := by
  rcases h.three_cases hr with e | ⟨x,hx,y,hy,he⟩
  · exact .inl e
  refine .inr ⟨h,hr,fun z hz => ?_⟩
  have := he.mem_iff.mp hz
  simp at this
  rcases this with rfl | rfl | rfl
  · exact h.ends.left.aux
  · exact hx
  exact hy

namespace InnerFace
variable (h : InnerFace σ n a q l g i j r s K t p b I J)
include h

theorem unique {v : Row} (hv : v ∈ I) (hx : x ∈ n.X) (hy : y ∈ n.X)
    (xv : x ∈ v) (yv : y ∈ v) : x = y := by
  by_cases ne : x = y
  · exact ne
  have nr : v ≠ r := fun e => h.opt.run.lin.sep hx (h.inner (e ▸ xv)) rfl
  obtain ⟨len,_,ni⟩ := h.thin hv nr
  obtain ⟨k,pk⟩ := three_perm len xv yv ne
  have kv : k ∈ v := pk.mem_iff.mpr (by simp)
  have he := h.rows.row hv
  obtain ⟨u,uv,hu⟩ := h.opt.run.row_pivot he
  have ux := (h.opt.run.lin.sep hx hu.aux).symm
  have uy := (h.opt.run.lin.sep hy hu.aux).symm
  have ek : u = k := by simpa [ux,uy] using pk.mem_iff.mp uv
  subst u
  have deg : 3 ≤ n.d k := by
    apply h.basic.normal.branch _ hu.aux
    rw [h.rows.perm.flatten.count_eq,List.flatten_append,List.count_append]
    exact Nat.le_add_right_of_le (h.rows.iso.two hu.aux (List.mem_flatten.mpr ⟨_,hv,kv⟩)
      (fun e => ni (e ▸ kv)))
  have : n.d k ≤ 2 := h.no_branch he hx hy (pk.trans ((List.Perm.cons x (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)))
  omega

theorem has_input : ∃ x, x ∈ places n.X I := by
  by_cases e : places n.X I = []
  · have eq := h.opt.run.lin.isolate h.opt.run.holds h.rows.aux h.rows.perm h.rows.iso
    change Same _ _ (par n.v (places n.X I)) at eq
    rw [e] at eq
    exact (h.opt.aux_varies h.varies h.basic h.rows.aux
      (eq.fixed (Fixed.parity (by simp)))).elim
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ e
  exact ⟨_,hx⟩

theorem alternative (hx : x ∈ n.X.erase q) : ∃ w ∈ I, w ≠ r ∧ x ∉ w := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨z,hz,ho⟩ := h.grant.inst.nonzero _ (h.primary hx)
  have lin : BoolLinearForm (input11 (a x)) := coordinateEvaluation_boolLinear _
  have sub := X11.netCutSub h.grant.inst lin hz ho false
  have fx : Fixed (cut11 σ (input11 (a x)) z false).Dom (n.port x) :=
    ((h.reads _ hx).2.restrict sub.dom).fixed
    ⟨false,fun w hw => ((cut_dom11 h.grant.inst lin hz ho false w).mp hw).2⟩
  have fix : Fixed (cut11 σ (input11 (a x)) z false).Dom (n.port i) := by
    apply ((h.opt.run.lin.isolate h.opt.run.holds h.rows.aux h.rows.perm h.rows.iso).restrict sub.dom).fixed
    apply Fixed.parity
    intro y hy
    obtain ⟨hm,yx⟩ := places.mem.mp hy
    obtain ⟨w,hw,yw⟩ := List.mem_flatten.mp hm
    have ne : w ≠ r := fun e => h.opt.run.lin.sep yx (h.inner (e ▸ yw)) rfl
    have xw : x ∈ w := Classical.byContradiction (fun e => hn ⟨_,hw,ne,e⟩)
    rw [h.unique hw yx (List.mem_of_mem_erase hx) yw xw]
    exact fx
  have e := (h.grant.affine _ (h.ends.gate.mem h.ends.one)).on_half lin h.grant.inst hz ho fix
  exact h.opt.aux_not_input h.varies h.basic h.rows.aux (List.mem_of_mem_erase hx)
    ((e.resolve_left (h.opt.aux_varies h.varies h.basic h.rows.aux)).trans (h.reads _ hx).2.symm)

theorem sizes : I.flatten.length = 3 * I.length ∧
    (privateInputs n.X n.R n.P I.flatten).length = 0 ∧
    (places n.X I).length + 1 ≤ I.length := by
  have all (v) (hv : v ∈ I) : v.length = 3 ∧ (privateInputs n.X n.R n.P v).length = 0 := by
    by_cases ne : v = r
    · subst v
      refine ⟨h.len,List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr ?_)⟩
      intro u hu
      obtain ⟨ur,ux,_⟩ := privateInputs.mem.mp hu
      exact h.opt.run.lin.sep ux (h.inner ur) rfl
    obtain ⟨l,w,_⟩ := h.thin hv ne
    unfold rowWeight at w
    exact ⟨l,by omega⟩
  obtain ⟨len,priv⟩ := thin_rows all
  refine ⟨len,priv,?_⟩
  have hp := List.perm_cons_erase h.inside
  have eq : (places n.X I).length = (places n.X (I.erase r)).length := by
    have hr : r.filter (fun i => n.X.contains i) = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (by
        intro i he
        obtain ⟨ir,ix⟩ := List.mem_filter.mp he
        exact h.opt.run.lin.out (h.inner ir) (List.contains_iff_mem.mp ix))
    unfold places
    rw [(hp.flatten.filter _).length_eq,List.flatten_cons,List.filter_append,hr,List.nil_append]
  rw [eq,hp.length_eq,List.length_cons]
  apply Nat.succ_le_succ
  apply Nat.le_of_not_gt
  intro hn
  obtain ⟨v,hv,x,hx,hx',y,hy,hy',ne⟩ := primary_pair
    (fun _ e => h.basic.normal.distinct _ (h.rows.row (List.mem_of_mem_erase e))) hn
  exact ne (h.unique (List.mem_of_mem_erase hv) hx' hy' hx hy)

#print axioms sizes

end InnerFace
end KnuthNet
