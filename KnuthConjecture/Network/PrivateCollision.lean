import KnuthConjecture.Network.PrivatePrices

set_option autoImplicit false

/-! # A private comparison cancels its own two signs on blocking -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

namespace PrivateFace
variable (h : PrivateFace σ n a q l g i j r s K t p b I J)
include h

theorem passing (hc : cost11 σ t p (!b) = 4) :
    Inst37 (cut11 σ t p (!b)) ∧
    ((¬∃ x ∈ n.X, ∃ y ∈ n.X, r.Perm [i,x,y]) →
      ∀ x ∈ n.X, ∀ y ∈ n.X, Same (cut11 σ t p (!b)).Dom (n.port x) (n.port y) → x = y) := by
  obtain ⟨m,hm,fee,sep,hx,hv⟩ := h.projection (d := !b) (by omega)
  have := h.big
  have := h.bad
  have := h.cut.rank (!b)
  unfold cost11 at hc
  refine ⟨h.tight_clean hm sep (by omega) (by omega) (by omega),?_⟩
  intro hn x hx' y hy' eq
  have he := hx.resolve_right hn
  have opt := h.tight hm (by omega) (by omega) (by omega)
  exact opt.distinct (varies_large hm.inst (by omega)) x (he.symm ▸ hx') y
    (he.symm ▸ hy') (by rw [Net.port,Net.port,hv]; exact eq)

theorem comparison (hx : x ∈ n.X) (hy : y ∈ n.X) (hr : r.Perm [i,x,y]) :
    cost11 σ t p b = 8 ∧ cost11 σ t p (!b) = 4 ∧ PairAt σ t (a x) (a y) ∧
      rep145 (sect145 σ t p b) (a x) ∈ pairZ145 (sect145 σ t p b) := by
  have nd := hr.nodup_iff.mp (h.basic.normal.distinct _ h.ends.left.row)
  have nx := h.ordinary h.external h.ends.left.row (hr.mem_iff.mpr (by simp)) hx
  have ny := h.ordinary h.external h.ends.left.row (hr.mem_iff.mpr (by simp)) hy
  obtain ⟨ex,sx⟩ := h.reads _ nx
  obtain ⟨ey,sy⟩ := h.reads _ ny
  have ne : a x ≠ a y := by simp at nd; exact fun e => nd.2 (h.injective nx ny e)
  have sub := h.cut.sub b
  have same := (sx.symm.restrict sub.dom).trans ((h.pair_value hr b).trans (sy.restrict sub.dom))
  have pair : PairAt σ t (a x) (a y) := PairAt.of_col h.inst h.cut.odd ex ey ne
    (coord_equal sub.inst same)
  rcases h.prices with ⟨hc,_⟩ | ⟨hc,he⟩
  · obtain ⟨m,hm,fee,sep⟩ := h.primary_block hx hy hr (by omega)
    have := h.widths
    have := h.big
    have := h.bad
    have := h.cut.rank b
    unfold cost11 at hc
    have clean := h.tight_clean hm sep (by omega) (by omega) (by omega)
    have subR : (cut11 σ t p b).S ⊆ σ.Re := by
      intro w hw
      have hh := (mem_reps145 (sect145 σ _ p b) w).mp hw
      exact real_of_mem h.inst ((mem_nz145 _ w).mp hh.1).1
    obtain ⟨w,hw,hn⟩ := collision_zero h.inst sub.inst (h.cut.rank b) subR
      (Int.le_of_eq hc.symm) ex ey ne same
    exact (hn (real_of_mem clean hw)).elim
  obtain ⟨d,hd,hn,hz,_⟩ := cancelling_phase h.inst h.cut.pivot ex ey ne
    (pair.survives h.inst h.cut.pivot h.cut.odd) (pair.equal h.cut.pivot h.cut.odd)
  have eq : d = b := by
    apply Classical.byContradiction
    intro no
    rw [Bool.eq_not_of_ne no] at hd hn
    exact hn (real_of_mem (h.passing he).1 hd)
  subst d
  exact ⟨hc,he,pair,hz⟩

theorem cancellation (hx : x ∈ n.X) (hy : y ∈ n.X) (hr : r.Perm [i,x,y]) :
    ∃ τ, Sub σ τ ∧ τ.Fp.length < σ.Fp.length ∧ bill σ τ ≤ 8 ∧
      Fixed τ.Dom (n.port i) ∧ Fixed τ.Dom (n.port g.dst) ∧
      Fixed τ.Dom (n.port x) ∧ Fixed τ.Dom (n.port y) := by
  obtain ⟨hc,_,_,hz⟩ := h.comparison hx hy hr
  have ht := h.cut.sub b
  have no := h.big
  unfold cost11 at hc
  obtain ⟨u,v⟩ := (mem_cancel_iff h.inst h.cut.pivot).mp hz
  obtain ⟨τ,hs,_,fee,dim,hf⟩ := zero_section ht.inst (ht.inst.accepts (by omega)) (by omega) u v
  have nx := h.ordinary h.external h.ends.left.row (hr.mem_iff.mpr (by simp)) hx
  have val := ((h.reads _ nx).2.restrict ht.dom).trans (same_of_col ht.inst
    (rep_colEq145 (sect145 σ t p b) (h.primary nx)).2)
  have fx := (val.restrict hs.dom).fixed hf
  have := h.cut.rank b
  exact ⟨τ,sub_trans ht hs,by omega,by unfold bill;omega,(h.cut.fixed b).restrict hs.dom,
    h.cut.blocked.restrict hs.dom,fx,((h.pair_value hr b).symm.restrict hs.dom).fixed fx⟩

theorem comparison_budget (hx : x ∈ n.X) (hy : y ∈ n.X) (hr : r.Perm [i,x,y]) :
    s.length + (privateInputs n.X n.R n.P s).length +
      (Duo.rest n i j K).count x + (Duo.rest n i j K).count y ≤ 4 := by
  obtain ⟨τ,hs,lt,fee,fi,fg,fx,fy⟩ := h.cancellation hx hy hr
  have hd := hr.nodup_iff.mp (h.basic.normal.distinct _ h.ends.left.row)
  simp at hd
  let L := privateInputs n.X n.R n.P s
  have extra (u) (hu : u ∈ L) :
      u ∈ n.X ∧ u ∉ r ∧ u ∉ Duo.rest n i j K := by
    obtain ⟨us,ux,du⟩ := privateInputs.mem.mp hu
    change n.d u = 1 at du
    have := h.ends.count h.opt.run ux
    have := List.count_pos_iff.mpr us
    exact ⟨ux,List.count_eq_zero.mp (by omega),List.count_eq_zero.mp (by omega)⟩
  have nx : x ∉ L := fun e => (extra _ e).2.1 (hr.mem_iff.mpr (by simp))
  have ny : y ∉ L := fun e => (extra _ e).2.1 (hr.mem_iff.mpr (by simp))
  have nd : (x::y::L).Nodup := by
    have nl : L.Nodup := (h.basic.normal.distinct _ h.ends.right.row).filter _
    simp [nx,ny,nl,hd.2]
  have no := h.big
  have le := h.due hs (by unfold bill at fee;omega) lt fi fg (M := x::y::L)
    (by intro u hu; simp at hu;rcases hu with rfl | rfl | e
        · exact hx
        · exact hy
        exact (extra _ e).1) nd
    (by intro u hu e; simp at hu; rcases hu with rfl | rfl | hu
        · exact fx
        · exact fy
        exact ((extra _ hu).2.2 e).elim)
    (by intro u hu e; simp at hu;rcases hu with rfl | rfl | hu
        · exact hr.mem_iff.mpr (by simp)
        · exact hr.mem_iff.mpr (by simp)
        exact ((extra _ hu).2.2 (List.mem_append_left _ e)).elim)
  have := hr.length_eq
  simp only [List.length_cons,List.length_nil,List.map_cons,List.sum_cons] at le this
  change s.length + L.length + _ + _ ≤ 4
  omega

#print axioms comparison_budget

end PrivateFace
end KnuthNet
