import KnuthConjecture.Network.PrivateWidth

set_option autoImplicit false

/-! # The support of a branching operand of the first AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

structure BranchFace (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (l : Sig)
    (g : Box) (i : Nat) (t : Sig) (p : Nat) (b : Bool) (I J : Rows) : Prop
    extends PaidFront σ n a q l where
  cut : AndFace σ n g i t p b
  rows : SupportRows n i I J
  branch : 3 ≤ n.d i

namespace BranchFace

variable (h : BranchFace σ n a q l g i t p b I J)
include h

theorem full : ∃ r ∈ I, 4 ≤ saving n i r := by
  obtain ⟨r,hr,hw⟩ := h.selected h.rows h.branch
  exact ⟨_,hr,Nat.le_trans (Nat.succ_le_succ h.branch) (h.rows.full h.basic hr hw)⟩

theorem six (d) : cost11 σ t p d = 6 := by
  obtain ⟨_,hr,hs⟩ := h.full
  exact h.cut.six h.toExtra h.rows hr hs d

theorem upper (hr : r ∈ I) : saving n i r ≤ 4 := by
  have := h.six b
  have := h.cut.block_price h.toExtra h.rows hr (by omega)
  omega

theorem three : n.d i = 3 := by
  obtain ⟨r,hr,hw⟩ := h.selected h.rows h.branch
  have := h.rows.full h.basic hr hw
  have := h.branch
  have := h.upper hr
  omega

theorem one : I.flatten.count i = 1 := by
  have hd := h.three
  rw [Net.d,Net.L,List.count_append,h.rows.perm.flatten.count_eq,List.flatten_append,List.count_append] at hd
  have := List.count_pos_iff.mpr (h.cut.first.port h.cut.reads)
  have := (h.rows.iso.odd h.rows.aux).mpr rfl
  omega

theorem weight (hr : r ∈ I) : rowWeight n r = 3 + r.count i ∧ saving n i r = 4 := by
  have := h.three
  have := h.rows.count h.basic hr
  have := h.upper hr
  by_cases he : i ∈ r
  · have eq := count_once (h.basic.normal.distinct _ (h.rows.row hr)) he
    obtain ⟨s,hs,hw⟩ := h.selected h.rows h.branch
    have := h.rows.full h.basic hs hw
    have := h.rows.count h.basic hs
    have := h.upper hs
    have sm : i ∈ s := List.count_pos_iff.mp (by omega)
    have hu := h.one
    rw [(List.perm_cons_erase hr).flatten.count_eq,List.flatten_cons,List.count_append] at hu
    have same : s = r := by
      apply Classical.byContradiction
      intro hn
      have := List.count_pos_iff.mpr (List.mem_flatten.mpr
        ⟨_,(List.mem_erase_of_ne hn).mpr hs,sm⟩)
      omega
    subst s
    omega
  have := List.count_eq_zero.mpr he
  have := h.opt.run.wide _ (h.rows.row hr)
  unfold rowWeight at *
  omega

theorem partner (gj : g.reads j) (ne : i ≠ j) : j ∈ n.Y ∧ 3 ≤ n.d j := by
  obtain ⟨r,hr,hw⟩ := h.full
  have hc := h.six b
  have hp := h.big
  have hd := h.cut.rank b
  unfold cost11 at hc
  have ht := h.grant.sub (h.cut.sub b)
  have bound (m) (run : Runs (cut11 σ t p b).Dom (target (cut11 σ t p b)) m)
      (hx : m.X ⊆ n.X) (hv : m.v = n.v) (he : m.price + 6 ≤ n.price) : False := by
    have := h.limit (ht.keep run hx (by intro u _;rw [Net.port,hv]; rfl)) (by omega) (by omega)
    unfold bill at this
    omega
  have hg := h.cut.first
  have gi := h.cut.reads
  have var := varies_large ht.inst (by omega)
  rcases List.mem_append.mp (hg.mem gj) with hj | hj
  · obtain ⟨m,run,hx,hv,fee⟩ := hg.skip_primary ht.run h.basic var gi gj (h.cut.fixed b)
      h.cut.blocked hj (h.and_once hj hg gj) h.rows hr
    exact (bound _ run (fun _ e => List.mem_of_mem_erase (hx e)) hv (by omega)).elim
  refine ⟨hj,Nat.le_of_not_gt fun low => ?_⟩
  obtain ⟨h1,h2⟩ := h.basic.normal.private hj
    (List.count_pos_iff.mpr (h.opt.run.lin.square.det.mem hj)) (show n.d j ≤ 2 by omega)
  have ready := ht.run.ready_pivot h.basic h.rows.aux
    (fun _ => h.opt.private_width hj h1 h2 hg.gate gi gj ne)
    (h.cut.fixed b) hj h1 h2 ne h.rows.perm h.rows.iso hr
  obtain ⟨m,run,hx,hv,fee⟩ := hg.skip_private ht.run h.basic var gi gj ne (h.cut.fixed b)
    h.cut.blocked h2 ready
  exact bound _ run hx hv (by unfold saving at hw;omega)

#print axioms weight
#print axioms partner

end BranchFace
end KnuthNet
