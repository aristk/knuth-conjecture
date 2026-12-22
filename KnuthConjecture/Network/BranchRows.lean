import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.BranchFace

set_option autoImplicit false

/-! # Weights and disjointness in a branching support -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

namespace BranchFace

variable (h : BranchFace σ n a q l g i t p b I J)
include h

theorem short (hr : r ∈ I) (hw : r.length = 3) (ir : i ∈ r) (jr : j ∈ r)
    (hj : j ∈ n.X) : False := by
  obtain ⟨k,hk⟩ := three_perm hw ir jr (h.opt.run.lin.sep hj h.rows.aux).symm
  have kr : k ∈ r := hk.mem_iff.mpr (by simp)
  have km := h.opt.run.lin.rows k (List.mem_flatten.mpr ⟨_,h.rows.row hr,kr⟩)
  have hd := h.branch
  rcases List.mem_append.mp km with hx | hy
  · have := h.no_branch (h.rows.row hr) hj hx hk
    omega
  have deg := h.rows.degree h.basic hd hy (List.mem_flatten.mpr ⟨_,hr,kr⟩)
  have pe := List.perm_cons_erase hr
  have hs : SupportRows n k (I.erase r) (r::J) := by
    refine ⟨hy,h.rows.perm.trans (((pe.append_right J)).trans List.perm_middle.symm),?_⟩
    intro z hz
    have eq := h.rows.iso z hz
    rw [par_perm pe.flatten,List.flatten_cons,par_append,par_perm hk] at eq
    change ((z i ^^ (z j ^^ (z k ^^ false))) ^^ parityOver (I.erase r).flatten z) = z i at eq
    rw [hz j (fun e => h.opt.run.lin.sep hj e rfl)] at eq
    simp only [Bool.xor_false,Bool.false_xor] at eq
    exact xor_residual eq
  obtain ⟨s,hs',le⟩ := h.selected hs deg
  have := (h.weight (List.mem_of_mem_erase hs')).1
  have cnt := h.one
  rw [pe.flatten.count_eq,List.flatten_cons,List.count_append,
    count_once (h.basic.normal.distinct _ (h.rows.row hr)) ir] at cnt
  have hn : i ∉ s := fun e => (List.count_eq_zero.mp
    (by omega : (I.erase r).flatten.count i = 0)) (List.mem_flatten.mpr ⟨_,hs',e⟩)
  have := List.count_eq_zero.mpr hn
  omega

theorem lengths (hr : r ∈ I) : r.length = 3 + r.count i ∧
    (privateInputs n.X n.R n.P r).length = 0 := by
  have eq := (h.weight hr).1
  unfold rowWeight at eq
  have hw := h.opt.run.wide _ (h.rows.row hr)
  have hc := (h.basic.normal.distinct _ (h.rows.row hr)).count (a := i)
  by_cases hn : (privateInputs n.X n.R n.P r).length = 0
  · exact ⟨by omega,hn⟩
  obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos
    (show 0 < (privateInputs n.X n.R n.P r).length by omega)
  obtain ⟨jr,hx,_⟩ := privateInputs.mem.mp hj
  exact (h.short hr (by split at hc <;> omega) (List.count_pos_iff.mp (by omega)) jr hx).elim

theorem total : I.flatten.length = 3 * I.length + 1 ∧
    (privateInputs n.X n.R n.P I.flatten).length = 0 := by
  have sum (S : Rows) (hs : S ⊆ I) :
      S.flatten.length = 3 * S.length + S.flatten.count i ∧
      (privateInputs n.X n.R n.P S.flatten).length = 0 := by
    induction S with
    | nil => simp [privateInputs]
    | cons a S ih =>
      have ⟨eq,h0⟩ := h.lengths (hs List.mem_cons_self)
      have ⟨e,f⟩ := ih (fun _ hm => hs (List.mem_cons_of_mem _ hm))
      simp only [List.flatten_cons,List.length_append,List.length_cons,privateInputs,
        List.filter_append,List.count_append] at h0 f ⊢
      omega
  simpa only [h.one] using sum I (List.Subset.refl _)

#print axioms lengths

theorem other_three (gj : g.reads j) (ne : i ≠ j) : n.d j = 3 := by
  obtain ⟨hy,hd⟩ := h.partner gj ne
  obtain ⟨_,_,hs⟩ := h.opt.run.support hy
  obtain ⟨_,_,_,hf⟩ := h.face h.cut.first gj
  exact (BranchFace.mk h.toPaidFront hf hs hd).three

/-- After pivoting on a row containing j the only remaining row of j
has width at least three, so the private partner argument applies. -/
theorem apart (gj : g.reads j) (ne : i ≠ j) : j ∉ I.flatten := by
  intro hj
  have hg := h.cut.first
  have gi := h.cut.reads
  have hy := (h.partner gj ne).1
  have hd := h.other_three gj ne
  have h2 := h.rows.iso.two hy hj ne
  have pos := List.count_pos_iff.mpr (hg.port gj)
  rw [Net.d,Net.L,List.count_append,h.rows.perm.flatten.count_eq,
    List.flatten_append,List.count_append] at hd
  have eq : n.R.flatten.count j = 2 := by
    rw [h.rows.perm.flatten.count_eq,List.flatten_append,List.count_append]
    omega
  have hp : n.P.count j = 1 := by omega
  obtain ⟨r,hr,jr⟩ := List.mem_flatten.mp hj
  have Rj := h.rows.row hr
  have tail : (n.R.erase r).flatten.count j = 1 := by
    rw [(List.perm_cons_erase Rj).flatten.count_eq,List.flatten_cons,List.count_append,
      count_once (h.basic.normal.distinct _ Rj) jr] at eq
    omega
  have hw (s) (hs : s ∈ n.R) (js : j ∈ s) (is' : i ∈ s) : 4 ≤ s.length := by
    have si : s ∈ I := by
      rcases List.mem_append.mp (h.rows.perm.mem_iff.mp hs) with he | he
      · exact he
      have := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨_,he,js⟩)
      omega
    rw [(h.lengths si).1,count_once (h.basic.normal.distinct _ hs) is']
    decide
  have ht := h.grant.sub (h.cut.sub b)
  have hc := h.six b
  have hl := h.big
  unfold cost11 at hc
  have ready := ht.run.ready_residual h.basic h.rows.aux hw (h.cut.fixed b) hy tail hp ne
    h.rows.perm h.rows.iso hr
  obtain ⟨m,run,hx,hv,fee⟩ := hg.skip_private ht.run h.basic (varies_large ht.inst (by omega))
    gi gj ne (h.cut.fixed b) h.cut.blocked hp ready
  have := h.cut.rank b
  have := h.limit (ht.keep run hx (by intro u _;rw [Net.port,hv]; rfl)) (by omega) (by omega)
  have eq' := (h.weight hr).2
  unfold saving at eq'
  unfold bill at this
  omega

#print axioms apart


end BranchFace
end KnuthNet
