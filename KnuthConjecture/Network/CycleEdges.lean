import KnuthConjecture.Network.ActiveRow

set_option autoImplicit false

/-! # Rows and columns of a tight cycle -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {a : Nat → Nat} {n : Net} {X : List Nat} {I J : Rows} {r : Row}
    {q i j : Nat}

def Vertex (n : Net) (q : Nat) (I : Rows) (i : Nat) :=
  i ∈ n.Y ∧ i ≠ q ∧ i ∈ I.flatten

namespace CycleBlock
variable (h : CycleBlock σ n a q I J)
include h

theorem vertices : ∃ V : List Nat, V.length = I.length ∧
    (∀ i, i ∈ V ↔ Vertex n q I i) ∧ I.flatten.count q = 1 ∧
    ∀ i ∈ V, I.flatten.count i = 2 := by
  obtain ⟨U,Z,hm,hu⟩ := h.minor
  obtain ⟨bb,pp,_⟩ := h.precise hm hu
  let B := U ++ boundary Z I
  have sub : B.Sublist (U ++ Z) := List.filter_sublist.append_left U
  have nd : (n.X ++ B).Nodup :=
    ((hm.1.append_left n.X).nodup_iff.mp h.fit.run.lin.names).sublist (sub.append_left n.X)
  have mem (i) : i ∈ B ↔ i ∈ n.Y ∧ i ∈ I.flatten := by
    constructor
    · intro hi
      refine ⟨hm.1.mem_iff.mpr (sub.subset hi),?_⟩
      rcases List.mem_append.mp hi with hu | hz
      · exact hm.2.2.1 _ hu
      exact (boundary.mem.mp hz).2
    rintro ⟨hy,hf⟩
    exact List.mem_append.mpr ((List.mem_append.mp (hm.1.mem_iff.mp hy)).imp_right fun hz =>
      boundary.mem.mpr ⟨hz,hf⟩)
  have cov (i) (hi : i ∈ I.flatten) : i ∈ n.X ++ B := by
    have hr := h.fit.run.lin.rows _ (h.rows.perm.flatten.mem_iff.mpr
      (by rw [List.flatten_append]; exact List.mem_append_left _ hi))
    exact List.mem_append.mpr ((List.mem_append.mp hr).imp_right fun hy => (mem i).mpr ⟨hy,hi⟩)
  have hq : q ∈ B := List.mem_append_left _ hu
  have hV (i) : i ∈ B.erase q ↔ Vertex n q I i := by
    rw [(List.nodup_append.mp nd).2.1.mem_erase_iff,mem,Vertex]
    exact and_left_comm
  have h2 (i) (he : i ∈ B.erase q) : 2 ≤ I.flatten.count i := by
    obtain ⟨hy,hn,hf⟩ := (hV i).mp he
    exact h.rows.iso.two hy hf hn.symm
  have he := count_over_names nd cov
  rw [List.map_append,List.sum_append,count_over_subset h.fit.run.lin.inputs,
    sum_map_erase145 _ B q hq,excess_count _ _ 2 h2] at he
  have pos := List.count_pos_iff.mpr (hm.2.2.1 q hu)
  have len := List.length_erase_of_mem hq
  have sz : B.length = I.length + 1 := by rw [List.length_append,bb,hm.2.1]
  have := h.width
  unfold places at pp
  refine ⟨B.erase q,by omega,hV,by omega,fun i hi => ?_⟩
  have := h2 i hi
  have := excess_at (P := I.flatten) (d := 2) hi
  omega

theorem vertex_count (hi : Vertex n q I i) : I.flatten.count i = 2 := by
  obtain ⟨_,_,mem,_,two⟩ := h.vertices
  exact two i ((mem i).mpr hi)

theorem one : I.flatten.count q = 1 := by
  obtain ⟨_,_,_,one,_⟩ := h.vertices
  exact one

theorem at_most (nd : X.Nodup) (hv : ∀ i ∈ X, Vertex n q I i) :
    X.length ≤ I.length := by
  obtain ⟨V,len,mem,_⟩ := h.vertices
  rw [← len]
  exact nodup_length_le145 _ _ nd fun i hi => (mem i).mpr (hv _ hi)

theorem vertex_degree (hi : Vertex n q I i) : 3 ≤ n.d i := by
  apply h.basic.normal.branch i hi.1
  rw [h.rows.perm.flatten.count_eq,List.flatten_append,List.count_append,h.vertex_count hi]
  omega

end CycleBlock

/-! ## The two auxiliary endpoints of each support row -/

def tags (n : Net) (r : Row) := r.filter (fun i => n.X.contains i)

theorem mem_tags : i ∈ tags n r ↔ i ∈ r ∧ i ∈ n.X := by simp [tags]

structure CycleEdges (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (I J : Rows) : Prop
    extends CycleBlock σ n a q I J where
  shape : (∃ r, PrivateEnd n q r ∧ ∀ i ∈ r, i ∈ n.Y) ∨ (∃ r, NarrowSupport σ n a q I J r ∧ EvenPort σ n q)
  light : ∀ r ∈ I, rowWeight n r ≤ 3 + r.count q

private theorem length_edges (le : ∀ r ∈ I, 2 + r.count q + (tags n r).length ≤ r.length) :
    2 * I.length + I.flatten.count q + (places n.X I).length ≤ I.flatten.length := by
  induction I with
  | nil => simp [places]
  | cons r I ih =>
    have := le _ List.mem_cons_self
    have := ih (fun _ e => le _ (List.mem_cons_of_mem _ e))
    simp only [places,tags,List.flatten_cons,List.filter_append,List.length_append,
      List.count_append,List.length_cons] at *
    omega

namespace CycleEdges
variable (h : CycleEdges σ n a q I J)
include h

theorem unique_tag (hr : r ∈ I) : (tags n r).length ≤ 1 := by
  have nd := h.basic.normal.distinct _ (h.rows.row hr)
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨s,hs,i,ir,hx,j,jr,jx,ne⟩ := primary_pair (I := [r]) (X := n.X)
    (fun s he => (List.mem_singleton.mp he).symm ▸ nd) (by simpa [tags] using many)
  obtain rfl := List.mem_singleton.mp hs
  rcases h.shape with ⟨r₂,pq,aux⟩|⟨s₁,hn,even⟩
  · have off : q ∉ s := fun he => h.fit.run.lin.out (aux _ (pq.only (h.rows.row hr) he ▸ ir)) hx
    have cost := h.light _ hr
    rw [List.count_eq_zero.mpr off] at cost
    have len : s.length = 3 := by
      have := h.fit.run.wide _ (h.rows.row hr)
      unfold rowWeight at cost
      omega
    obtain ⟨k,ks,pv⟩ := h.fit.run.row_pivot (h.rows.row hr)
    have hv : Vertex n q I k := ⟨pv.aux,fun e => off (e ▸ ks),List.mem_flatten.mpr ⟨_,hr,ks⟩⟩
    have perm : [k,i,j].Perm s := perm_of_nodup_subset145 _ _
      (by simp [ne,(h.fit.run.lin.sep hx pv.aux).symm,(h.fit.run.lin.sep jx pv.aux).symm])
      (by simp [ks,ir,jr]) (by simp [len])
    exact h.no_pair_sum pv.aux (h.vertex_degree hv) hx jx ne (h.fit.run.row_xor pv.row perm.symm)
  obtain ⟨u,ux,perm⟩ := h.quartet h.pack h.rows (Nat.le_of_eq hn.three.symm)
    h.one h.light hr ir hx jr jx ne
  have ht : Trio σ n a q i j u s := ⟨h.toMainCase,h.rows.pivot h.fit.run hr,perm,hx,jx,ux,
    fun _ e hm => h.twice _ (places.mem.mpr ⟨List.mem_flatten.mpr ⟨_,hr,e⟩,hm⟩)⟩
  exact ht.odd even

theorem lower (hr : r ∈ I) : 2 + r.count q + (tags n r).length ≤ r.length := by
  have := h.fit.run.wide _ (h.rows.row hr)
  have := h.unique_tag hr
  have cnt := (h.basic.normal.distinct _ (h.rows.row hr)).count (a := q)
  split at cnt
  · rename_i mem
    rcases h.shape with ⟨s,pq,aux⟩|⟨s₁,hn,even⟩
    · have eq : tags n r = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i hi
        obtain ⟨hi,hx⟩ := mem_tags.mp hi
        exact h.fit.run.lin.out (aux i (pq.only (h.rows.row hr) mem ▸ hi)) hx
      rw [eq,List.length_nil];omega
    have eq : r = s₁ := by
      apply Classical.byContradiction
      intro ne
      exact (hn.thin _ ((List.mem_erase_of_ne ne).mpr hr)).2 mem
    have := eq.symm ▸ hn.wide
    omega
  omega

theorem length (hr : r ∈ I) : r.length = 2 + r.count q + (tags n r).length := by
  have low := h.lower hr
  have rest := length_edges (n := n) (q := q) (I := I.erase r)
    (fun _ he => h.lower (List.mem_of_mem_erase he))
  obtain ⟨U,Z,hm,hu⟩ := h.minor
  have p := (h.precise hm hu).2.1
  have lim := h.width
  have one := h.one
  have ee := List.perm_cons_erase hr
  have := ee.length_eq
  rw [ee.flatten.length_eq,List.flatten_cons,List.length_append] at lim
  rw [ee.flatten.count_eq,List.flatten_cons,List.count_append] at one
  unfold places at p rest
  unfold tags at *
  rw [(ee.flatten.filter _).length_eq,List.flatten_cons,List.filter_append,List.length_append] at p
  simp only [List.length_cons] at *
  omega

end CycleEdges

/-! ## Neighbors and label sums on a cycle -/

structure CycleEdge (n : Net) (q : Nat) (I : Rows) (i j : Nat) (r : Row) : Prop where
  row : r ∈ I
  left : Vertex n q I i
  right : Vertex n q I j
  ne : i ≠ j
  perm : (r.erase q).Perm (i::j::tags n r)

namespace CycleEdge
variable (edge : CycleEdge n q I i j r)
include edge

theorem fst : i ∈ r := List.mem_of_mem_erase (edge.perm.mem_iff.mpr List.mem_cons_self)

theorem snd : j ∈ r := List.mem_of_mem_erase (edge.perm.mem_iff.mpr (by simp))

theorem swap : CycleEdge n q I j i r := ⟨edge.row,edge.right,edge.left,edge.ne.symm,
  edge.perm.trans (List.Perm.swap _ _ _)⟩

theorem sum (h : CycleEdges σ n a q I J) :
    OnLevel σ.Dom (n.port q) (fun x => xor (n.v x i) (n.v x j)) (par n.v (tags n r)) := by
  intro x y hx hy he
  have hr := (h.fit.run.holds _ (h.rows.row edge.row)).eq hx hy
  have eq : parityOver (r.erase q) (n.v x) = parityOver (r.erase q) (n.v y) := by
    unfold par at hr
    by_cases mem : q ∈ r
    · have hp := List.perm_cons_erase mem
      rw [par_perm hp,par_perm hp] at hr
      change xor (n.v x q) _ = xor (n.v y q) _ at hr
      change n.v x q = n.v y q at he
      rw [he] at hr
      exact Bool.xor_right_inj.mp hr
    rw [List.erase_of_not_mem mem];exact hr
  rw [par_perm edge.perm,par_perm edge.perm] at eq
  change xor (n.v x i) (xor (n.v x j) (par n.v (tags n r) x)) =
    xor (n.v y i) (xor (n.v y j) (par n.v (tags n r) y)) at eq
  rw [← Bool.xor_assoc,← Bool.xor_assoc] at eq
  exact (show ∀ a b c d : Bool, xor a b = xor c d → xor a c = xor b d by decide) _ _ _ _ eq

end CycleEdge

namespace CycleEdges
variable (h : CycleEdges σ n a q I J)
include h

theorem edge (hr : r ∈ I) (hi : Vertex n q I i) (ir : i ∈ r) :
    ∃ j, CycleEdge n q I i j r := by
  let R := (r.erase q).erase i
  have hn := h.basic.normal.distinct _ (h.rows.row hr)
  have he := (List.mem_erase_of_ne hi.2.1).mpr ir
  have filt : R.filter (fun t => n.X.contains t) = tags n r := by
    have iq : q ∉ tags n r := fun e => h.fit.run.lin.out h.rows.aux (mem_tags.mp e).2
    have ii : i ∉ tags n r := fun e => h.fit.run.lin.out hi.1 (mem_tags.mp e).2
    unfold tags at *
    rw [← List.erase_of_not_mem ii,← List.erase_of_not_mem iq,List.erase_filter,List.erase_filter]
  have perm := List.filter_append_perm (fun t => n.X.contains t) R
  rw [filt] at perm
  have len : (R.filter (fun t => !n.X.contains t)).length = 1 := by
    have hh := perm.length_eq
    rw [List.length_append] at hh
    have eq := h.length hr
    have ee := List.length_erase_of_mem he
    unfold R at hh ⊢
    rw [hn.count] at eq
    split at eq
    · have := List.length_erase_of_mem (by assumption : q ∈ r)
      have := List.length_pos_of_mem he
      omega
    have ee' := congrArg List.length (List.erase_of_not_mem (by assumption : q ∉ r))
    have := List.length_pos_of_mem ir
    omega
  obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp len
  have mem := List.mem_filter.mp (show j ∈ R.filter (fun t => !n.X.contains t) by rw [hj];simp)
  obtain ⟨ne,jq⟩ := (hn.erase q).mem_erase_iff.mp mem.1
  obtain ⟨off,jr⟩ := hn.mem_erase_iff.mp jq
  have jf := List.mem_flatten.mpr ⟨_,hr,jr⟩
  have ju := h.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,h.rows.row hr,jr⟩)
  have jy := (List.mem_append.mp ju).resolve_left (by simpa using mem.2)
  rw [hj] at perm
  refine ⟨j,hr,hi,⟨jy,off,jf⟩,ne.symm,(List.perm_cons_erase he).trans ?_⟩
  exact (perm.symm.trans List.perm_append_comm).cons _

theorem simple : NoPair n.R :=
  h.opt.no_pair (nonconstant h.inst (by have := h.big;omega)) h.basic.normal

theorem neighbors (hi : Vertex n q I i) :
    ∃ j u r s, CycleEdge n q I i j r ∧ CycleEdge n q I i u s ∧ r ≠ s ∧ j ≠ u := by
  obtain ⟨r,s,S,L,M,hp,hl,hm,_⟩ := places_two (h.vertex_count hi)
    (fun _ e => h.basic.normal.distinct _ (h.rows.row e))
  have hr := hp.mem_iff.mpr List.mem_cons_self
  have hs := hp.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨j,ej⟩ := h.edge hr hi (hl.mem_iff.mpr List.mem_cons_self)
  obtain ⟨u,eu⟩ := h.edge hs hi (hm.mem_iff.mpr List.mem_cons_self)
  have nd := (List.nodup_append.mp (h.rows.perm.nodup_iff.mp h.fit.run.lin.square.rows)).1
  have ne : r ≠ s := fun e => (List.nodup_cons.mp (hp.nodup_iff.mp nd)).1
    (List.mem_cons.mpr (.inl e))
  refine ⟨j,u,r,s,ej,eu,ne,fun e => ej.ne ?_⟩
  exact h.simple _ (h.rows.row hr) _ (h.rows.row hs) ne i ej.fst eu.fst j ej.snd (e.symm ▸ eu.snd)

end CycleEdges

end KnuthNet
