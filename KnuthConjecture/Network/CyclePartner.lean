import KnuthConjecture.Network.CycleEdges

set_option autoImplicit false

/-! # The spacing of two private leaves -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {a : Nat → Nat} {n : Net} {x y : Bits} {X : List Nat} {I J : Rows}
    {r : Row} {q i j : Nat} {t : Sig} {g : Box} {u e : Nat} {W : List Nat} {D : Domain}
    {r₂ s₁ : Row}

theorem PrivateEnd.parity (pe : PrivateEnd n e r) (run : Runs D t n) (hp : r.Perm (e::X))
    (hx : D x) (hy : D y) :
    xorDir (n.v x) (n.v y) e = parityOver X (xorDir (n.v x) (n.v y)) := by
  have hh := (run.holds _ pe.row).eq hx hy
  have he : parityOver r (xorDir (n.v x) (n.v y)) = false :=
    (parityOver_xor r (n.v x) (n.v y)).trans (by unfold par at hh;rw [hh,Bool.xor_self])
  rw [par_perm hp] at he
  exact bxor_false145 he

theorem CycleEdge.parity (edge : CycleEdge n q I i j r) (h : CycleEdges σ n a q I J)
    (hx : σ.Dom x) (hy : σ.Dom y) (eq : n.port q x = n.port q y) :
    xor (xorDir (n.v x) (n.v y) i) (xorDir (n.v x) (n.v y) j) =
    parityOver (tags n r) (xorDir (n.v x) (n.v y)) :=
  (xor_exchange _ _ _ _).trans (((edge.sum h) hx hy eq).trans (parityOver_xor _ _ _).symm)

theorem CycleBlock.parity (h : CycleBlock σ n a q I J)
    (hx : σ.Dom x) (hy : σ.Dom y) (eq : n.port q x = n.port q y) :
    parityOver (places n.X I) (xorDir (n.v x) (n.v y)) = false := by
  rw [show parityOver (places n.X I) (xorDir (n.v x) (n.v y)) = _ from parityOver_xor _ _ _]
  exact ((h.support.2.diff hx hy).symm.trans (by rw [eq,Bool.xor_self]))

theorem CycleBlock.four_even (h : CycleBlock σ n a q I J) (hb : Balanced σ)
    (len : (places n.X I).length = 4) : EvenPort σ n q := by
  obtain ⟨z,hz,hf⟩ := balanced_flip h.fit.inst hb
  refine ⟨z,hz,hf,fun x hx => bxor_false145 ?_⟩
  have hy := dom_translate hx hz
  have hh : xor (n.v x q) (n.v (xorDir x z) q) = _ := h.support.2.diff hx hy
  rw [hh]
  refine (parityOver_xor _ _ _).symm.trans ?_
  have eq := par_congr (r := places n.X I) (x := xorDir (n.v x) (n.v (xorDir x z)))
    (y := fun _ => true) (fun _ hi => (h.reads.delta hz hx _ (places.mem.mp hi).2).trans
      (hf _ (h.read_real (List.mem_map_of_mem (places.mem.mp hi).2))))
  refine eq.trans ?_
  suffices ∀ L : Row, L.length = 4 → parityOver L (fun _ => true) = false from this _ len
  intro L hL
  match L with
  | [_,_,_,_] => rfl
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hL

structure CyclePartner (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (I J : Rows)
    (g : Box) (e : Nat) (r : Row) : Prop
    extends CycleEdges σ n a q I J, PrivateGate σ n a q g e r where
  short_exit : r.length ≤ 4
  covered : ∀ i ∈ r, i ≠ e → i ∈ I.flatten
  alone : ∀ i W, r.Perm (e::i::W) → i ∈ n.Y → W ⊆ n.X →
    n.d q = 3 ∨ (Balanced σ ∧ ¬EvenPort σ n q)

namespace CyclePartner
variable (h : CyclePartner σ n a q I J g e r)
include h

theorem outside : e ∉ I.flatten := h.rows.private_out h.exit h.ne.symm

theorem separate (hr : r₂ ∈ I) (hi : i ∈ r) (hir : i ∈ r₂) (hj : j ∈ r₂) (ne : i ≠ j) :
    j ∉ r := by
  intro hm
  have diff : r ≠ r₂ := fun eq => h.outside (List.mem_flatten.mpr ⟨_,hr,eq ▸ h.exit.mem⟩)
  exact ne (h.simple _ h.exit.row _ (h.rows.row hr) diff i hi hir j hm hj)

theorem away (edge : CycleEdge n q I i j r₂) (hi : i ∈ r) : j ∉ r :=
  h.separate edge.row hi edge.fst edge.snd edge.ne

theorem new_tag (edge : CycleEdge n q I i j r₂) (hi : i ∈ r)
    (hu : u ∈ tags n r₂) : u ∉ r :=
  h.separate edge.row hi edge.fst (mem_tags.mp hu).1 (h.fit.run.lin.sep (mem_tags.mp hu).2 edge.left.1).symm

theorem in_rows (hi : i ∈ I.flatten) : i ∈ n.R.flatten :=
  h.rows.perm.flatten.mem_iff.mpr (by rw [List.flatten_append]; exact List.mem_append_left _ hi)

omit h in
theorem at_label (hr : r₂ ∈ I) (hi : i ∈ tags n r₂) : i ∈ places n.X I :=
  places.mem.mpr ⟨List.mem_flatten.mpr ⟨_,hr,(mem_tags.mp hi).1⟩,(mem_tags.mp hi).2⟩

end CyclePartner

/-! ## Two auxiliary leaves on a short cycle -/

private theorem contact_count (hs : ∀ s ∈ I, s.Nodup)
    (one : ∀ s ∈ I, ∀ i ∈ s, i ∈ X → ∀ j ∈ s, j ∈ X → i = j) :
    (places X I).length ≤ I.length := by
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨s,he,i,si,xi,j,sj,xj,ne⟩ := primary_pair hs many
  exact ne (one s he i si xi j sj xj)

theorem CycleEdges.bounded (h : CycleEdges σ n a q I J)
    (few : (places n.X I).length ≤ 4) : I.length ≤ 5 := by
  obtain ⟨U,Z,hm,hu⟩ := h.minor
  have := (h.precise hm hu).2.1
  have := h.basic.normal.paid _ h.rows.aux
  unfold Net.d Net.L at *
  omega

namespace CyclePartner
variable (h : CyclePartner σ n a q I J g e r)
include h

theorem vertex (hi : i ∈ r) (hy : i ∈ n.Y) (ne : i ≠ e) : Vertex n q I i :=
  ⟨hy,fun eq => h.private_partner h.exit h.gate.gate h.gate.conj h.left h.right h.ne
    (eq ▸ hi),h.covered i hi ne⟩

theorem three_vertices (hi : i ∈ r) (hj : j ∈ r) (hu : u ∈ r)
    (vi : Vertex n q I i) (vj : Vertex n q I j) (vu : Vertex n q I u)
    (nd : [i,j,u].Nodup) : 6 ≤ I.length := by
  have sub : [i,j,u] ⊆ r := by simp [hi,hj,hu]
  have le := contact_count (I := I) (X := [i,j,u]) (fun _ he => h.basic.normal.distinct _ (h.rows.row he))
    (fun s he l ls xl k ks xk => by
      by_cases ne : l = k
      · exact ne
      exact (h.separate he (sub xl) ls ks ne (sub xk)).elim)
  rw [places,← count_over_subset nd] at le
  simpa [h.vertex_count vi,h.vertex_count vj,h.vertex_count vu] using le

theorem near (hi : i ∈ r) (hj : j ∈ r) (vi : Vertex n q I i) (vj : Vertex n q I j)
    (ne : i ≠ j) (few : (places n.X I).length ≤ 4) :
    ∃ k s t, CycleEdge n q I i k s ∧ CycleEdge n q I j k t := by
  obtain ⟨c,d₀,s,t,sc,td,_,cd⟩ := h.neighbors vi
  obtain ⟨u,w,z,y,zu,yw,_,uw⟩ := h.neighbors vj
  have nc := h.away sc hi
  have nd := h.away td hi
  have nu := h.away zu hj
  have nw := h.away yw hj
  by_cases cu : c = u
  · exact ⟨_,_,_,sc,cu.symm ▸ zu⟩
  by_cases cw : c = w
  · exact ⟨_,_,_,sc,cw.symm ▸ yw⟩
  by_cases du : d₀ = u
  · exact ⟨_,_,_,td,du.symm ▸ zu⟩
  by_cases dw : d₀ = w
  · exact ⟨_,_,_,td,dw.symm ▸ yw⟩
  have names : [i,j,c,d₀,u,w].Nodup := by simp;grind
  have := h.at_most names (by
    intro l hl
    simp at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl
    · exact vi
    · exact vj
    · exact sc.right
    · exact td.right
    · exact zu.right
    · exact yw.right)
  have := h.bounded few
  simp only [List.length_cons,List.length_nil] at *
  omega

theorem arc (perm : r.Perm (e::i::j::W))
    (l : CycleEdge n q I i u r₂) (m : CycleEdge n q I j u s₁) :
    OnLevel σ.Dom (n.port q) (n.port e) (par n.v (tags n r₂ ++ tags n s₁ ++ W)) := by
  intro x y hx hy eq
  have vl := l.parity h.toCycleEdges hx hy eq
  have vm := m.parity h.toCycleEdges hx hy eq
  refine Eq.trans (h.exit.parity h.fit.run perm hx hy) (Eq.trans ?_ (parityOver_xor _ _ _))
  change _ = parityOver _ (xorDir (n.v x) (n.v y))
  rw [par_append,par_append,← vl,← vm,xor_exchange,Bool.xor_self,Bool.xor_false,Bool.xor_assoc]
  rfl

end CyclePartner

/-! ## A short path between two leaves would lower the price -/

theorem tag_pair (n : Net)
    (hr : r ∈ I) (hs : r₂ ∈ I) (ne : r ≠ r₂) :
    ∃ W, (places n.X I).Perm ((tags n r ++ tags n r₂) ++ W) := by
  have hp := (List.perm_cons_erase hr).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr hs)).cons r)
  have he := hp.flatten.filter (fun i => n.X.contains i)
  rw [List.flatten_cons,List.flatten_cons,List.filter_append,List.filter_append,
    ← List.append_assoc] at he
  exact ⟨_,he⟩

namespace CyclePartner
variable (h : CyclePartner σ n a q I J g e r)
include h

theorem complement (few : (places n.X I).length ≤ 4) (hx : X ⊆ places n.X I)
    (nd : X.Nodup) (len : 3 ≤ X.length)
    (sum : OnLevel σ.Dom (n.port q) (n.port e) (par n.v X)) : False := by
  obtain ⟨W,perm⟩ := split_subset h.unique nd hx
  have hw (i) (hi : i ∈ W) := (places.mem.mp
    (perm.mem_iff.mpr (List.mem_append_right _ hi))).1
  have ll := h.short (X := W) (fun _ hi => h.fit.run.lin.rows _ (h.in_rows (hw _ hi)))
    (fun he => h.outside (hw _ he)) (by
      intro x y he hy eq
      have hh := h.toCycleBlock.parity he hy eq
      rw [par_perm perm,par_append] at hh
      refine (sum he hy eq).trans ?_
      exact (parityOver_xor _ _ _).symm.trans ((bxor_false145 hh).trans (parityOver_xor _ _ _)))
  rw [perm.length_eq,List.length_append] at few
  omega

theorem two_leaves (hi : Vertex n q I i) (hj : Vertex n q I j)
    (perm : r.Perm (e::i::j::W)) : 5 ≤ (places n.X I).length := by
  apply Nat.le_of_not_gt
  intro small
  have few : (places n.X I).length ≤ 4 := by omega
  have nd := perm.nodup_iff.mp (h.basic.normal.distinct _ h.exit.row)
  have ir := perm.mem_iff.mpr (show i ∈ e::i::j::W by simp)
  have jr := perm.mem_iff.mpr (show j ∈ e::i::j::W by simp)
  have ne : i ≠ j := by simp at nd;grind
  obtain ⟨k,s,t,l,m⟩ := h.near ir jr hi hj ne few
  have st : s ≠ t := fun eq => h.separate l.row ir l.fst (eq.symm ▸ m.fst) ne jr
  let X := tags n s ++ tags n t
  obtain ⟨U,hu⟩ := tag_pair n l.row m.row st
  have xn : X.Nodup := (List.nodup_append.mp (hu.nodup_iff.mp h.unique)).1
  have xp : X ⊆ places n.X I := fun _ e => hu.mem_iff.mpr (List.mem_append_left _ e)
  have fresh (x) (hx : x ∈ X) : x ∉ r := (List.mem_append.mp hx).elim
    (h.new_tag l ir) (h.new_tag m jr)
  have wle : W.length ≤ 1 := by
    have := h.short_exit
    rw [perm.length_eq] at this
    simp only [List.length_cons] at this
    omega
  have wr (w) (hw : w ∈ W) : w ∈ r := perm.mem_iff.mpr (by simp [hw])
  have wh (w) (hw : w ∈ W) : w ∈ places n.X I := by
    have we : w ≠ e := by
      intro eq
      exact (List.nodup_cons.mp nd).1 (by simp [← eq,hw])
    refine places.mem.mpr ⟨h.covered w (wr _ hw) we,?_⟩
    have uw := h.fit.run.lin.rows w (h.in_rows (h.covered w (wr _ hw) we))
    apply (List.mem_append.mp uw).resolve_right
    intro wy
    have wn : [i,j,w].Nodup := by simp at nd ⊢;grind
    have := h.three_vertices ir jr (wr _ hw) hi hj (h.vertex (wr _ hw) wy we) wn
    have := h.bounded few
    omega
  have sub : X ++ W ⊆ places n.X I := List.append_subset.mpr ⟨xp,fun _ e => wh _ e⟩
  have le : X.length ≤ 2 := by
    have := h.unique_tag l.row
    have := h.unique_tag m.row
    rw [List.length_append]
    omega
  have eq := h.arc perm l m
  have fee : (X ++ W).length + 1 ≤ r.length := by
    rw [List.length_append,perm.length_eq]
    simp only [List.length_cons]
    omega
  have rows : X ++ W ⊆ n.R.flatten := fun _ he => h.in_rows (places.mem.mp (sub he)).1
  have off : e ∉ X ++ W := fun he => h.outside (places.mem.mp (sub he)).1
  by_cases long : 3 ≤ (X ++ W).length
  · have nw := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).2
    exact h.complement few sub (List.nodup_append.mpr ⟨xn,nw,fun i hi j hj f =>
      fresh _ hi (f.symm ▸ wr _ hj)⟩) long eq
  have len := (h.reprice (rows.trans (fun _ => h.fit.run.lin.rows _)) off eq fee).1
  rw [List.length_append,perm.length_eq] at len
  simp only [List.length_cons] at len
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil X (List.ne_nil_of_length_pos (by omega))
  exact h.third rows off eq fee (List.mem_append_left _ hx) (fresh x hx)
    (places.mem.mp (xp hx)).2 (h.twice _ (xp hx))

end CyclePartner

end KnuthNet
