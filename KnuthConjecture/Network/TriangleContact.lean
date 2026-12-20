import KnuthConjecture.Network.TriangleExterior
import KnuthConjecture.Network.FourthSharp

set_option autoImplicit false

/-! # The two private reads of a direct summand cannot share a linear port -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ : State145} {u i j : Nat}

theorem Relates.not_free (h : Relates σ [u,i,j]) : ¬TriangleFree σ := by
  intro ht
  obtain ⟨p,hp,hn⟩ := ht _ h.pair.left _ h.pair.right _ (h.real _ (by simp : u ∈ [u,i,j]))
  exact hn (h.pair.sum _ hp)

theorem Direct.mobile (h : Direct σ u i j) : Mobile σ (fun _ => false) u i j := by
  obtain ⟨a,ha,ea,ea',ra⟩ := h.left
  obtain ⟨b,hb,eb,eb',rb⟩ := h.right
  have hn := h.rel.nd
  simp at hn
  exact ⟨⟨h.rel.real _ (by simp),h.rel.pair.left,h.rel.pair.right⟩,
    ⟨Ne.symm hn.1.1,Ne.symm hn.1.2,hn.2⟩,⟨a,ha,rfl,ea,ea',ra⟩,b,hb,rfl,eb,eb',rb⟩

theorem Direct.turn (h : Direct σ u i j) : Direct σ i u j := by
  have hm := h.mobile.turn ⟨rfl,fun _ _ => rfl⟩
  obtain ⟨v,hv⟩ := hm.left
  obtain ⟨w,hw⟩ := hm.right
  exact ⟨h.rel.perm (.swap _ _ _),⟨v,hv.shift,hv.first,hv.second,hv.rest⟩,
    w,hw.shift,hw.first,hw.second,hw.rest⟩

end KnuthChart

namespace KnuthNet

open KnuthChart KnuthMatrix

variable {σ : State145} {n : Net} {a : Nat → Nat} {u i j : Nat}

theorem Contact.private_labels (h : Contact n i j) (hc : Chain n.U n.G n.o)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (hn : i ≠ j) (di : n.d i = 1) (dj : n.d j = 1)
    (ha : ¬AndInput n i) : Labels n [i,j].contains := by
  obtain ⟨r,hr,hr1,hr2⟩ : ∃ r ∈ n.groups, i ∈ r ∧ j ∈ r := by
    rcases h with ⟨r,hr,_,h1,h2⟩ | ⟨g,hg,h1,h2⟩
    · exact ⟨_,List.mem_append_left _ (List.mem_append_left _ hr),h1,h2⟩
    exact ⟨[g.a,g.b],List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨g,hg,rfl⟩)),by simpa [Box.reads] using h1,by simpa [Box.reads] using h2⟩
  have perm := List.perm_cons_erase hr
  have ci := (perm.flatten.count_eq i).symm.trans ((n.group_count hi).trans di)
  have cj := (perm.flatten.count_eq j).symm.trans ((n.group_count hj).trans dj)
  rw [List.flatten_cons,List.count_append] at ci cj
  have := List.count_pos_iff.mpr hr1
  have := List.count_pos_iff.mpr hr2
  have even (t) (ht : t ∈ n.groups) : parityOver t [i,j].contains = false := by
    rw [parityOver_filter145,← count_over_subset (show [i,j].Nodup by simp [hn])]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,decide_eq_false_iff_not]
    rcases List.mem_cons.mp (perm.mem_iff.mp ht) with rfl | hm
    · omega
    have hz (k) (hk : (n.groups.erase r).flatten.count k = 0) : t.count k = 0 :=
      List.count_eq_zero.mpr fun e => List.count_eq_zero.mp hk (List.mem_flatten.mpr ⟨_,hm,e⟩)
    rw [hz i (by omega),hz j (by omega)]
    decide
  refine ⟨fun _ hr => even _ (List.mem_append_left _ (List.mem_append_left _ hr)),?_⟩
  intro g hg
  have he := even [g.a,g.b] (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨g,hg,rfl⟩)))
  simp only [parityOver,List.foldr_cons,List.foldr_nil,Bool.xor_false] at he
  have ne (k) (hk : k ∈ n.X) : g.dst ≠ k :=
    fun e => hc.sep (List.mem_append_left _ hk) (mem_ids.mpr ⟨_,hg,e⟩)
  refine ⟨by rw [he]; simp [ne _ hi,ne _ hj],?_⟩
  intro hc
  have eq := bxor_false145 he
  rw [← eq, and_self]
  apply Bool.eq_false_iff.mpr
  intro e
  have e' := eq.symm.trans e
  simp only [List.contains_iff_mem,List.mem_cons,List.mem_nil_iff,or_false] at e e'
  apply ha
  refine ⟨_,hg,hc,?_⟩
  rcases e with e | e
  · exact .inl e.symm
  rcases e' with e' | e'
  · exact .inr e'.symm
  have ht : [g.a,g.b] ∈ n.groups := List.mem_append_left [[n.o]] (List.mem_append_right n.R
    (List.mem_map.mpr ⟨g,hg,rfl⟩ : [g.a,g.b] ∈ n.G.map (fun g => [g.a,g.b])))
  have hh : [g.a,g.b].count j ≤ n.groups.flatten.count j := by
    rw [(List.perm_cons_erase ht).flatten.count_eq,List.flatten_cons,List.count_append]
    exact Nat.le_add_right _ _
  rw [n.group_count hj,dj,e,e'] at hh
  simp at hh

theorem Equality.no_contact (h : Equality σ n a) (hp : 18 ≤ phi11 σ)
    (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length) (hi : i ∈ n.X) (hj : j ∈ n.X)
    (hd : Direct σ u (a i) (a j)) (ha : ¬AndInput n i) : ¬Contact n i j := by
  intro c
  obtain ⟨di,_⟩ := h.direct_once hp hi hj hd
  obtain ⟨dj,_⟩ := h.direct_once hp hj hi hd.swap
  have ne : i ≠ j := fun e => hd.mobile.distinct.2.2 (congrArg a e)
  obtain ⟨z,hz,hj',hi',hr⟩ := hd.turn.right
  apply hd.rel.not_free
  apply balanced_free h.fit.inst
  apply h.balanced_of_symmetry (by omega) hk
  refine ⟨z,hz,fun e => by rw [e] at hi'; contradiction,_,c.private_labels h.fit.run.chain hi hj ne di dj ha,?_⟩
  intro t ht
  by_cases ei : t = i
  · simp [ei,hi']
  by_cases ej : t = j
  · simp [ej,hj']
  have inj {r} (hm : r ∈ n.X) := h.reads.injective h.opt (nonconstant h.inst (by omega)) ht hm
  simp [ei,ej,hr _ (real_of_mem h.inst (h.reads _ ht).1) (fun e => ej (inj hj e)) (fun e => ei (inj hi e))]

#print axioms Equality.no_contact

end KnuthNet
