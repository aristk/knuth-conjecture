import KnuthConjecture.Network.PrivateShape

set_option autoImplicit false

/-! # The homogeneous solutions on a minimal isolating block -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

variable {U Z W : List Nat} {v : Row} {L H : Rows} {o : Nat}

namespace InnerFace
variable (h : InnerFace σ n a q l g i j r s K t p b I J)
include h


theorem tight_sizes (hm : Minor n.Y I J U Z) (hi : i ∈ U) :
    (places n.X I).length + 1 = I.length ∧ (boundary Z I).length = 1 ∧
    (places n.X I).Nodup := by
  have lin := ((Simplifies.refl h.opt.run.lin h.opt.run.holds).perm h.rows.perm).lin
  have hc : (places n.X I).length + 2 * I.length + 2 * (boundary Z I).length ≤
      I.flatten.length + 1 := inverse_count lin h.rows.iso hm hi
  obtain ⟨len,pr,le⟩ := h.sizes
  have pos (d) (hd : Discount n.X I d) : I.length + d ≤
      (places n.X I).length + (boundary Z I).length := by
    have := h.positive h.rows.perm h.rows.iso hi hm hd
    rw [h.rows.allowance_eq,h.ends.left.degree,pr] at this
    omega
  have := pos 0 (.inl rfl)
  refine ⟨by omega,by omega,?_⟩
  apply Classical.byContradiction
  intro hn
  have := pos 1 (.inr ⟨rfl,.inl hn⟩)
  omega

theorem term (hv : v ∈ I) : ∃ w x y, v.Perm [w,x,y] ∧ (w = i ∨ w ∈ n.X) ∧
    x ∈ n.Y ∧ y ∈ n.Y ∧ x ≠ i ∧ y ≠ i := by
  have lin := (Simplifies.refl h.opt.run.lin h.opt.run.holds).perm h.rows.perm
  obtain ⟨U,Z,hm,hi⟩ := h.rows.iso.minor lin.lin.square h.rows.aux
  have hl := (h.tight_sizes hm hi).1
  have len : v.length = 3 := by
    by_cases e : v = r
    · exact e.symm ▸ h.len
    exact (h.thin hv e).1
  have hp : ∃ w ∈ v, w = i ∨ w ∈ n.X := by
    by_cases e : v = r
    · exact ⟨_,e.symm ▸ h.ends.left.mem,.inl rfl⟩
    apply Classical.byContradiction
    intro hn
    have eq (a : Row) (ha : a ∈ I) (hn : ∀ u ∈ a, u ∉ n.X) :
        (places n.X I).length = (places n.X (I.erase a)).length := by
      have hh : a.filter n.X.contains = [] := List.eq_nil_iff_forall_not_mem.mpr (by
        intro u hu
        obtain ⟨ua,ux⟩ := List.mem_filter.mp hu
        exact hn u ua (List.contains_iff_mem.mp ux))
      unfold places
      rw [((List.perm_cons_erase ha).flatten.filter _).length_eq,
        List.flatten_cons,List.filter_append,hh,List.nil_append]
    have hr := List.perm_cons_erase h.inside
    have hv' := (List.mem_erase_of_ne e).mpr hv
    have he := List.perm_cons_erase hv'
    have hh : v.filter n.X.contains = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro u hu
      obtain ⟨ua,ux⟩ := List.mem_filter.mp hu
      exact hn ⟨_,ua,.inr (List.contains_iff_mem.mp ux)⟩)
    rw [eq r h.inside (fun _ z => h.opt.run.lin.out (h.inner z)),hr.length_eq,
      List.length_cons] at hl
    unfold places at hl
    rw [(he.flatten.filter _).length_eq,List.flatten_cons,List.filter_append,hh,List.nil_append,
      he.length_eq,List.length_cons] at hl
    obtain ⟨_,hd,x,xx,xh,y,yy,yh,ne⟩ := primary_pair (I := (I.erase r).erase v)
      (X := n.X) (fun _ d => h.basic.normal.distinct _ (h.rows.row
        (List.mem_of_mem_erase (List.mem_of_mem_erase d)))) (by omega)
    exact ne (h.unique (List.mem_of_mem_erase (List.mem_of_mem_erase hd)) xh yh xx yy)
  obtain ⟨w,hw,ha⟩ := hp
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos
    (show 0 < (v.erase w).length by rw [List.length_erase_of_mem hw,len]; decide)
  have nd := h.basic.normal.distinct _ (h.rows.row hv)
  have ne : w ≠ x := fun e => nd.not_mem_erase (e ▸ hx)
  obtain ⟨y,hy⟩ := three_perm len hw (List.mem_of_mem_erase hx) ne
  have hd := hy.nodup_iff.mp nd
  simp at hd
  have aux (z) (hz : z ∈ v) (nz : w ≠ z) : z ∈ n.Y ∧ z ≠ i := by
    rcases ha with rfl | ha
    · have eq := h.ends.left.only (h.rows.row hv) hw
      exact ⟨h.inner (eq ▸ hz),nz.symm⟩
    have hu := h.opt.run.lin.rows _ (h.rows.sub (List.mem_flatten.mpr ⟨_,hv,hz⟩))
    exact ⟨(List.mem_append.mp hu).resolve_left (fun hx => nz (h.unique hv ha hx hw hz)),
      fun e => h.opt.run.lin.out (h.inner ((h.ends.left.only (h.rows.row hv) (e ▸ hz)) ▸ hw)) ha⟩
  obtain ⟨ax,nx⟩ := aux x (by simp [hy.mem_iff]) hd.1.1
  obtain ⟨ay,ny⟩ := aux y (by simp [hy.mem_iff]) hd.1.2
  exact ⟨_,_,_,hy,ha,ax,ay,nx,ny⟩

/-- The non-private columns occurring in I have just one common degree
of freedom when the primary inputs are zero. -/
theorem constant {z : Bits} (hz : Supported n.Y z)
    (he : ∀ a ∈ I, parityOver a z = false) :
    ∃ c, ∀ x ∈ n.Y, x ∈ I.flatten → x ≠ i → z x = c := by
  have lin := (Simplifies.refl h.opt.run.lin h.opt.run.holds).perm h.rows.perm
  obtain ⟨U,Z,hm,hi⟩ := h.rows.iso.minor lin.lin.square h.rows.aux
  let C := U ++ boundary Z I
  have mem (u) : u ∈ C ↔ u ∈ n.Y ∧ u ∈ I.flatten := by
    rw [hm.1.mem_iff,List.mem_append]
    simp only [List.mem_append,boundary.mem]
    exact ⟨fun e => e.elim (fun t => ⟨.inl t,hm.2.2.1 _ t⟩)
      (fun t => ⟨.inr t.1,t.2⟩), fun e => e.1.imp_right (fun b => ⟨b,e.2⟩)⟩
  have cnd : C.Nodup :=
    (hm.1.nodup_iff.mp lin.lin.square.cols).sublist (List.filter_sublist.append_left U)
  have hc : C.length = I.length + 1 := by
    rw [show C = U ++ boundary Z I from rfl,List.length_append,hm.2.1,(h.tight_sizes hm hi).2.1]
  obtain ⟨_,W,hm'⟩ := ((lin.perm List.perm_append_comm).lin.square).minor
  have sw := hm'.2.2.2
  have sub : W ⊆ C := fun u e =>
    (mem u).mpr ⟨hm'.1.mem_iff.mpr (List.mem_append_right _ e),sw.det.mem e⟩
  obtain ⟨w,hw,wn⟩ : ∃ w ∈ C, w ∉ W := by
    apply Classical.byContradiction
    intro hn
    have := nodup_length_le145 _ W cnd (fun u e => Classical.byContradiction (fun g => hn ⟨u,e,g⟩))
    have := sw.size
    omega
  have pp := perm_of_nodup_subset145 (w::W) C (List.nodup_cons.mpr ⟨wn,sw.cols⟩)
    (fun u e => (List.mem_cons.mp e).elim (fun h => h ▸ hw) (fun h => sub h))
    (by rw [hc,List.length_cons,sw.size]; exact Nat.le_refl _)
  let y (x : Nat) := if x ∈ C then z x else false
  let a (x : Nat) := if x ∈ C ∧ x ≠ i then z w else false
  have zi : z i = false := (h.rows.iso z hz).symm.trans (par_rows_zero he)
  have eq : y = a := by
    apply sw.det.eq
    · intro u e
      by_cases t : u ∈ C
      · have : u = w := (List.mem_cons.mp (pp.mem_iff.mpr t)).resolve_right e
        subst u
        by_cases f : w = i
        · simp [y,a,f,zi]
        simp [y,a,hw,f]
      simp [y,a,t]
    intro v hv
    have ya : parityOver v y = parityOver v z := by
      apply par_congr
      intro u hu
      by_cases e : u ∈ n.Y
      · exact ite_eq_left ((mem u).mpr ⟨e,List.mem_flatten.mpr ⟨_,hv,hu⟩⟩)
      simp [y,hz _ e]
    rw [ya,he v hv]
    obtain ⟨t,x,b,hp,ht,ax,ab,nx,nb⟩ := h.term hv
    have e : a t = false := by
      rcases ht with rfl | ht
      · simp [a]
      have htc : t ∉ C := fun e => h.opt.run.lin.avoid ht ((mem _).mp e).1
      simp [a,htc]
    have xm := (mem x).mpr ⟨ax,List.mem_flatten.mpr ⟨_,hv,hp.mem_iff.mpr (by simp)⟩⟩
    have bm := (mem b).mpr ⟨ab,List.mem_flatten.mpr ⟨_,hv,hp.mem_iff.mpr (by simp)⟩⟩
    rw [par_perm hp]
    change false = xor (a t) (xor (a x) (xor (a b) false))
    rw [e]
    simp [a,xm,bm,nx,nb]
  refine ⟨z w,fun x hx he ne => ?_⟩
  simpa [y,a,(mem x).mpr ⟨hx,he⟩,ne] using congrFun eq x

#print axioms constant

end InnerFace
end KnuthNet
