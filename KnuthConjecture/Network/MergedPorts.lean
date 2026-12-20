import KnuthConjecture.Network.ReadTriangle

set_option autoImplicit false

/-! # A new triangle cannot survive a single transmission -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n m k : Net} {a : Nat → Nat} {W : List Nat} {u q s i j t : Nat}
  {f : Wiring} {g : Box}

theorem Projected.primary (h : Projected τ n m k a q f) (hi : i ∈ k.X) :
    i ∈ n.X ∧ q ≠ i := by
  rw [h.inputs,h.trace.inputs] at hi
  obtain ⟨hi,ne⟩ := mem_omit.mp hi
  exact ⟨hi,Ne.symm (by simpa using ne)⟩

theorem Projected.unread (h : Projected τ n m k a q f) (ht : t ∉ k.X.map a) (hn : t ≠ a q) :
    t ∉ n.X.map a := by
  rintro hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  apply ht
  rw [h.inputs,h.trace.inputs]
  exact List.mem_map.mpr ⟨_,mem_omit.mpr ⟨hi,fun e => hn (congrArg a (List.mem_singleton.mp e))⟩,rfl⟩

namespace ReadTriangle

variable (h : ReadTriangle σ n a W u q s)
include h

theorem contact (hs : Merged σ τ W u (a q) (a s)) (p : Projected τ n m k a q f)
    (hn : ¬HasDirect σ) (hm : Mounted τ k a t i j) : Contact n q i := by
  apply Classical.byContradiction
  intro nc
  obtain ⟨g,hg,hc,hi,hj⟩ := hm.shared
  have hp := h.big
  have ht := hs.price
  have hi' : i ∈ m.X := p.inputs ▸ hm.left
  have hj' : j ∈ m.X := p.inputs ▸ hm.right
  have di := (p.degree i hm.left).symm.trans hm.first
  have dj := (p.degree j hm.right).symm.trans hm.second
  have hg' : g ∈ m.G := p.gates ▸ hg
  have diff := h.opt.different (nonconstant h.inst (by omega))
  obtain ⟨b,hb,hc',hi'',eq⟩ := p.trace.original h.fit.run.chain h.basic diff p.zero hi' di
    hg' hc hi nc
  have inside := hs.inside hm.direct.rel
  have ht' := inside (by simp : t ∈ [t,a i,a j])
  have hiw := inside (by simp : a i ∈ [t,a i,a j])
  obtain ⟨R,hr⟩ := hm.direct.rel.remainder
  have rd : DirectRead τ k a R t i j :=
    ⟨p.eq,by omega,h.smaller_index hs,hm.left,hm.right,hm.direct,hr⟩
  have lt : 6 < σ.Re.length := by
    obtain ⟨L,hl⟩ := hm.direct.rel.split inside
    have := h.perm.length_eq
    have := hl.length_eq
    have len := phi_le h.fit.inst
    rw [phi11,h.inst.noAux] at hp len
    simp only [List.length_cons] at *
    by_cases ne : σ.Re.length = σ.Fp.length
    · exact (hs.rel.not_free (independent_free h.inst ne)).elim
    by_cases ne' : σ.Re.length = σ.Fp.length + 1
    · exact (hn ⟨_,_,_,hs.rel.direct_one h.inst ne'⟩).elim
    omega
  obtain ⟨x,y,hx,hy,ek,neq,rest⟩ := hs.sensitive hn hm.direct lt
  have hno := p.unread hm.unread (hs.disjoint ht').2.1
  have unchanged (l) (hl : l ∈ n.X) (he : l ≠ j) : n.v x l = n.v y l := by
    apply (h.reads _ hl).2.agree hx hy
    exact rest _ (h.read_real (List.mem_map_of_mem hl))
      (fun e => hno (List.mem_map.mpr ⟨_,hl,e⟩)) (fun e => he
        (h.reads.injective h.opt (nonconstant h.inst (by omega)) hl (p.primary hm.right).1 e))
  have ch := p.trace.routed_change h.fit.run diff p.zero hj' dj hg' hj hx hy
    (unchanged _ h.left (p.primary hm.right).2)
    (fun l hl => unchanged _ (mem_omit.mp (p.trace.inputs ▸ hl)).1) neq
  rw [← eq] at ch
  obtain ⟨d,hblock⟩ := Box.blocked_value (h.fit.run.sound _ hb) hc' hi''
  have ne : n.v x i ≠ d := by
    intro e
    exact ch (hblock.eq ⟨hx,e⟩ ⟨hy,(unchanged _ (p.primary hm.left).1 rd.ne).symm.trans e⟩)
  apply rd.transmits hg hi
  rw [Net.port,p.value,p.trace.val,← eq]
  apply hblock.restrict
  rintro z ⟨hz,ez⟩
  refine ⟨hs.cut.sub _ hz,?_⟩
  have e : x (a i) ≠ z (a i) := by
    intro eh
    have hh := (signBit_eq σ (a i)).mpr eh
    rw [ek] at hh
    have ez' : signBit σ z (a i) = triple τ t (a i) (a j) := by
      simpa only [signBit,xorDir,hs.signs _ hiw] using ez
    rw [ez'] at hh
    simp at hh
  have e' : n.v x i ≠ n.v z i := fun e' =>
    e ((h.reads _ (p.primary hm.left).1).2.symm.agree hx (hs.cut.sub _ hz) e')
  exact (Bool.eq_not_of_ne e'.symm).trans (Bool.eq_not_of_ne ne.symm).symm

theorem free_after (hs : Merged σ τ W u (a q) (a s))
    (ip : Below PortStep σ) (hn : ¬HasDirect σ) : TriangleFree τ := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨m,k,f,p⟩ := h.project hs
  obtain ⟨t,_,_,hr⟩ := exists_triple hs.clean bad
  obtain ⟨_,i,j,hm,_⟩ := ip τ hs.clean (by have := hs.rank; omega) k a p.eq
    _ (hr.real t List.mem_cons_self) hr.not_isolated
  obtain ⟨hi,ni⟩ := p.primary hm.left
  obtain ⟨hj,nj⟩ := p.primary hm.right
  have ne : i ≠ j := fun e => hm.direct.mobile.distinct.2.2 (congrArg a e)
  exact (h.contact hs p hn hm).single h.fit.run h.left hi hj
    (by simp [ni,nj,ne]) h.once (h.contact hs p hn hm.swap)

#print axioms free_after

end ReadTriangle
end KnuthNet
