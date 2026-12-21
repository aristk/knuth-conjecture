import KnuthConjecture.Network.InnerKernel

set_option autoImplicit false

/-! # Choosing the smaller support leaves a free column in the other row -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

variable {U Z W : List Nat} {v : Row} {L H : Rows} {o : Nat}

namespace InnerFace
variable (h : InnerFace σ n a q l g i j r s K t p b I J)
include h


theorem smaller (h' : InnerFace σ n a q l g j i s r K u o d L H)
    (hs : s.Perm [j,x,y]) (xm : x ∈ I.flatten) (ym : y ∈ I.flatten) :
    L.length < I.length := by
  have sq := h.opt.run.lin.square
  have nd := (List.nodup_append.mp (h'.rows.perm.nodup_iff.mp sq.rows)).1
  have xn : x ∈ s := hs.mem_iff.mpr (by simp)
  have yn : y ∈ s := hs.mem_iff.mpr (by simp)
  have ne := hs.nodup_iff.mp (h.basic.normal.distinct _ h.ends.right.row)
  simp at ne
  have xi : x ≠ i := fun e => h'.out (List.mem_flatten.mpr ⟨_,h'.inside,e ▸ xn⟩)
  have yi : y ≠ i := fun e => h'.out (List.mem_flatten.mpr ⟨_,h'.inside,e ▸ yn⟩)
  have sub (v) (hv : v ∈ L.erase s) : v ∈ I.erase r := by
    have vl := List.mem_of_mem_erase hv
    have vr : v ≠ r := fun e => h'.out (List.mem_flatten.mpr ⟨_,vl,e.symm ▸ h.ends.left.mem⟩)
    rw [List.mem_erase_of_ne vr]
    apply Classical.byContradiction
    intro no
    obtain ⟨z,hz,he⟩ := sq.solve (fun w => decide (w = v))
    obtain ⟨c,hc⟩ := h.constant hz (by
      intro w hw
      rw [he _ (h.rows.row hw),decide_eq_false (fun e : w = v => no (e ▸ hw))])
    have vs : s ≠ v := fun e => nd.not_mem_erase (e ▸ hv)
    have h1 := he s h.ends.right.row
    rw [decide_eq_false vs,par_perm hs] at h1
    change xor (z j) (xor (z x) (xor (z y) false)) = false at h1
    rw [hc _ (h'.inner xn) xm xi,hc _ (h'.inner yn) ym yi,
      Bool.xor_false,Bool.xor_self,Bool.xor_false] at h1
    have h0 := h'.rows.iso z hz
    have rest : parityOver (L.erase v).flatten z = false := par_rows_zero (by
      intro w hw
      exact (he _ (h'.rows.row (List.mem_of_mem_erase hw))).trans
        (decide_eq_false (fun e => nd.not_mem_erase (e ▸ hw))))
    rw [h1,par_rows_perm (List.perm_cons_erase vl),List.flatten_cons,par_append,rest,
      Bool.xor_false,he v (h'.rows.row vl)] at h0
    simp at h0
  apply Nat.lt_of_not_ge
  intro le
  have pp := perm_of_nodup_subset145 _ _ (nd.erase s) sub (by
    rw [List.length_erase_of_mem h.inside,List.length_erase_of_mem h'.inside]; omega)
  have touch (w) (hw : w ∈ s) (nw : j ≠ w) (wi : w ≠ i) : w ∈ r := by
    apply Classical.byContradiction
    intro no
    have hz := support_unit (h'.inner hw)
    have e1 := h.rows.iso _ hz
    have e2 := h'.rows.iso _ hz
    have zr : parityOver r (unitDir w) = false :=
      par_zero (fun t ht => by simp [unitDir,show t ≠ w from fun e => no (e ▸ ht)])
    have zs : parityOver s (unitDir w) = true := by
      rw [par_perm hs]
      rcases (show w = x ∨ w = y by simpa [nw.symm] using hs.mem_iff.mp hw) with rfl | rfl <;>
        simp [parityOver,unitDir,ne,Ne.symm ne.2]
    rw [par_rows_perm (List.perm_cons_erase h.inside),List.flatten_cons,par_append,zr] at e1
    rw [par_rows_perm (List.perm_cons_erase h'.inside),List.flatten_cons,par_append,zs,
      par_rows_perm pp] at e2
    simp [unitDir,wi.symm,nw] at e1 e2
    simp [e1] at e2
  exact ne.2 (h.no_two (touch _ xn ne.1.1 xi) (touch _ yn ne.1.2 yi) xn yn)

theorem exterior_of_pair (hx : x ∈ n.X) (hy : y ∈ n.X) (hs : s.Perm [j,x,y]) :
    x ∉ I.flatten ∨ y ∉ I.flatten := by
  rcases (h.swap.compared hx hy hs).2.1 with e | e | ⟨z,hz⟩
  · exact (h.opt.run.lin.out (h.inner e) hx).elim
  · exact (h.opt.run.lin.out (h.inner e) hy).elim
  obtain ⟨zs,zx,zd⟩ := privateInputs.mem.mp hz
  have zn : z ∉ I.flatten := by
    intro zo
    have zm : z ∈ privateInputs n.X n.R n.P I.flatten := privateInputs.mem.mpr ⟨zo,zx,zd⟩
    have := List.length_pos_of_mem zm
    have := h.sizes
    omega
  have zj := h.opt.run.lin.sep zx h.ends.right.aux
  rcases (show z = x ∨ z = y by simpa [zj] using hs.mem_iff.mp zs) with rfl | rfl
  · exact .inl zn
  exact .inr zn

#print axioms smaller
end InnerFace
end KnuthNet
