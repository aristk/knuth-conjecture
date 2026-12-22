import KnuthConjecture.Network.SevenPrivate

set_option autoImplicit false

/-! # A product with a private variable forces two disjoint pairs -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {k : Int} {P R : Extra} {L T S : List Nat} {x y i j a b d : Nat} {e : Bool}

theorem Extra.short (nd : [x,y,a,b,d].Nodup) (h : P.vars.Perm [x,y]) :
    P.word x y a b d = pairWord P.phase := by
  have has (i) : P.has i = true ↔ i = x ∨ i = y := by
    rw [Extra.has,List.contains_iff_mem,h.mem_iff]
    simp
  simp at nd
  have off (i) (ha : x ≠ i) (hb : y ≠ i) : P.has i = false :=
    Bool.eq_false_iff.mpr (fun e => (has i).mp e |>.elim (Ne.symm ha) (Ne.symm hb))
  rw [Extra.word,(has x).mpr (.inl rfl),(has y).mpr (.inr rfl),
    off a nd.1.2.1 nd.2.1.1,off b nd.1.2.2.1 nd.2.1.2.1,off d nd.1.2.2.2 nd.2.1.2.2]
  rfl

theorem Problem.separate (h : Problem k L P R) (sep : Separate L P R) : Split k L P R := by
  obtain ⟨x,y,T,pm,l,ny⟩ := sep
  obtain ⟨a,b,d,ord,ab,bd⟩ := h.sort pm R
  have lab := pm.trans ((ord.cons _).cons _)
  have short := Extra.short (lab.nodup_iff.mp h.nd) l
  have right := h.right.order h.nd lab
  have size := h.right.size
  rw [right.length_eq] at size
  have ra : R.has a = true := by
    apply Classical.byContradiction
    intro no
    have nb := mt ab no
    have nd := mt bd nb
    cases hr : R.has x <;> simp [hr,ny,no,nb,nd] at size
  have cheap := (h.display lab).1
  rw [short,show R.word x y a b d = nextWord R.phase (R.has x) (R.has b) (R.has d)
    by simp only [Extra.word,ny,ra,nextWord]] at cheap
  have rd : R.has d = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    rw [bd yes,yes] at cheap
    exact long_tail cheap
  rw [rd] at cheap
  cases hx : R.has x
  · have hb : R.has b = true := by
      apply Classical.byContradiction
      intro no
      simp [hx,ny,ra,no,rd] at size
    rw [hx,hb] at cheap
    exact ⟨_,_,_,_,_,lab,l,by simpa [hx,ny,ra,hb,rd] using right,balanced cheap⟩
  rw [hx] at cheap
  cases hb : R.has b
  · rw [hb] at cheap
    exact (short_cross cheap).elim
  rw [hb] at cheap
  exact (long_cross cheap).elim

#print axioms Problem.separate

end KnuthNet.Seven
