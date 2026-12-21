import KnuthConjecture.Network.AuxFace

set_option autoImplicit false

/-! # A hyperplane on which all the original columns stay distinct -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {x y z : Bits}
    {q i j p u v w : Nat} {l t : Sig} {b : Bool} {W : List Nat}

structure FullFace (σ τ : State145) (t : Sig) (b : Bool) : Prop extends Face σ τ t b where
  perm : σ.Re.Perm τ.Re
  signs : ∀ i ∈ τ.Re, τ.sign i = σ.sign i
  constant : bias τ % 3 = bias σ % 3
  rank : τ.Fp.length + 1 = σ.Fp.length

namespace FullFace

theorem cut (hi : Inst37 σ) (ht : TriangleFree σ) (hl : BoolLinearForm t)
    (hp : p ∈ σ.Fp) (ho : t (σ.dir p) = true) (hc : Inst37 (cut11 σ t p b))
    (hprice : cost11 σ t p b = 6) : FullFace σ (cut11 σ t p b) t b := by
  let τ := cut11 σ t p b
  let P := sect145 σ t p b
  have hf : Face σ τ t b := Face.cut hi ht hl hp ho hc
  have hd : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ hp b
  have perm : σ.Re.Perm τ.Re := by
    refine List.Perm.symm (perm_of_nodup_subset145 _ _ hc.normal.Renodup hf.old ?_)
    change phi11 σ - phi11 τ = 6 at hprice
    rw [phi11,phi11,hi.noAux,hf.clean.noAux] at hprice
    omega
  have fresh (i) (he : i ∈ σ.Re) := hc.normal.realSub i (perm.mem_iff.mp he)
  refine ⟨hf,perm,?_,?_,hd⟩
  · intro i he
    have old := hf.old _ he
    obtain ⟨hm,eq⟩ := (mem_reps145 P i).mp (fresh i old)
    have hz := ((mem_nz145 P i).mp hm).2
    have one : mem145 P i = [i] := by
      refine filter_single37 _ _ i hi.normal.Renodup old (by simp [hz,eq]) ?_
      intro j hj ne
      obtain ⟨_,hj'⟩ := (mem_reps145 P j).mp (fresh j hj)
      simp [hj',ne]
    change decide (mcoef145 P i % 3 = 2) = _
    rw [mcoef145,one]
    simp [gam145,kappa145,eq,coeff145,show P.sign = σ.sign from rfl]
    cases σ.sign i <;> decide
  have no : P.Re.filter (fun j => form P j == zerosM145 P.Fp.length) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    obtain ⟨hk,he⟩ := List.mem_filter.mp hk
    have hz : zeroCol145 P.Fp P.dir k = true := (zeroCol_true145 _ _ _).mpr
      (map_eq_zeros145 (fun q => P.dir q k) P.Fp (beq_iff_eq.mp he))
    exact Bool.false_ne_true (((mem_nz145 P _).mp
      ((mem_reps145 P _).mp (fresh _ hk)).1).2.symm.trans hz)
  have hσ := inst11_of_inst37 hi
  change spec (clean145 P) (zerosM145 P.Fp.length) % 3 = _
  rw [clean_coef (sect145_pre hσ.pre t hp b) (mem_allMasks_iff145.mpr (length_zerosM145 _)),bias,c0 hσ]
  unfold spec coef37
  rw [no]
  simp [sect145]

variable (h : FullFace σ τ t b)
include h

theorem lift_balance (hb : Balanced τ) : Balanced σ := by
  obtain ⟨z,hz,hf⟩ := balanced_flip (inst11_of_inst37 h.clean) hb
  exact balanced_of_shift (inst11_of_inst37 h.inst) (h.constant.symm.trans hb.1)
    (Shift.lift hz h.sub.dom) fun _ he => hf _ (h.perm.mem_iff.mp he)

theorem parallel {d : Bool} (k : FullFace σ ρ t d) {L : List Nat} (hr : Relates τ L) :
    Relates ρ L :=
  ⟨hr.nd,fun _ e => k.perm.mem_iff.mp (h.old _ (hr.real _ e)),fun _ hp =>
    hr.direction (h.on_plane (Shift.lift (generator ρ hp) k.sub.dom) (k.zero (generator ρ hp)))⟩

theorem opposite (k : FullFace σ ρ t (!b)) (hr : Relates τ [u,i,j]) :
    triple ρ u i j = !triple τ u i j := by
  have hs := h.parallel k hr
  have hx := k.sub.dom _ (base ρ)
  have hk := k.sign_phase hs (fun _ e => k.signs _ (hs.real _ e)) hx
  rw [h.sign_phase hr (fun _ e => h.signs _ (hr.real _ e)) hx,
    ((k.dom _).mp (base ρ)).2] at hk
  simpa using hk.symm

end FullFace

#print axioms FullFace.cut
#print axioms FullFace.opposite
end KnuthChart
