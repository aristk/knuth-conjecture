import KnuthConjecture.Network.BranchPrice

set_option autoImplicit false

/-! # A four-unit comparison and the unique lost coordinate -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {i j k v w t u p : Nat} {b : Bool} {z x y : Bits} {W : List Nat}

structure Comparison (σ τ : State145) (v w p : Nat) (b : Bool) : Prop extends
    Face σ τ (xor11 v w) b where
  left : v ∈ σ.Re
  right : w ∈ σ.Re
  pivot : p ∈ σ.Fp
  different : σ.dir p v ≠ σ.dir p w
  chart : τ = cut11 σ (xor11 v w) p b
  price : phi11 τ = phi11 σ - 4
  lost : w ∉ τ.Re

namespace Comparison
variable (h : Comparison σ τ v w p b)
include h

theorem ne : v ≠ w := fun e => h.different (congrArg (σ.dir p) e)

theorem rank : τ.Fp.length + 1 = σ.Fp.length := by
  rw [h.chart]
  exact cut_dim11 _ h.pivot b

theorem length : τ.Re.length + 1 = σ.Re.length := by
  have he := h.price
  rw [phi11,phi11,h.inst.noAux,h.clean.noAux] at he
  have := h.rank
  omega

theorem perm : σ.Re.Perm (w :: τ.Re) := by
  have nd := List.nodup_cons.mpr ⟨h.lost,h.clean.normal.Renodup⟩
  apply List.Perm.symm
  apply perm_of_nodup_subset145 _ _ nd
  · intro j hj
    exact (List.mem_cons.mp hj).elim (fun e => e.symm ▸ h.right) (h.old _)
  rw [List.length_cons,h.length]
  exact Nat.le_refl _

theorem real (k) : k ∈ τ.Re ↔ k ∈ σ.Re ∧ k ≠ w :=
  ⟨fun e => ⟨h.old _ e,fun he => h.lost (he ▸ e)⟩,fun e =>
    (List.mem_cons.mp (h.perm.mem_iff.mp e.1)).resolve_left e.2⟩

theorem kept : v ∈ τ.Re := (h.real _).mpr ⟨h.left,h.ne⟩

theorem same : Same τ.Dom (coord v) (coord w) :=
  ⟨b,fun _ hx => ((h.dom _).mp hx).2⟩

theorem equal (hx : τ.Dom x) : signBit σ x v = signBit σ x w := by
  have hc := h.clean
  rw [h.chart] at hc hx
  have hh : PairAt σ (xor11 v w) v w := ⟨h.left,h.right,fun _ _ => rfl⟩
  apply Classical.byContradiction
  intro hn
  obtain ⟨hm,hz⟩ := (mem_cancel_iff h.inst h.pivot).mp
    ((hh.cancels h.inst h.pivot (bne_iff_ne.mpr h.different) hx).mpr hn)
  exact hz (real_of_mem hc hm)

theorem constant : bias τ % 3 = bias σ % 3 := by
  let P := sc11 σ v w p b
  have hi := inst11_of_inst37 h.inst
  have hs := sect145_pre hi.pre (xor11 v w) h.pivot b
  have hf : P.Re.filter (fun j => form P j == zerosM145 P.Fp.length) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    obtain ⟨hk,he⟩ := List.mem_filter.mp hk
    have hz : zeroCol145 P.Fp P.dir k = true := (zeroCol_true145 _ _ _).mpr
      (map_eq_zeros145 (fun q => P.dir q k) P.Fp (beq_iff_eq.mp he))
    by_cases e : k = w
    · subst k
      have hh : PairAt σ (xor11 v w) v w := ⟨h.left,h.right,fun _ _ => rfl⟩
      exact Bool.false_ne_true ((hh.swap.survives h.inst h.pivot (bne_iff_ne.mpr h.different)).symm.trans hz)
    have hr := h.clean.normal.realSub _ ((h.real _).mpr ⟨hk,e⟩)
    rw [h.chart] at hr
    exact Bool.false_ne_true (((mem_nz145 P _).mp ((mem_reps145 P _).mp hr).1).2.symm.trans hz)
  rw [h.chart]
  change spec (clean145 P) (zerosM145 P.Fp.length) % 3 = _
  rw [clean_coef hs (mem_allMasks_iff145.mpr (length_zerosM145 _)),bias,c0 hi]
  unfold spec coef37
  rw [hf]
  simp [sect145]

theorem balanced : Balanced τ ↔ Balanced σ := by
  constructor
  · intro hb
    obtain ⟨z,hz,hf⟩ := balanced_flip (inst11_of_inst37 h.clean) hb
    refine balanced_of_shift (inst11_of_inst37 h.inst) (h.constant.symm.trans hb.1)
      (Shift.lift hz h.sub.dom) ?_
    intro k hk
    rcases List.mem_cons.mp (h.perm.mem_iff.mp hk) with rfl | hk
    · exact (h.same.shift hz).symm.trans (hf _ h.kept)
    exact hf _ hk
  intro hb
  obtain ⟨z,hz,hf⟩ := balanced_flip (inst11_of_inst37 h.inst) hb
  exact balanced_of_shift (inst11_of_inst37 h.clean) (h.constant.trans hb.1)
    (h.on_plane hz (by simp [xor11,hf _ h.left,hf _ h.right])) (fun _ e => hf _ (h.old _ e))

theorem inside (hr : Relates τ [u,i,j]) : v ∉ [u,i,j] := by
  intro hm
  have h0 {t r k} (hrel : Relates τ [t,r,k]) (ht : t = v) : False := by
    subst t
    exact h.ne (h.singleton hrel h.right h.same.symm).symm
  rcases List.mem_cons.mp hm with e | hm
  · exact h0 hr e.symm
  rcases List.mem_cons.mp hm with e | hm
  · exact h0 (hr.perm (.swap _ _ _)) e.symm
  exact h0 (hr.perm (((List.Perm.swap _ _ _).cons _).trans (.swap _ _ _)))
    (List.mem_singleton.mp hm).symm


theorem signs (ht : t ∈ τ.Re) (nt : t ≠ v) : τ.sign t = σ.sign t := by
  let P := sc11 σ v w p b
  have hr := h.clean.normal.realSub _ ht
  rw [h.chart] at hr ⊢
  obtain ⟨hm,he⟩ := (mem_reps145 P t).mp hr
  obtain ⟨ht',hz⟩ := (mem_nz145 P t).mp hm
  have eq : mem145 P t = [t] := by
    refine filter_single37 _ _ t h.inst.normal.Renodup (h.old _ ht) (by simp [hz,he]) ?_
    intro k hk nk
    obtain ⟨_,hh⟩ := rep_colEq145 P (h.inst.normal.realSub _ hk)
    apply Bool.eq_false_iff.mpr
    intro e
    have ee : rep145 P k = t := by simpa using (Bool.and_eq_true _ _).mp e |>.2
    rw [ee] at hh
    have same : Same τ.Dom (coord k) (coord t) :=
      same_of_col (inst11_of_inst37 h.clean) (by rw [h.chart];exact hh)
    have ht' := h.clean.normal.realSub _ ht
    by_cases kw : k = w
    · subst k
      exact nt ((same.symm.trans h.same.symm).name (inst11_of_inst37 h.clean) ht'
        (h.clean.normal.realSub _ h.kept))
    exact nk (same.name (inst11_of_inst37 h.clean) (h.clean.normal.realSub _ ((h.real _).mpr ⟨hk,kw⟩)) ht')
  change decide (mcoef145 P t % 3 = 2) = _
  rw [mcoef145,eq]
  simp [gam145,kappa145,he,coeff145,show P.sign = σ.sign from rfl]
  cases σ.sign t <;> decide

theorem opp {x : Bits} (hb : xor11 v w x = !b) :
    signBit σ x v ≠ signBit σ x w := by
  have ne : xor11 v w x ≠ xor11 v w τ.x0 := by rw [hb,((h.dom _).mp (base τ)).2];simp
  intro eq
  have he := h.equal (base τ)
  have : xor (signBit σ x v) (signBit σ τ.x0 v) = xor (signBit σ x w) (signBit σ τ.x0 w) :=
    by rw [eq,he]
  unfold signBit xorDir at this
  rw [xor_exchange,Bool.xor_self,Bool.false_xor,xor_exchange,Bool.xor_self,Bool.false_xor] at this
  exact ne (by unfold xor11; exact bxor_false145 (by rw [xor_exchange,this,Bool.xor_self]))

#print axioms balanced
#print axioms signs

end Comparison
end KnuthChart
