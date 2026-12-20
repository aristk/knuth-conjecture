import KnuthConjecture.Network.SignVariation

set_option autoImplicit false

/-! # The affine plane fixed by a sign -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ τ : State145} {i j u k r : Nat} {b : Bool} {z : Bits} {l : Signal11}

def SignCut (σ τ : State145) (i : Nat) (b : Bool) : Prop :=
  ∀ x, τ.Dom x ↔ σ.Dom x ∧ signBit σ x i = b

namespace SignCut

variable (h : SignCut σ τ i b)
include h

theorem sub (x) (hx : τ.Dom x) : σ.Dom x := ((h _).mp hx).1

theorem shift : Shift τ z ↔ Shift σ z ∧ z i = false := by
  constructor
  · intro hz
    have eq := (signBit_eq σ i).mp (((h _).mp (dom_translate (base τ) hz)).2.trans
      ((h _).mp (base τ)).2.symm)
    exact ⟨hz.lift h.sub,Bool.xor_right_inj.mp (eq.trans (Bool.xor_false _).symm)⟩
  rintro ⟨hz,he⟩
  obtain ⟨hx,hh⟩ := (h _).mp (base τ)
  exact Shift.of_dom (base τ) ((h _).mpr ⟨dom_translate hx hz,by
    simp [signBit,xorDir,he] at hh ⊢
    exact hh⟩)

theorem lift (hl : BoolLinearForm l) (hv : ∀ z, Shift τ z → l z = false) :
    (∀ z, Shift σ z → l z = false) ∨ ∀ z, Shift σ z → l z = z i := by
  apply Classical.or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨z,hz,he⟩ : ∃ z, Shift σ z ∧ l z = true := by
    apply Classical.byContradiction
    exact fun e => hn fun _ hm => Bool.eq_false_iff.mpr fun eq => e ⟨_,hm,eq⟩
  have hi : z i = true := by
    cases e : z i
    · exact (Bool.false_ne_true ((hv z (h.shift.mpr ⟨hz,e⟩)).symm.trans he)).elim
    rfl
  intro w hw
  cases eq : w i
  · exact hv _ (h.shift.mpr ⟨hw,eq⟩)
  have := hv (xorDir w z) (h.shift.mpr ⟨hw.add hz,by simp [xorDir,eq,hi]⟩)
  rw [hl.map_xor,he] at this
  exact bxor_false145 this

theorem other (hi : Inst37 σ) (hm : i ∈ σ.Re) :
    ∃ z, Shift σ z ∧ z i = true ∧ ∀ x, τ.Dom x →
      σ.Dom (xorDir x z) ∧ signBit σ (xorDir x z) i = !b := by
  obtain ⟨p,hp,ho⟩ := hi.normal.nonzero i (hi.normal.realSub i hm)
  refine ⟨_,generator σ hp,ho,?_⟩
  intro x hx
  obtain ⟨hx,he⟩ := (h _).mp hx
  exact ⟨dom_translate hx (generator σ hp),by rw [← he]; simp [signBit,xorDir,ho]⟩

theorem nz (hi : Inst37 σ) (hm : i ∈ σ.Re) (hk : k ∈ σ.Re) (he : k ≠ i) :
    ∃ z, Shift τ z ∧ z k = true := by
  apply Classical.byContradiction
  intro hn
  rcases h.lift (coordinateEvaluation_boolLinear k)
    (fun z hz => Bool.eq_false_iff.mpr fun e => hn ⟨_,hz,e⟩) with hh | hh
  · obtain ⟨p,hp,ho⟩ := hi.normal.nonzero _ (hi.normal.realSub _ hk)
    exact Bool.false_ne_true ((hh _ (generator σ hp)).symm.trans ho)
  obtain ⟨p,hp,ho⟩ := (inst11_of_inst37 hi).distinct _ (hi.normal.realSub _ hk)
    _ (hi.normal.realSub _ hm) he
  exact ho (hh _ (generator σ hp))

theorem sep (hi : Inst37 σ) (hk : k ∈ σ.Re) (hr : r ∈ σ.Re) (he : k ≠ r)
    (hn : ¬PairAt σ (input11 i) k r) : ∃ z, Shift τ z ∧ z k ≠ z r := by
  apply Classical.byContradiction
  intro hm
  rcases h.lift (boolLinear_pair114 k r) (by
    intro z hz
    have hh : z k = z r := Classical.byContradiction fun e => hm ⟨_,hz,e⟩
    rw [hh,Bool.xor_self]) with hh | hh
  · obtain ⟨p,hp,ho⟩ := (inst11_of_inst37 hi).distinct _ (hi.normal.realSub _ hk)
      _ (hi.normal.realSub _ hr) he
    exact ho (bxor_false145 (hh _ (generator σ hp)))
  exact hn ⟨hk,hr,fun _ hp => hh _ (generator σ hp)⟩

theorem phase {x : Bits} (hr : Relates τ [u,j,k]) (hm : [u,j,k] ⊆ σ.Re)
    (hn : ¬Relates σ [u,j,k]) (hx : σ.Dom x) (he : signBit σ x i = !b) :
    parityOver [u,j,k] (signBit σ x) = !parityOver [u,j,k] (signBit σ τ.x0) := by
  rcases h.lift (parityOver_boolLinear [u,j,k]) (fun _ hz => hr.direction hz) with ho | ho
  · exact (hn ⟨hr.nd,fun _ ht => hm ht,fun _ hp => ho _ (generator σ hp)⟩).elim
  have eq := ho _ (difference_direction hx (h.sub _ (base τ)))
  have diff : x i ≠ τ.x0 i := by
    intro e
    have hh := (signBit_eq σ i).mpr e
    rw [he,((h _).mp (base τ)).2] at hh
    simp at hh
  unfold signBit xorDir
  unfold xorDir at eq
  simp only [parityOver_xor] at eq ⊢
  have hh : xor (x i) (τ.x0 i) = true := bne_iff_ne.mpr diff
  change xor _ _ = xor (x i) (τ.x0 i) at eq
  rw [hh] at eq
  rw [Bool.eq_not_of_ne (bne_iff_ne.mp eq),Bool.xor_not]

end SignCut

#print axioms SignCut.phase

end KnuthChart
