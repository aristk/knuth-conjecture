import KnuthConjecture.Network.ComparisonFree

set_option autoImplicit false

/-! # The balanced list left by a freely cancellable pair -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {i j k v w t u p : Nat} {b : Bool} {z x y : Bits} {W : List Nat}

structure PairView (σ ρ : State145) (i j : Nat) (b d : Bool) (c : Int) : Prop where
  clean : Inst37 ρ
  perm : σ.Re.Perm (j :: i :: ρ.Re)
  rank : ρ.Fp.length + 2 = σ.Fp.length
  price : phi11 ρ = phi11 σ - 8
  dom : ∀ x, ρ.Dom x ↔ σ.Dom x ∧ xor11 i j x = b ∧ x i = d
  signs : ρ.sign = σ.sign
  constant : bias ρ % 3 = c % 3
  extend : ∀ v, Shift σ v → v i = v j → ∃ w, Shift ρ w ∧ ∀ t ∈ ρ.Re, w t = v t

structure PairRest (σ ρ : State145) (i j : Nat) (b d : Bool) : Prop where
  clean : Inst37 ρ
  balanced : Balanced ρ
  perm : σ.Re.Perm (j :: i :: ρ.Re)
  rank : ρ.Fp.length + 2 = σ.Fp.length
  price : phi11 ρ = phi11 σ - 8
  dom : ∀ x, ρ.Dom x ↔ σ.Dom x ∧ xor11 i j x = !b ∧ x i = d
  answer : ∀ x, σ.Dom x → xor11 i j x = !b → target ρ x = target σ x

theorem PairRest.sub {d : Bool} (hr : PairRest σ ρ i j b d) : ∀ x, ρ.Dom x → σ.Dom x :=
  fun _ e => ((hr.dom _).mp e).1

theorem PairRest.side {d : Bool} (hr : PairRest σ ρ i j b d) :
    ∀ x, ρ.Dom x → xor11 i j x = !b :=
  fun _ e => ((hr.dom _).mp e).2.1

namespace Comparison
variable (h : Comparison σ τ i j p b)
include h

theorem project (hp : 22 ≤ phi11 σ) (hf : FlipPair σ i j) (u d : Bool) (c : Int) :
    ∃ ρ, PairView σ ρ i j u d c := by
  obtain ⟨z,hz⟩ := h.solo hf
  let W := τ.Re.erase i
  have hw : τ.Re.Perm (i::W) := List.perm_cons_erase hz.real
  have hpw := h.perm.trans (hw.cons j)
  have old : W ⊆ τ.Re := fun _ e => List.mem_of_mem_erase e
  have rest (l) (hl : l ∈ W) := hz.rest _ (old hl) (by
    exact (h.clean.normal.Renodup.mem_erase_iff.mp hl).1)
  have hi := inst11_of_inst37 h.inst
  obtain ⟨δ,hi',hr,hd,hs⟩ := impose hi (generator σ h.pivot) h.linear
    (bne_iff_ne.mpr h.different) u
  have parallel (v) : Shift δ v ↔ Shift τ v :=
    (hs _).trans ⟨fun e => h.on_plane e.1 e.2,fun e => ⟨e.lift h.sub.dom,h.zero e⟩⟩
  obtain ⟨η,he,hr',hd',hs'⟩ := impose hi' ((parallel _).mpr hz.shift)
    (coordinateEvaluation_boolLinear _) hz.flip d
  have ext (v) (hv : Shift τ v) : ∃ w, Shift η w ∧ ∀ t ∈ W, w t = v t := by
    cases e : v i
    · exact ⟨_,(hs' _).mpr ⟨(parallel _).mpr hv,e⟩,fun _ _ => rfl⟩
    exact ⟨_,(hs' _).mpr ⟨(parallel _).mpr (hv.add hz.shift),by simp [xorDir,e,hz.flip]⟩,
      fun t ht => by simp [xorDir,rest _ ht]⟩
  have co : Coordinates η W := by
    apply Coordinates.of_extension h.clean (h.clean.normal.Renodup.erase i) old _ ext
    intro v hv zero
    obtain ⟨hv,ei⟩ := (hs' _).mp hv
    apply ((parallel _).mp hv).zero_of_real h.clean
    intro t ht
    rcases List.mem_cons.mp (hw.mem_iff.mp ht) with e | e
    · exact e.symm ▸ ei
    exact zero _ e
  obtain ⟨ρ,ht⟩ := co.present he σ.sign c
  have pr : phi11 ρ = phi11 σ - 8 := by
    rw [ht.phi,phi11,h.inst.noAux,hpw.length_eq,List.length_cons,List.length_cons]
    omega
  refine ⟨_,ht.clean (by omega),by rw [ht.real];exact hpw,by rw [ht.rank];omega,
    pr,?_,ht.signs,ht.constant,?_⟩
  · intro x
    rw [ht.points,hd',hd,and_assoc]
  intro v hv eq
  obtain ⟨w,hw,heq⟩ := ext _ (h.on_plane hv (by simp [xor11,eq]))
  exact ⟨w,ht.shift.mpr hw,by rw [ht.real];exact heq⟩

theorem rest (hp : 22 ≤ phi11 σ) (hb : Balanced σ) (hf : FlipPair σ i j) (d : Bool) :
    ∃ ρ, PairRest σ ρ i j b d := by
  obtain ⟨ρ,ht⟩ := h.project hp hf (!b) d (bias σ)
  have hi := inst11_of_inst37 h.inst
  have bal : Balanced ρ := by
    obtain ⟨v,hv,fl⟩ := balanced_flip (inst11_of_inst37 h.clean) (h.balanced.mpr hb)
    obtain ⟨w,hw,eq⟩ := ht.extend _ (Shift.lift hv h.sub.dom) (bxor_false145 (h.zero hv))
    apply balanced_of_shift (inst11_of_inst37 ht.clean) (ht.constant.trans hb.1) hw
    intro t ht'
    have real := (h.perm.symm.trans ht.perm).cons_inv
    exact (eq _ ht').trans (fl _ (real.mem_iff.mpr (List.mem_cons_of_mem _ ht')))
  refine ⟨_,ht.clean,bal,ht.perm,ht.rank,ht.price,ht.dom,?_⟩
  intro x _ hx
  have eq : term σ x j + term σ x i = 0 := by
    have := h.opp hx
    unfold term
    cases ha : signBit σ x i <;> cases hc : signBit σ x j <;> simp [ha,hc,signZ] at this ⊢
  rw [Bool.eq_iff_iff,target_iff (inst11_of_inst37 ht.clean),target_iff hi,sum_map_perm_int145 _ ht.perm,
    List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,← Int.add_assoc (term σ x j),eq,Int.zero_add]
  have same : term ρ x = term σ x := by unfold term signBit;rw [ht.signs]
  rw [same]
  have := ht.constant
  omega

end Comparison

#print axioms Comparison.rest
end KnuthChart
