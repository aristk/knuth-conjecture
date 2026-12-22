import KnuthConjecture.Foundations.BooleanRing
import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.SignView

set_option autoImplicit false

/-! # The two restrictions of a direct triangle -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ τ ρ : State145} {W : List Nat} {u i j : Nat} {x z : Bits} {b : Bool}

theorem Relates.remainder (h : Relates σ [u,i,j]) :
    ∃ W, σ.Re.Perm (u :: i :: j :: W) := by
  have hn := h.nd
  simp at hn
  have hu := h.real _ (by simp : u ∈ [u,i,j])
  have hi := (List.mem_erase_of_ne (Ne.symm hn.1.1)).mpr h.pair.left
  have hj := (List.mem_erase_of_ne (Ne.symm hn.2)).mpr
    ((List.mem_erase_of_ne (Ne.symm hn.1.2)).mpr h.pair.right)
  exact ⟨_,(List.perm_cons_erase hu).trans
    (((List.perm_cons_erase hi).trans ((List.perm_cons_erase hj).cons _)).cons _)⟩

theorem Relates.formula (h : Relates σ [u,i,j]) (hi : Inst37 σ)
    (hw : σ.Re.Perm (u :: i :: j :: W)) (hx : σ.Dom x) :
    target σ x = true ↔
      (bias σ + (if signBit σ x i = triple σ u i j then
        signZ (triple σ u i j) - term σ x j else -signZ (triple σ u i j)) +
        (W.map (term σ x)).sum) % 3 = 0 := by
  have he : triple σ u i j = xor (signBit σ x u) (xor (signBit σ x i) (signBit σ x j)) := by
    unfold triple
    rw [h.signs (base σ) hx]
    simp [parityOver]
  rw [target_iff (inst11_of_inst37 hi),sum_map_perm_int145 _ hw]
  simp only [List.map_cons,List.sum_cons,term]
  have pair : xor (signBit σ x u) (signBit σ x j) = xor (signBit σ x i) (triple σ u i j) := by
    rw [he]
    bool_ring
  split
  next eq =>
    rw [eq,Bool.xor_self] at pair
    rw [bxor_false145 pair,eq]
    omega
  next ne =>
    rw [Bool.eq_not_of_ne ne,Bool.not_xor_self] at pair
    rw [Bool.eq_not_of_ne ((xor_diff _ _).mp pair), Bool.eq_not_of_ne ne,
      signZ_not, signZ_not]
    omega

/-- After fixing the first sign, the second is a free coordinate.
    On the inexpensive side it occurs with reversed sign. -/
structure Slice (σ τ : State145) (W : List Nat) (u i j : Nat) (b : Bool) : Prop where
  clean : Inst37 τ
  real : τ.Re = j :: W
  rank : τ.Fp.length + 1 = σ.Fp.length
  price : phi11 τ = phi11 σ - 2
  view : View σ τ W
  dom : ∀ x, τ.Dom x ↔ σ.Dom x ∧ signBit σ x i = b
  constant : bias τ % 3 = (bias σ + signZ b) % 3
  reversed : τ.sign j = !σ.sign j
  solo : ∃ z, Solo τ j z

theorem Direct.slice (h : Direct σ u i j) (hi : Inst37 σ) (hp : 12 < phi11 σ)
    (hw : σ.Re.Perm (u :: i :: j :: W)) (b : Bool) : ∃ τ, Slice σ τ W u i j b := by
  obtain ⟨z,hz,hzi,hzu,hrest⟩ := h.left
  obtain ⟨η,he,hr,hd,hs⟩ := impose (inst11_of_inst37 hi) hz
    (coordinateEvaluation_boolLinear _) hzi (xor (σ.sign i) b)
  have hn := hw.nodup_iff.mp hi.normal.Renodup
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  have old : (j :: W) ⊆ σ.Re := fun _ hm => hw.mem_iff.mpr
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have ext (v) (hv : Shift σ v) : ∃ w, Shift η w ∧ ∀ t ∈ j :: W, w t = v t := by
    cases e : v i
    · exact ⟨_,(hs _).mpr ⟨hv,e⟩,fun _ _ => rfl⟩
    refine ⟨_,(hs _).mpr ⟨hv.add hz,by simp [xorDir,e,hzi]⟩,?_⟩
    intro t ht
    have ti : t ≠ i := fun e => (not_or.mpr hn.2.1) (List.mem_cons.mp (e ▸ ht))
    have tu : t ≠ u := fun e => (not_or.mpr hn.1.2) (List.mem_cons.mp (e ▸ ht))
    simp [xorDir,hrest _ (old ht) ti tu]
  have co : Coordinates η (j :: W) := by
    apply Coordinates.of_extension hi (List.nodup_cons.mpr hn.2.2) old _ ext
    intro v hv zero
    obtain ⟨hv,ei⟩ := (hs _).mp hv
    have eu := h.rel.pair.dir (coordinateEvaluation_boolLinear _) hv
    rw [ei,zero _ List.mem_cons_self,Bool.false_xor] at eu
    apply hv.zero_of_real hi
    intro t ht
    rcases List.mem_cons.mp (hw.mem_iff.mp ht) with rfl | hm
    · exact eu.symm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ei
    exact zero _ hm
  let s t := if t = j then !σ.sign j else σ.sign t
  obtain ⟨τ,ht⟩ := co.present he s (bias σ + signZ b)
  have hv : phi11 τ = phi11 σ - 2 := by
    rw [ht.phi,phi11,hi.noAux,hw.length_eq]
    simp only [List.length_cons]; omega
  have dom (x) : τ.Dom x ↔ σ.Dom x ∧ signBit σ x i = b := by
    rw [ht.points,hd]
    rw [xor_move]
    rfl
  refine ⟨τ,ht.clean (by omega),ht.real,by rw [ht.rank]; exact hr,hv,
    ⟨fun _ hm => old (List.mem_cons_of_mem _ hm),by rw [ht.real]; exact List.subset_cons_of_subset _ (fun _ e => e),
      ?_,fun _ hx => ((dom _).mp hx).1,?_⟩,dom,ht.constant,by rw [ht.signs]; simp [s],?_⟩
  · intro t hm
    rw [ht.signs]
    exact ite_eq_right (fun e : t = j => hn.2.2.1 (e ▸ hm))
  · intro v hv
    obtain ⟨w,hw,hh⟩ := ext _ hv
    exact ⟨_,ht.shift.mpr hw,fun _ hm => hh _ (List.mem_cons_of_mem _ hm)⟩
  obtain ⟨v,hv,hj,_,rest⟩ := h.right
  refine ⟨v,by rw [ht.real]; simp,ht.shift.mpr ((hs _).mpr
    ⟨hv,rest _ h.rel.pair.left hn.2.1.1 (Ne.symm hn.1.1)⟩),hj,?_⟩
  intro t hm he
  rw [ht.real] at hm
  exact rest _ (old hm) he (fun e => (not_or.mpr hn.1.2) (List.mem_cons.mp (e ▸ hm)))

theorem Slice.answer (h : Slice σ τ W u i j (triple σ u i j))
    (hi : Inst37 σ) (hr : Relates σ [u,i,j]) (hw : σ.Re.Perm (u :: i :: j :: W))
    (hx : τ.Dom x) : target τ x = target σ x := by
  obtain ⟨hx',hb⟩ := (h.dom x).mp hx
  have neg : term τ x j = -term σ x j := by
    unfold term signBit xorDir
    rw [h.reversed,Bool.not_xor]
    cases xor (σ.sign j) (x j) <;> decide
  have rest (t) (ht : t ∈ W) : term τ x t = term σ x t := by
    simp [term,signBit,xorDir,h.view.signs t ht]
  apply Bool.eq_iff_iff.mpr
  rw [target_iff (inst11_of_inst37 h.clean),h.real,List.map_cons,List.sum_cons,
    List.map_congr_left rest,neg,hr.formula hi hw hx',ite_eq_left hb]
  have := h.constant
  omega

#print axioms Direct.slice
#print axioms Slice.answer

end KnuthChart
