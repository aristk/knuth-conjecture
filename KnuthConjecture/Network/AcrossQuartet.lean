import KnuthConjecture.Network.QuartetCodes

set_option autoImplicit false

/-! # Testing the quartet on the other side of a comparison -/

namespace KnuthChart
open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

namespace Comparison
variable (h : Comparison σ τ x y p b)
include h

theorem across_trial (hf : IndependentFour τ u i j q) (ne : x ∉ [u,i,j,q])
    (hv : τ.Dom v) (a c d : Bool) :
    ∃ z, σ.Dom z ∧ xor11 x y z = !b ∧
      (∀ l ∈ τ.Re, l ∉ [u,i,j,q] → z l = xorDir v (σ.dir p) l) ∧
      signBit σ z i = a ∧ signBit σ z j = c ∧ signBit σ z q = d ∧
      signBit σ z u = fourth (reversed σ p u i j q) a c d := by
  obtain ⟨w,hw,wi,wj,wq,hrest⟩ :=
    hf.choose h.clean hv (xor a (σ.dir p i)) (xor c (σ.dir p j)) (xor d (σ.dir p q))
  obtain ⟨W,perm⟩ := hf.group
  simp at ne
  have move (l) (hl : l ∈ u::i::j::q::W) (nl : x ≠ l) :=
    h.across_bit w (perm.mem_iff.mpr hl) nl.symm
  obtain ⟨hz,eq⟩ := h.across hw
  refine ⟨_,hz,eq,?_,?_,?_,?_,?_⟩
  · intro l hl nl; simp [xorDir,hrest _ hl nl]
  · rw [move i (by simp) ne.2.1,wi];simp
  · rw [move j (by simp) ne.2.2.1,wj];simp
  · rw [move q (by simp) ne.2.2.2,wq];simp
  rw [move u (by simp) ne.1,hf.fourth_eq hw,wi,wj,wq]
  have id (e f g a c d l : Bool) : xor (fourth true (xor a f) (xor c g) (xor d l)) e =
      fourth (!(xor e (xor f (xor g l)))) a c d := fourth.shift _ _ _ _ _ _ _
  exact id _ _ _ _ _ _ _

theorem on_other_side (hf : IndependentFour τ u i j q) (ne : x ∉ [u,i,j,q])
    (len : 5 < τ.Re.length) (a c d e f g : Bool) :
    let s := reversed σ p u i j q
    ∃ v w, σ.Dom v ∧ σ.Dom w ∧ xor11 x y v = !b ∧ xor11 x y w = !b ∧
      (∀ l ∈ τ.Re, l ∉ [u,i,j,q] → v l = w l) ∧
      signBit σ v i = a ∧ signBit σ v j = c ∧ signBit σ v q = d ∧
      signBit σ v u = fourth s a c d ∧
      signBit σ w i = e ∧ signBit σ w j = f ∧ signBit σ w q = g ∧
      signBit σ w u = fourth s e f g ∧
      (target σ v = target σ w → fourSum s a c d = fourSum s e f g) := by
  intro s
  obtain ⟨W,hw⟩ := hf.group
  have wx : x ∈ W := (List.mem_append.mp (show x ∈ [u,i,j,q] ++ W from
    hw.mem_iff.mp h.kept)).resolve_left ne
  let L := W.erase x
  have perm : σ.Re.Perm (y::u::i::j::q::x::L) := h.perm.trans
    ((hw.trans (((((List.perm_cons_erase wx).cons _).cons _).cons _).cons _)).cons _)
  have nd := List.nodup_append.mp
    (show ([y,u,i,j,q,x] ++ L).Nodup from perm.nodup_iff.mp h.inst.normal.Renodup)
  have sub : L ⊆ τ.Re := fun _ h => hw.mem_iff.mpr (by simp [List.mem_of_mem_erase h])
  have nl : L ≠ [] := by
    intro el
    have := perm.length_eq
    simp [el] at this
    have := h.length
    omega
  obtain ⟨z,hz,nz⟩ := signs_vary h.clean sub nd.2.1 nl (xorDir σ.sign (σ.dir p))
    (fourSum s a c d + fourSum s e f g - bias σ)
  obtain ⟨v,hv,bv,rv,vi,vj,vq,vu⟩ := h.across_trial hf ne hz a c d
  obtain ⟨w,hw,bw,rw,wi,wj,wq,wu⟩ := h.across_trial hf ne hz e f g
  refine ⟨v,w,hv,hw,bv,bw,fun l hl hn => (rv l hl hn).trans (rw l hl hn).symm,
    vi,vj,vq,vu,wi,wj,wq,wu,fun eq => fourSum.mod_eq _ _ _ _ _ _ _ ?_⟩
  apply separate_residues _ _ _ _ nz
  have answer (v : Bits) (a c d : Bool) (bv : xor11 x y v = !b)
      (rv : ∀ l ∈ τ.Re, l ∉ [u,i,j,q] → v l = xorDir z (σ.dir p) l)
      (vi : signBit σ v i = a) (vj : signBit σ v j = c) (vq : signBit σ v q = d)
      (vu : signBit σ v u = fourth s a c d) :
      target σ v = true ↔ (fourSum s a c d + (bias σ +
      (L.map (signed (xorDir σ.sign (σ.dir p)) z)).sum)) % 3 = 0 := by
    have neg : term σ v y = -term σ v x := by
      unfold term
      rw [Bool.eq_not_of_ne (h.opp bv).symm]
      cases signBit σ v x <;> decide
    have fixed (l) (hl : l ∈ L) : term σ v l = signed (xorDir σ.sign (σ.dir p)) z l := by
      have hl' : l ∉ [u,i,j,q] := fun e => nd.2.2 _ (by simp at e ⊢; grind) _ hl rfl
      unfold term signBit signed
      simp [xorDir,rv _ (sub hl) hl',Bool.xor_comm,Bool.xor_left_comm]
    rw [target_iff (inst11_of_inst37 h.inst),sum_map_perm_int145 _ perm]
    simp only [List.map_cons,List.sum_cons,List.map_congr_left fixed,neg]
    simp only [term,vi,vj,vq,vu,fourSum]
    omega
  exact (answer v a c d bv rv vi vj vq vu).symm.trans
    ((Bool.eq_iff_iff.mp eq).trans (answer w e f g bw rw wi wj wq wu))

end Comparison
end KnuthChart
