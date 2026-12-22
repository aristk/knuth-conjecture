import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.EvenPivot

set_option autoImplicit false

/-! # A negative quartet through the same port on parallel sections -/

namespace KnuthChart
open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}


variable {l : Sig} {s : Nat}

theorem negative_iff :
    NegativeFour σ u i j q ↔ ∀ v, σ.Dom v → parityOver [u,i,j,q] (signBit σ v) = true := by
  have aux (a b c d : Bool) :
      xor b c = xor a (!d) ↔ xor a (xor b (xor c (xor d false))) = true := by
    rw [xor_move, Bool.xor_false, ← Bool.xor_assoc b, ← Bool.xor_assoc,
      Bool.xor_comm _ d]
    rw [← Bool.xor_true d, xor_move, Bool.xor_assoc a, Bool.xor_left_comm d a]
  exact forall_congr' fun v => forall_congr' fun _ => aux _ _ _ _

namespace IndependentFour
variable (h : IndependentFour σ u i j q)
include h

theorem nd (hi : Inst37 σ) : [u,i,j,q].Nodup := by
  obtain ⟨W,hw⟩ := h.group
  exact (List.nodup_append.mp
    (show ([u,i,j,q] ++ W).Nodup from hw.nodup_iff.mp hi.normal.Renodup)).1

theorem real : [u,i,j,q] ⊆ σ.Re := by
  obtain ⟨W,hw⟩ := h.group
  exact fun _ e => hw.mem_iff.mpr (List.mem_append_left W e)

theorem contains (hi : Inst37 σ) (hx : x ∈ [u,i,j,q]) (hp : FlipPair σ x y) :
    y ∈ [u,i,j,q] := by
  obtain ⟨z,hz,zx,_,rest⟩ := hp
  have eq : parityOver [u,i,j,q] z = false := by
    have same := negative_iff.mp h.negative _ (dom_translate (base σ) hz)
    have hs : signBit σ (xorDir σ.x0 z) = (fun l => xor (signBit σ σ.x0 l) (z l)) := by
      funext a;simp [signBit,xorDir]
    rw [hs,parityOver_xor,negative_iff.mp h.negative _ (base σ)] at same
    simpa using same
  apply Classical.byContradiction
  intro no
  rw [par_perm (List.perm_cons_erase hx)] at eq
  change xor (z x) (parityOver ([u,i,j,q].erase x) z) = false at eq
  rw [zx,
    par_zero (fun t ht => rest _ (h.real (List.mem_of_mem_erase ht))
      (((h.nd hi).mem_erase_iff.mp ht).1) (fun e => no (e ▸ List.mem_of_mem_erase ht)))] at eq
  contradiction

end IndependentFour

theorem FullFace.four (h : FullFace σ τ l b) (k : FullFace σ ρ l d)
    (hf : IndependentFour τ u i j q) (other : IndependentFour ρ x y s q) :
    IndependentFour ρ u i j q := by
  have hu := other.contains k.clean (by simp : q ∈ [x,y,s,q]) (h.transfer_flip k hf.third)
  have hi := other.contains k.clean hu (h.transfer_flip k hf.left).symm
  have hj := other.contains k.clean hu (h.transfer_flip k hf.right).symm
  have perm : [u,i,j,q].Perm [x,y,s,q] := perm_of_nodup_subset145 _ _ (hf.nd h.clean)
    (by intro a ha; simp at ha; rcases ha with rfl|rfl|rfl|rfl <;> first | assumption | simp)
    (by simp)
  obtain ⟨W,hw⟩ := hf.group
  refine ⟨⟨_,(k.perm.symm.trans h.perm).trans hw⟩,h.transfer_flip k hf.left,
    h.transfer_flip k hf.right,h.transfer_flip k hf.third,negative_iff.mpr fun v hv => ?_⟩
  rw [par_perm perm]
  exact negative_iff.mp other.negative v hv

end KnuthChart
