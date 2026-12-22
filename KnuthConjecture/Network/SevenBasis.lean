import KnuthConjecture.Network.SevenRule
import KnuthConjecture.Network.ReadProducts
import KnuthConjecture.Network.Labels

set_option autoImplicit false

/-! # Two distinct products on the basis of reads -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {σ : State145} {B A C : List Nat} {u v : Nat} {x : Bits}

def productOn (σ : State145) (u : Nat) (A : List Nat) : Extra :=
  ⟨parityOver (u :: A) (signBit σ σ.x0),A⟩

structure Basis (σ : State145) (B : List Nat) (u v : Nat) (A C : List Nat) : Prop where
  names : σ.Re.Perm (u :: v :: B)
  free : FreeOn σ B
  left : Relates σ (u :: A)
  right : Relates σ (v :: C)
  sub : A ⊆ B
  rest : C ⊆ B

theorem product_value (h : Relates σ (u :: A)) (hx : σ.Dom x) :
    signBit σ x u = (productOn σ u A).val (signBit σ x) := by
  have eq (y : Bits) : oriented σ false y = signBit σ y := by funext i; simp [oriented]
  simpa only [eq,productOn,Extra.val] using h.value false hx

variable (b : Basis σ B u v A C)
include b

theorem Basis.nd (hi : Inst37 σ) : B.Nodup :=
  (List.nodup_cons.mp (List.nodup_cons.mp (b.names.nodup_iff.mp hi.normal.Renodup)).2).2

theorem Basis.diff (hi : Inst37 σ) : ¬A.Perm C := by
  intro pm
  have left := b.left.perm (pm.cons _)
  have both : Relates σ [u,v] := by
    refine ⟨?_,?_,?_⟩
    · have h := (List.nodup_cons.mp (b.names.nodup_iff.mp hi.normal.Renodup)).1
      have ne : u ≠ v := fun eq => h (List.mem_cons.mpr (.inl eq))
      simp [ne]
    · intro i he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl
      · exact left.real _ List.mem_cons_self
      exact b.right.real _ List.mem_cons_self
    intro i hi'
    have h := bxor_false145 (left.zero i hi')
    have r := bxor_false145 (b.right.zero i hi')
    change xor (σ.dir i u) (xor (σ.dir i v) false) = false
    rw [show σ.dir i u = σ.dir i v from h.trans r.symm]
    simp
  exact Nat.not_succ_le_self 2 (both.three_le hi (by simp))

theorem Basis.evaluate (hi : Inst11 σ) (hx : σ.Dom x) {t : Bits}
    (ht : ∀ i ∈ B, signBit σ x i = t i) :
    target σ x = answer (bias σ) B (productOn σ u A) (productOn σ v C) t := by
  have l := (product_value b.left hx).trans
    (congrArg (xor (productOn σ u A).phase) (par_congr (fun i h => ht i (b.sub h))))
  have r := (product_value b.right hx).trans
    (congrArg (xor (productOn σ v C).phase) (par_congr (fun i h => ht i (b.rest h))))
  have eq : B.map (term σ x) = B.map (fun i => signZ (t i)) :=
    List.map_congr_left (fun i h => congrArg signZ (ht i h))
  rw [Bool.eq_iff_iff,target_iff hi,answer,decide_eq_true_iff,sum_map_perm_int145 _ b.names,
    List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,eq]
  unfold term
  rw [l,r]
  unfold Extra.val
  omega

#print axioms Basis.evaluate

end KnuthNet.Seven
