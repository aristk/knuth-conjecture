import KnuthConjecture.Network.SevenCount
import KnuthConjecture.Network.SmallSupport

set_option autoImplicit false

/-! # Two triangles and the ten-point bound -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {B : List Nat}

/-- The two triangles and the singleton on five independent reads.
    The signs of the two products cancel the bias. -/
def SevenShape (σ : State145) (B : List Nat) : Prop :=
  ∃ u v i j k l t, σ.Re.Perm (u :: v :: B) ∧ B.Perm [i,j,k,l,t] ∧
    Relates σ [u,i,j] ∧ Relates σ [v,k,l] ∧
    (bias σ + signZ (parityOver [u,i,j] (signBit σ σ.x0)) +
      signZ (parityOver [v,k,l] (signBit σ σ.x0))) % 3 = 0


namespace Seven

theorem few_of_view (view : Bits → List Bool) (rows : List (List Bool))
    (size : rows.length ≤ 10) (ok : ∀ x, σ.Dom x → target σ x = true → view x ∈ rows)
    (inj : ∀ x, σ.Dom x → ∀ y, σ.Dom y → view x = view y → x = y) : Few σ 10 := by
  have rep (r : List Bool) : ∃ x, σ.Dom x ∧ ((∃ y, σ.Dom y ∧ view y = r) → view x = r) := by
    by_cases h : ∃ y, σ.Dom y ∧ view y = r
    · obtain ⟨y,hy,e⟩ := h
      exact ⟨y,hy,fun _ => e⟩
    exact ⟨_,base σ,fun e => (h e).elim⟩
  refine ⟨rows.map (fun r => (rep r).choose),by rwa [List.length_map],fun x hx he => ?_⟩
  obtain ⟨hr,match'⟩ := (rep (view x)).choose_spec
  exact List.mem_map.mpr ⟨_,ok x hx he,inj _ hr x hx (match' ⟨x,hx,rfl⟩)⟩

theorem colors {k : Int} {p q x y a b z : Bool}
    (bal : (k + signZ p + signZ q) % 3 = 0)
    (accept : (k + (signZ (xor p (xor x y)) + (signZ (xor q (xor a b)) +
        (signZ x + (signZ y + (signZ a + (signZ b + signZ z))))))) % 3 = 0) :
    [x,y,a,b,z] ∈ cover p q := by
  have := color.sum p x y
  have := color.sum q a b
  obtain ⟨l,r⟩ := (three_signs (color p x y) (color q a b) z).mp (by omega)
  exact cover.mem (l.trans r) r

end Seven

open Seven

theorem SevenShape.few (h : SevenShape σ B) (hi : Inst11 σ)
    (inj : ∀ x, σ.Dom x → ∀ y, σ.Dom y →
      (∀ j ∈ B, signBit σ x j = signBit σ y j) → x = y) : Few σ 10 := by
  obtain ⟨u,v,i,j,k,l,t,names,pm,left,right,bal⟩ := h
  let p := parityOver [u,i,j] (signBit σ σ.x0)
  let q := parityOver [v,k,l] (signBit σ σ.x0)
  let T := [i,j,k,l,t]
  refine few_of_view (fun x => T.map (signBit σ x)) (cover p q)
    (by rw [cover.size];split <;> decide) ?_ ?_
  · intro x hx accept
    rw [target_iff hi,sum_map_perm_int145 _ (names.trans ((pm.cons _).cons _))] at accept
    have lu : signBit σ x u = xor p (xor (signBit σ x i) (signBit σ x j)) := by
      simpa only [p,productOn,Extra.val,parityOver,List.foldr_cons,List.foldr_nil,Bool.xor_false] using
        product_value left hx
    have rv : signBit σ x v = xor q (xor (signBit σ x k) (signBit σ x l)) := by
      simpa only [q,productOn,Extra.val,parityOver,List.foldr_cons,List.foldr_nil,Bool.xor_false] using
        product_value right hx
    apply colors (p := p) (q := q) bal
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,term,lu,rv] at accept
    exact accept
  intro x hx y hy eq
  exact inj x hx y hy (fun i m => List.map_inj_left.mp eq i (pm.subset m))

#print axioms SevenShape.few

end KnuthNet
