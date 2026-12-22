import KnuthConjecture.Network.HardFace

set_option autoImplicit false

/-! # The test for one or two set bits among four inputs

Four gates cannot suffice. The first pair must form an XOR. After
this change of basis, setting the repeated input to zero gives the
complement of equality on the other three bits.
-/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

def middle (t : Quad) : Bool :=
  (!(five 4 false false t)) && (!(five 4 false true t))

theorem middle.first (x y z : Bool) : middle (false,x,y,z) = !agree3 x y z := by
  simp only [middle,five,W,A,B,C,X,Y,Z,↓reduceIte,Bool.xor_self,test4,fourSum.positive]
  by_cases h : agree3 x y z = true <;> cases x <;> simp [h,signZ]

theorem middle.last (x y z : Bool) : middle (true,x,y,z) = !major x y z := by
  simp only [middle,five,W,A,B,C,X,Y,Z,↓reduceIte,Bool.false_xor,test4,fourSum.major]
  cases major x y z <;> rfl

theorem middle.relabel {T : List (Quad → Bool)} {t : Quad → Quad}
    (hp : quad.Perm T) (h : pull t quad = T) : middle ∘ t = middle := by
  have both (c) : five 4 false c ∘ t = five 4 false c := by
    rw [← as_five,sumTest.pull]
    apply sumTest.perm
    have eq : pull t (signedFive false) = product false quad :: T := by
      change (product false quad ∘ t) :: pull t quad = _
      rw [product.pull,h,← product.perm hp]
    exact eq.symm ▸ hp.symm.cons _
  funext x
  have eq (c) : five 4 false c (t x) = five 4 false c x := congrFun (both c) x
  simp [Function.comp,middle,eq]

theorem middle.symm : Exchangeable middle quad := by
  apply Exchangeable.of_perm
  intro T hp
  obtain ⟨t,h⟩ := quad_read (hp.length_eq.symm.trans rfl)
  exact ⟨t,h,middle.relabel hp h⟩

theorem middle.exposed : ∀ a b R, quad.Perm (a :: b :: R) → Exposed middle b R := by
  intro a b R hp
  obtain ⟨t,eq,ans⟩ := middle.symm _ hp
  have he : b ∘ t = A ∧ pull t R = [B,C] := List.cons.inj (List.cons.inj eq).2
  intro c
  have alt : Exposed middle A [B,C] := by
    intro w
    cases w
    · exact ⟨(false,false,false,false),(true,false,false,false),rfl,rfl,by simp [B,C],
        Bool.false_ne_true⟩
    exact ⟨(false,true,true,false),(true,true,true,false),rfl,rfl,by simp [B,C],
        Ne.symm Bool.false_ne_true⟩
  obtain ⟨u,v,hu,hv,rest,ne⟩ := alt c
  exact ⟨t u,t v,(congrFun he.1 u).trans hu,(congrFun he.1 v).trans hv,
    fun r hr => rest (r ∘ t) (by rw [← he.2];exact List.mem_map_of_mem hr),
    fun hh => ne ((congrFun ans u).symm.trans (hh.trans (congrFun ans v)))⟩

theorem middle.changed : Lower middle [pair xor W A,A,B,C] 4 := by
  apply Lower.fix (a := A) (R := [pair xor W A,B,C]) _ (.swap _ _ _)
    (fun t : Trio => (X t,false,Y t,Z t)) ⟨false,fun _ => rfl⟩
  · apply Lower.sample id equal_three
    · simp [pull, Function.comp_def, pair,W,A,trio,X]; exact .rfl
    refine ⟨true,fun t => ?_⟩
    change middle (X t,false,Y t,Z t) = xor true (agree3 (X t) (Y t) (Z t))
    have swap := middle.relabel (t := fun x => (A x,W x,B x,C x))
      (show quad.Perm [A,W,B,C] from .swap _ _ _) rfl
    rw [← show middle (false,X t,Y t,Z t) = _ from congrFun swap (X t,false,Y t,Z t),
      middle.first,Bool.true_xor]
  intro det
  exact Bool.false_ne_true (det (false,false,false,false) (true,true,false,false)
    (by simp [pair,W,A,B,C,X,Y,Z]))

theorem middle.lower : Lower middle quad 5 := by
  apply by_change (L := quad) (by decide) middle.exposed
  intro a b R hp
  obtain ⟨t,eq,ans⟩ := middle.symm _ hp
  obtain ⟨ea,er⟩ := List.cons.inj eq
  obtain ⟨eb,er⟩ := List.cons.inj er
  apply Lower.of_pull t
  change Lower _ (pair xor (a ∘ t) (b ∘ t) :: b ∘ t :: pull t R) _
  change a ∘ t = W at ea
  change b ∘ t = A at eb
  change pull t R = [B,C] at er
  rw [ans,ea,eb,er]
  exact middle.changed

#print axioms middle.lower

end KnuthNet.Restriction
