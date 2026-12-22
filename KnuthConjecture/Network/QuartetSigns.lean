import KnuthConjecture.Network.SixFour
import KnuthConjecture.Network.TriFace

set_option autoImplicit false

/-! # Two prescribed signs of a quartet -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

open KnuthNet.Restriction.Three

def tripleTest (k : Int) (x : Trio) := answer k (X x) (Y x) (!Z x)

theorem triple_cost (k : Int) : Lower (tripleTest k) [X,Y,Z,Z] 3 := by
  let c := unbalanced k
  let a := turn k
  let t (r : Trio) : Trio := (xor a (X r),xor a (Y r),!(xor a (Z r)))
  have low := (base_price c).weaken (show 3 ≤ fee c by cases c <;> decide)
  have x := low.phase a
  have y := ((x.perm (.swap _ _ _)).phase a).perm (.swap _ _ _)
  have z := ((y.perm (List.perm_middle (l₁ := [_,_]))).phase (!a)).perm
    (List.perm_middle (l₁ := [_,_])).symm
  have d := z.duplicate (a := fun r => xor (!a) (Z r)) (by simp)
  apply Lower.sample t d
  · have eq : pull t [X,Y,Z,Z] =
        [fun r => xor a (X r),fun r => xor a (Y r),
         fun r => xor (!a) (Z r),fun r => xor (!a) (Z r)] := by
      simp [pull,t,X,Y,Z,Function.comp_def]
    rw [eq]
    exact (List.perm_middle (l₁ := [_,_])).symm
  refine ⟨false,fun r => ?_⟩
  change answer k (xor a (X r)) (xor a (Y r)) (!(!(xor a (Z r)))) = _
  rw [Bool.not_not,Bool.false_xor]
  exact normalized _ _ _ _

def pin (p b : Bool) (x : Quad) : Quint :=
  (W x,A x,xor (xor p b) (xor (B x) (C x)),B x,C x)

theorem pin_last (p b : Bool) (x : Quad) : last p (pin p b x) = b := by
  simp [last,product,pin,data,F,H,J,A,B,C,X,Y,Z]

def table (p b : Bool) := task p false ∘ pin p b

def slots (p b : Bool) := pull (pin p b) data

theorem table_eq (p b : Bool) (x : Quad) :
    table p b x = decide ((signZ b + signZ (W x) + signZ (A x) +
      ((slots p b).map (fun h => signZ (h x))).sum) % 3 = 0) := by
  simp only [table,Function.comp_apply,task,names,sumTest,List.map_cons,List.sum_cons,
    pin_last,slots,pull,List.map_map,Function.comp_def]
  change decide (((if false = true then 1 else 0) + (signZ (W x) + (signZ (A x) + (signZ b + _)))) % 3 = 0) = _
  rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
  simp only [Bool.false_eq_true,ite_false]
  omega

theorem selected {p b : Bool} {a : Quad → Bool} (ha : a ∈ slots p b) :
    ∃ (R : List (Quad → Bool)) (t : Trio → Quad),
      (slots p b).Perm (a :: R) ∧ W ∘ t = X ∧ A ∘ t = Y ∧
      a ∘ t = (fun _ => xor p b) ∧ pull t R = [Z,Z] := by
  let d := xor p b
  let r (x : Quad) := xor d (xor (B x) (C x))
  change a ∈ [r,B,C] at ha
  change ∃ R t, [r,B,C].Perm (a :: R) ∧ _
  simp at ha
  rcases ha with rfl|rfl|rfl
  · exact ⟨[B,C],fun z => (X z,Y z,Z z,Z z),.rfl,rfl,rfl,by
      funext z; simp [r,d,B,C,X,Y,Z],rfl⟩
  · exact ⟨[r,C],fun z => (X z,Y z,d,Z z),.swap _ _ _,rfl,rfl,rfl,by
      simp [pull,Function.comp_def,r,B,C,X,Y,Z]; rfl⟩
  exact ⟨[r,B],fun z => (X z,Y z,Z z,d),List.perm_middle (l₁ := [r,B]),
    rfl,rfl,rfl,by
      simp [pull,Function.comp_def,r,B,C,X,Y,Z,Bool.xor_left_comm d]
      rfl⟩

open Classical in
theorem transmit (p b : Bool) {a : Quad → Bool} (ha : a ∈ slots p b) :
    Hard Trio (table p b) a (W :: A :: ((slots p b).erase a)) 3 := by
  classical
  obtain ⟨R,t,pm,e,f,g,h⟩ := selected ha
  have eq : table p b ∘ t = tripleTest (signZ b + signZ (xor p b)) := by
    funext x
    rw [Function.comp_apply,table_eq,sum_map_perm_int145 _ pm,List.map_cons,List.sum_cons,
      ← Function.comp_apply (f := W),e,← Function.comp_apply (f := A),f,
      ← Function.comp_apply (f := a),g]
    have z := congrArg (fun L => (L.map (fun k => signZ (k x))).sum) h
    simp [pull,List.map_map,Function.comp_def] at z
    unfold tripleTest answer
    rw [z,signZ_not,Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
    dsimp only
    omega
  refine ⟨t,⟨_,congrFun g⟩,?_⟩
  have u := pm.symm.trans (List.perm_cons_erase ha)
  rw [eq]
  apply Lower.perm (triple_cost _)
  have old : pull t (W :: A :: R) = [X,Y,Z,Z] := by
    change W ∘ t :: A ∘ t :: pull t R = _
    rw [e,f,h]
  rw [← old]
  exact ((u.cons_inv.cons A).cons W).map _

end KnuthNet.Restriction.Block
