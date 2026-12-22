import KnuthConjecture.Network.ControlEnd
import KnuthConjecture.Network.ControlThree
import KnuthConjecture.Network.OneControl
import KnuthConjecture.Network.DuplicateInput

set_option autoImplicit false

/-! # A fourth data name under a single even relation -/

namespace KnuthNet.Restriction.Control

open KnuthMatrix KnuthChart

def fourthBit (p : Bool) := product p [A,B,C]
def group (p : Bool) := [fourthBit p,A,B,C]
def fourIn (p : Bool) := W :: group p

theorem fourSumEq (p c : Bool) : sumTest c (fourIn p) = five 3 p c := by
  rw [← fifth_eq (.inl rfl)]
  exact sumTest.perm (((List.Perm.swap _ _ _).trans (reorder.cons _))) _

theorem control_sum : sumTest true (fourIn false) = control true := by
  rw [fourSumEq]
  funext t
  change test4 true false (W t) (A t) (B t) (C t) = control true t
  rw [positive,Bool.not_true,Bool.false_xor]
  rfl

theorem fourth_symm (p c : Bool) : SymmetricData (sumTest c (fourIn p)) W (group p) := by
  apply SymmetricData.of_perm
  intro T hp
  cases T with
  | nil => have := hp.length_eq; contradiction
  | cons a R =>
    have len : (W :: R).length = 4 := hp.length_eq.symm
    obtain ⟨t,ht⟩ := quad_read len
    have e : W ∘ t = W ∧ pull t [A,B,C] = R := List.cons.inj ht
    have k : pull t (group p) = a :: R := by
      change (product p [A,B,C] ∘ t) :: pull t [A,B,C] = _
      rw [product.pull,e.2,product.first hp]
    refine ⟨t,k,e.1,?_⟩
    rw [sumTest.pull]
    change sumTest c (W ∘ t :: pull t (group p)) = _
    rw [e.1,k]
    exact sumTest.perm (hp.symm.cons _) _

theorem control_parity (x y z : Bool) :
    control true (xor x (xor y z),x,y,z) = !major x y z := by
  by_cases e : x = y
  · subst y
    cases x <;> simp [control,agree3,W,A,B,C,X,Y,Z,major]
  rw [Bool.eq_not_of_ne e]
  cases y <;> simp [control,agree3,W,A,B,C,X,Y,Z,major]

theorem mixed_gate : Join (control true) W (fourthBit false) [A,B,C] 4 := by
  intro q h det
  rcases h with rfl|⟨a,b,rfl⟩
  · let t (r : Trio) := (xor (X r) (xor (Y r) (Z r)),r)
    apply Lower.discard t
    · exact ⟨false,fun r => by simp [pair,fourthBit,product,t,W,A,B,C]⟩
    apply Lower.sample id majority .rfl
    exact ⟨true,fun r => (control_parity (X r) (Y r) (Z r)).trans (Bool.true_xor _).symm⟩
  have inv : fourthBit false (false,b,false,false) = b := by simp [fourthBit,product,A,B,C,X,Y,Z]
  have e := det (false,b,false,false) (true,b,false,false) (by
    simp [pair,Restriction.corner,show fourthBit false (true,b,false,false) = b from inv,inv,A,B,C])
  exact (flip (b,false,false) (by simp [solid]) e).elim

theorem doubled (w x y : Bool) : control true (w,x,y,y) = single (!w) x y := by
  by_cases he : x = y
  · subst y
    cases x <;> simp [control,agree3,W,A,B,C,X,Y,Z,single]
  rw [Bool.eq_not_of_ne he]
  cases y <;> simp [control,agree3,W,A,B,C,X,Y,Z,single]

theorem data_gate : Join (control true) (fourthBit false) A [W,B,C] 4 := by
  intro q h det
  have ne : q false false ≠ q true true := by
    intro e
    have f := det (false,false,false,false) (false,true,false,false)
      (by simp [pair,show fourthBit false (false,false,false,false) = false from rfl,
        show fourthBit false (false,true,false,false) = true from rfl,W,A,B,C,X,Y,Z,e])
    contradiction
  let t (r : Trio) : Quad := (!X r,Y r,Z r,Z r)
  have both (b : Bool) :
      Lower (control true) (pair (Restriction.corner b b) (fourthBit false) A :: [W,B,C]) 4 := by
    have low : Lower (apply3 single) [Y,(fun x => xor true (X x)),Z,Z] 4 := by
      have p := ((single_price.phase true).duplicate (a := Z) (by simp))
      apply p.perm
      exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _ |>.trans (.swap _ _ _))
    apply Lower.sample t (low.phase b)
    · apply List.Perm.of_eq
      simp [pull,pair,t,W,fourthBit,product,A,B,C,X,Y,Z,Restriction.corner,Function.comp_def]
      rfl
    refine ⟨false,fun r => ?_⟩
    change control true (!X r,Y r,Z r,Z r) = _
    rw [doubled,Bool.not_not,Bool.false_xor]
    rfl
  rcases h.diagonal ne with rfl|rfl <;> exact both _

theorem five_cost : Lower (control true) (fourIn false) 5 := by
  have sym : SymmetricData (control true) W (group false) := by
    rw [← control_sum];exact fourth_symm _ _
  have ess : ¬Determines (control true) (group false) := by
    intro det
    have := det (false,false,false,false) (true,false,false,false)
      (by simp [group,fourthBit,product,A,B,C])
    contradiction
  exact by_tree six.changes (by decide)
    (sym.missing ess (six.weaken (by decide))) (join_control sym mixed_gate data_gate)

#print axioms five_cost

end KnuthNet.Restriction.Control
