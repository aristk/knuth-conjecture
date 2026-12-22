import KnuthConjecture.Network.PositiveSum
import KnuthConjecture.Network.PrivateBlock

set_option autoImplicit false

/-! # The negative quartet supplies a majority bit -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

def neg (c : Bool) := task true c
def test (c : Bool) := if c then single else agree3
def fee (c : Bool) : Nat := if c then 4 else 3

theorem base_price (c : Bool) : Lower (apply3 (test c)) trio (fee c) := by
  cases c
  · exact equal_three
  exact single_price

theorem test_eq (c u v x : Bool) :
    decide (((if c then 1 else 0 : Int) + (-signZ u + (-signZ v + 2 * signZ x))) % 3 = 0)
      = test c u v x := by
  have lu := Bool.toNat_le u
  have lv := Bool.toNat_le v
  have lx := Bool.toNat_le x
  rw [Bool.eq_iff_iff,decide_eq_true_iff,sign_num u,sign_num v,sign_num x]
  cases c
  · simp [test,agree3,num_eq u,num_eq v]
    omega
  simp [test,single]
  omega

theorem formula (c u v x y z) :
    neg c (u,v,x,y,z) = test c (!u) (!v) (major x y z) := by
  unfold neg
  rw [score,fourSum.major,← test_eq,signZ_not,signZ_not,Int.neg_neg,Int.neg_neg]

theorem test_swap (c u v x) : test c u v x = test c v u x := by
  cases c
  · exact agree3.swap _ _ _
  exact single.swap _ _ _

theorem neg_swap (c u v x y z) : neg c (u,v,x,y,z) = neg c (v,u,x,y,z) := by
  rw [formula,formula,test_swap]

theorem unequal (b x) : major b (!b) x = x := by
  cases b <;> simp [major]

def cancel (b : Bool) (x : Trio) : Quint := (!X x,!Y x,b,!b,Z x)

theorem canceled (c b) : neg c ∘ cancel b = apply3 (test c) := by
  funext x
  simp [cancel,formula,unequal,apply3]

theorem remaining (c b) : Lower (neg c ∘ cancel b) (pull (cancel b) [Q,V,J]) (fee c) := by
  rw [canceled]
  have h := (base_price c).phase true
  apply Lower.perm (((h.perm (.swap _ _ _)).phase true).perm (.swap _ _ _))
  apply List.Perm.of_eq
  simp [pull,Function.comp_def,Q,V,J,C,X,Y,Z,cancel]
  exact ⟨rfl,rfl⟩

theorem other_two (c b) :
    Lower (neg c ∘ cancel b) (pull (cancel b) [Q,V,last true,J]) (fee c) := by
  have same : last true ∘ cancel b = J ∘ cancel b := by
    funext x
    simp [last,product,data,F,H,J,A,B,C,X,Y,Z,cancel]
  change Lower _ [Q ∘ cancel b,V ∘ cancel b,last true ∘ cancel b,J ∘ cancel b] _
  rw [same]
  apply Lower.perm ((remaining c b).duplicate (a := J ∘ cancel b) (by simp [pull]))
  exact List.perm_middle (l₁ := [Q ∘ cancel b,V ∘ cancel b]) |>.symm

end KnuthNet.Restriction.Block
