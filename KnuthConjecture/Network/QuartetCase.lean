import KnuthConjecture.Network.TwoGroups
import KnuthConjecture.Network.SixGrid

set_option autoImplicit false

/-! # A quartet and two free signs -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

def V := W ∘ (@Prod.snd Bool Quad)
def F := A ∘ (@Prod.snd Bool Quad)
def H := B ∘ (@Prod.snd Bool Quad)
def J := C ∘ (@Prod.snd Bool Quad)
def data := [F,H,J]
def last (p : Bool) := product p data
def names (p : Bool) := Q :: V :: last p :: data
def task (p c : Bool) := sumTest c (names p)

theorem score (p c u v x y z) :
    task p c (u,v,x,y,z) =
      decide (((if c then 1 else 0 : Int) + (signZ u + (signZ v + fourSum p x y z))) % 3 = 0) := by
  simp [task,names,last,sumTest,product,data,fourSum,fourth,Q,V,F,H,J,W,A,B,C,X,Y,Z]
  rfl

theorem symm (p c : Bool) : TwoGroups (task p c) Q V data := by
  apply TwoGroups.of_perm
  intro u v huv T ht
  have pm : quint.Perm (u :: v :: T) := huv.append ht
  obtain ⟨t,e⟩ := quint_read pm.length_eq.symm
  have er : Q ∘ t = u ∧ V ∘ t = v ∧ pull t data = T :=
    ⟨(List.cons.inj e).1,List.cons.inj (List.cons.inj e).2⟩
  have dep : last p ∘ t = last p := by
    unfold last
    rw [product.pull,er.2.2,← product.perm ht]
  refine ⟨t,er.1,er.2.1,er.2.2,?_⟩
  rw [task,sumTest.pull]
  change sumTest c (Q ∘ t :: V ∘ t :: last p ∘ t :: pull t data) = _
  rw [er.1,er.2.1,dep,er.2.2]
  exact sumTest.perm ((huv.append (ht.cons _)).symm) _

theorem all_symm (p c : Bool) : TwoGroups (task p c) Q V (last p :: data) := by
  apply TwoGroups.of_perm
  intro u v huv T ht
  cases T with
  | nil => have := ht.length_eq; contradiction
  | cons a T =>
    obtain ⟨t,e⟩ := quint_read (T := u :: v :: T)
      (congrArg (· + 2) (Nat.succ.inj ht.length_eq.symm))
    have er : Q ∘ t = u ∧ V ∘ t = v ∧ pull t data = T :=
      ⟨(List.cons.inj e).1,List.cons.inj (List.cons.inj e).2⟩
    have dep : last p ∘ t = a := by
      unfold last
      rw [product.pull,er.2.2,product.first ht]
    have group : pull t (last p :: data) = a :: T := by
      change last p ∘ t :: pull t data = _
      rw [dep,er.2.2]
    refine ⟨t,er.1,er.2.1,group,?_⟩
    rw [task,sumTest.pull]
    change sumTest c (Q ∘ t :: V ∘ t :: pull t (last p :: data)) = _
    rw [er.1,er.2.1,group]
    exact sumTest.perm (huv.append ht).symm _

theorem sign_num (x : Bool) : signZ x = 1 - 2 * (x.toNat : Int) := by
  cases x <;> rfl

theorem num_eq (u v : Bool) : u = v ↔ u.toNat = v.toNat := by
  exact ⟨congrArg Bool.toNat,by cases u <;> cases v <;> simp⟩

end KnuthNet.Restriction.Block
