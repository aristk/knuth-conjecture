import KnuthConjecture.Network.HeavyThree
import KnuthConjecture.Network.SampleDegree
import KnuthConjecture.Network.UsefulAnd

set_option autoImplicit false

/-! # The fifth difference of the outside test -/

namespace KnuthNet.Heavy

open KnuthMatrix KnuthChart KnuthEquality Restriction TableSearch

open Degree

def layer (n k : Nat) (x : Bits) := decide ((popcountBelow n x + k) % 3 = 0)

theorem shift_layer (n k) :
    delta (unitDir n) (layer (n+1) k) = fun x => !(layer n (k+2) x) := by
  funext x
  have eq : popcountBelow n (xorDir x (unitDir n)) = popcountBelow n x := by
    apply List.countP_congr
    intro i hi
    have := Nat.ne_of_lt (List.mem_range.mp hi)
    simp [xorDir,unitDir,this]
  have next (m : Nat) :
      xor (decide (m % 3 = 0)) (decide ((m+1) % 3 = 0)) =
        !(decide ((m+2) % 3 = 0)) := by
    by_cases h : m % 3 = 0
    · have h₁ : (m+1) % 3 ≠ 0 := by omega
      have h₂ : (m+2) % 3 ≠ 0 := by omega
      simp [h,h₁,h₂]
    rw [Bool.eq_iff_iff]
    simp [h]
    omega
  unfold delta layer
  rw [popcountBelow_succ,popcountBelow_succ,eq]
  have t : xorDir x (unitDir n) n = !x n := by simp [xorDir,unitDir]
  rw [t]
  have e := next (popcountBelow n x + k)
  cases b : x n <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ite_false,ite_true,Nat.add_zero] <;> simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
    Bool.xor_comm] at e ⊢ <;> exact e

theorem shift_not (n k) :
    delta (unitDir n) (fun x => !(layer (n+1) k x)) = fun x => !(layer n (k+2) x) := by
  rw [← shift_layer]
  funext x
  simp only [delta,Bool.not_xor,Bool.xor_not,Bool.not_not]

def axes := [unitDir 4,unitDir 3,unitDir 2,unitDir 1,unitDir 0]

theorem fifth : test (fun _ => false) axes (outside ∘ word) = true := by
  have eq : outside ∘ word = layer 5 0 := funext (fun x => by
    rw [Function.comp_apply,on_five,MOD,layer,Nat.add_zero])
  rw [eq]
  simp only [axes,test,shift_layer,shift_not]
  rfl

end KnuthNet.Heavy
