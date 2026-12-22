import KnuthConjecture.Network.ControlDegree
import KnuthConjecture.Network.StartCircuit

set_option autoImplicit false

/-! # Restricting a circuit to four independent signs -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

open KnuthMenu

variable {α : Type} {L : List (α → Bool)} {f : α → Bool}

abbrev Direct := Prepared []

theorem Direct.bit (i : Nat) : Direct (fun x => x i) :=
  ⟨.inp i,trivial,Same.refl _ _⟩

theorem Direct.const (b : Bool) : Direct (fun _ => b) :=
  ⟨.const b,trivial,Same.refl _ _⟩

theorem Lower.modulo {n r : Nat} (h : KLower n) (large : 1 < knuthK n r)
    (t : Bits → α) (direct : ∀ a ∈ L, Direct (a ∘ t))
    (eq : ∀ x, f (t x) = MOD 3 r n x) (chg : Changes f) : Lower f L (knuthK n r) :=
  Lower.prepared h (P := []) trivial large t direct eq chg

def fourIndex (c : Bool) : Nat := if c then 1 else 2

theorem four_eq (c) (x : Bits) :
    sumTest c quad (Control.point x) = MOD 3 (fourIndex c) 4 x := by
  have count : ones quad (Control.point x) = popcountBelow 4 x := by
    unfold ones popcountBelow
    rw [← List.countP_eq_length_filter,show List.range 4 = [0,1,2,3] from rfl]
    simp only [quad,List.countP_cons,List.countP_nil,W,A,B,C,X,Y,Z,Control.point]
    rfl
  rw [Bool.eq_iff_iff,sumTest,MOD,decide_eq_true_iff,decide_eq_true_iff,ones.sum,count]
  have len : quad.length = 4 := rfl
  rw [len]
  cases c <;> simp [fourIndex] <;> omega

theorem four_change (c) : Changes (sumTest c quad) := by
  refine ⟨(false,false,false,false),(true,!c,false,false),?_⟩
  cases c <;> exact Bool.false_ne_true

theorem projected_four {L : List (Quad → Bool)} (c : Bool)
    (dirs : ∀ a ∈ L, Direct (a ∘ Control.point)) :
    Lower (sumTest c quad) L (if c then 7 else 6) := by
  have eq : (if c then 7 else 6) = knuthK 4 (fourIndex c) := by cases c <;> rfl
  rw [eq]
  exact Lower.modulo kLower_four (by cases c <;> decide) _ dirs (four_eq c) (four_change c)

#print axioms projected_four

end KnuthNet.Restriction
