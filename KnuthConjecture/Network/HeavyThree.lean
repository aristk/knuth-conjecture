import KnuthConjecture.Small.KnuthFiveExact
import KnuthConjecture.Network.StartCircuit
import KnuthConjecture.Network.SixCorners

set_option autoImplicit false

/-! # A parity of three inputs saves at most two gates -/

namespace KnuthNet.Heavy

open KnuthMatrix KnuthChart KnuthEquality Restriction TableSearch

open KnuthMenu

def word (x : Bits) : Quint := (x 0,x 1,x 2,x 3,x 4)

def outside := sumTest true quint

def parity (d : Nat) := product false (quint.take d)

theorem weight (t : Quint) : outside t = decide (ones quint t % 3 = 0) := by
  rw [Bool.eq_iff_iff,outside,sumTest,decide_eq_true_iff,decide_eq_true_iff,ones.sum,
    show quint.length = 5 from rfl,ite_eq_left rfl]
  omega

theorem on_five (x : Bits) : outside (word x) = MOD 3 0 5 x := by
  have count : ones quint (word x) = popcountBelow 5 x := by
    unfold ones popcountBelow
    rw [← List.countP_eq_length_filter,show List.range 5 = [0,1,2,3,4] from rfl]
    simp only [quint,pull,quad,List.map_cons,List.map_nil,List.countP_cons,List.countP_nil]
    rfl
  rw [weight,count]
  rfl

theorem varies : Changes outside :=
  ⟨pure true,pure false,Bool.false_ne_true⟩

def supply : Circuit :=
  [⟨.xorLike false,.inp 0,.inp 1⟩,⟨.xorLike false,.gate 0,.inp 2⟩]

theorem three (L : List (Quint → Bool)) (sub : L ⊆ quint) :
    Restriction.Lower outside (parity 3 :: L) 8 := by
  have ok : WFFrom 0 supply := ⟨trivial,trivial,⟨show 0 < 1 by decide,trivial,trivial⟩⟩
  apply Restriction.Lower.prepared KnuthFiveExact.kLower_five (r := 0)
    ok (by decide) word _ on_five varies
  intro a ha
  rcases List.mem_cons.mp ha with rfl|e
  · refine ⟨.gate 1,show 1 < 2 by decide,Same.of_eq ?_⟩
    intro x _
    change xor (xor (xor (xor (x 0) (x 1)) false) (x 2)) false =
      xor false (xor (x 0) (xor (x 1) (xor (x 2) false)))
    simp
  have := sub e
  simp [quint,pull,quad] at this
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact ⟨.inp 0,trivial,Same.refl _ _⟩
  · exact ⟨.inp 1,trivial,Same.refl _ _⟩
  · exact ⟨.inp 2,trivial,Same.refl _ _⟩
  · exact ⟨.inp 3,trivial,Same.refl _ _⟩
  exact ⟨.inp 4,trivial,Same.refl _ _⟩

#print axioms three

end KnuthNet.Heavy
