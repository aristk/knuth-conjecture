import KnuthConjecture.Network.TripleSum
import KnuthConjecture.Network.VisibleSelector

set_option autoImplicit false

/-! # Codes for the three chosen signs of a quartet -/

namespace KnuthChart
open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}


abbrev CodeBit := Bool → Bool → Bool → Bool

def Distinguishes (d : Bool) (F G : CodeBit) : Prop :=
  ∀ i j q x y z, F i j q = F x y z → G i j q = G x y z →
    fourSum d i j q = fourSum d x y z

theorem separate_residues (s t c m : Int)
    (hc : m % 3 ≠ (s + t - c) % 3) (he : (s + (c + m)) % 3 = 0 ↔ (t + (c + m)) % 3 = 0) :
    s % 3 = t % 3 := by
  -- Two distinct nonzero residues would add up to zero.
  have sum : (s + (c + m)) % 3 + (t + (c + m)) % 3 ≠ 3 := by
    intro eq
    apply hc
    omega
  have same : (s + (c + m)) % 3 = (t + (c + m)) % 3 := by omega
  omega

namespace IndependentFour
variable (h : IndependentFour σ u i j q)
include h

theorem fourth_eq (hv : σ.Dom v) : signBit σ v u = fourth true
    (signBit σ v i) (signBit σ v j) (signBit σ v q) := fourth.neg _ _ _ _ (h.negative _ hv)

theorem realize (hi : Inst37 σ) (hl : 4 < σ.Re.length) (a b c d e f : Bool) :
    ∃ x y, σ.Dom x ∧ σ.Dom y ∧
      (∀ l ∈ σ.Re, l ∉ [u,i,j,q] → x l = y l) ∧
      signBit σ x i = a ∧ signBit σ x j = b ∧ signBit σ x q = c ∧
      signBit σ y i = d ∧ signBit σ y j = e ∧ signBit σ y q = f ∧
      (target σ x = target σ y → fourSum true a b c = fourSum true d e f) := by
  obtain ⟨w,hw⟩ := cube_of_four h hi hl
  refine ⟨_,_,hw.dom a b c,hw.dom d e f,hw.same a b c d e f,hw.left _ _ _,hw.right _ _ _,
    hw.third _ _ _,hw.left _ _ _,hw.right _ _ _,hw.third _ _ _,fun eq => ?_⟩
  rw [fourSum.major,fourSum.major,hw.visible _ _ _ _ _ _ eq]

end IndependentFour

namespace Comparison
variable (h : Comparison σ τ x y p b)
include h

def reversed (σ : State145) (p u i j q : Nat) : Bool :=
  !(xor (σ.dir p u) (xor (σ.dir p i) (xor (σ.dir p j) (σ.dir p q))))

theorem across (hv : τ.Dom v) :
    σ.Dom (xorDir v (σ.dir p)) ∧ xor11 x y (xorDir v (σ.dir p)) = !b := by
  obtain ⟨hv',e⟩ := (h.dom _).mp hv
  refine ⟨dom_translate hv' (generator σ h.pivot),?_⟩
  rw [h.linear.map_xor,e,show xor11 x y (σ.dir p) = true from
    bne_iff_ne.mpr h.different,Bool.xor_true]

theorem across_bit (v : Bits) (hl : r ∈ τ.Re) (ne : r ≠ x) :
    signBit σ (xorDir v (σ.dir p)) r = xor (signBit τ v r) (σ.dir p r) := by
  simp [signBit,xorDir,h.signs hl ne]

end Comparison
end KnuthChart
