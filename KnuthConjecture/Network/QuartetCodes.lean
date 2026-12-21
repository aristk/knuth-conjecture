import KnuthConjecture.Network.VisibleSelector

set_option autoImplicit false

/-! # Codes for the three chosen signs of a quartet -/

namespace KnuthChart
open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}


abbrev CodeBit := Bool → Bool → Bool → Bool

def fourth (d i j q : Bool) : Bool := xor d (xor i (xor j q))

def fourSum (d i j q : Bool) : Int :=
  signZ (fourth d i j q) + (signZ i + (signZ j + signZ q))

def Distinguishes (d : Bool) (F G : CodeBit) : Prop :=
  ∀ i j q x y z, F i j q = F x y z → G i j q = G x y z →
    fourSum d i j q = fourSum d x y z

theorem fourth.neg (a b c d : Bool) (eq : xor b c = xor a (!d)) : a = fourth true b c d := by
  decide +revert

theorem fourSum.major (a b c : Bool) :
    fourSum true a b c = 2 * signZ (KnuthChart.major a b c) := by decide +revert

theorem fourSum.flip (p d i j q : Bool) : fourSum d (xor p i) (xor p j) (xor p q) =
    signZ p * fourSum d i j q := by decide +revert

theorem fourSum.mod_eq (d a b c x y z : Bool)
    (e : fourSum d a b c % 3 = fourSum d x y z % 3) : fourSum d a b c = fourSum d x y z := by
  decide +revert

theorem separate_residues (s t c m : Int)
    (hc : m % 3 ≠ (s + t - c) % 3) (he : (s + (c + m)) % 3 = 0 ↔ (t + (c + m)) % 3 = 0) :
    s % 3 = t % 3 := by
  have residual (x : Int) : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rw [Int.add_emod s,Int.add_emod t,Int.add_emod c] at he
  rw [Int.sub_emod,Int.add_emod s] at hc
  rcases residual s with ss|ss|ss <;> rcases residual t with tt|tt|tt <;>
    rcases residual c with cc|cc|cc <;> rcases residual m with mm|mm|mm <;>
    simp [ss,tt,cc,mm] at hc he ⊢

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
