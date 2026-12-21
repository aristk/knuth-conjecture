import KnuthConjecture.Network.SignBasis
import KnuthConjecture.Network.GateMasks

set_option autoImplicit false
set_option exponentiation.threshold 2048

/-! # A necessary finite test for an answer-complementing translation -/

namespace KnuthNet.TableSearch
open KnuthMatrix KnuthChart KnuthEquality

/-- Try arbitrary flips of the displayed signs. This includes every
    actual translation and need not check their linear relations. -/
def complement (L : List Nat) : Bool :=
  let mask := 2^2048-1
  let t := indicator false L
  (allMasks L.length).any fun w =>
    Nat.beq ((t ^^^ indicator false (List.zipWith neg w L)) &&& mask) mask

variable {σ : State145} {T L : List Nat} {f : Nat → Nat}

theorem complement_of_anti (ha : Anti σ) (hi : Inst11 σ) (hb : Balanced σ)
    (ht : σ.Re.Perm T) (he : T.map f = L)
    (hr : ∀ i, i < 2048 → ∃ x, σ.Dom x ∧ ∀ j ∈ σ.Re, oriented σ false x j = (f j).testBit i) :
    complement L = true := by
  obtain ⟨z,hz,hf⟩ := ha
  have hc : Oriented σ false false := hb.1
  subst L
  refine List.any_eq_true.mpr ⟨T.map z,mem_allMasks_iff145.mpr (by simp),?_⟩
  rw [Nat.beq_eq,List.zipWith_map,List.zipWith_self]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_xor]
  by_cases e : i < 2048
  · rw [decide_eq_true e,Bool.and_true]
    obtain ⟨x,hx,eq⟩ := hr _ e
    have old (g : Nat → Nat) (y : Bits) (hy : ∀ j ∈ σ.Re, oriented σ false y j = (g j).testBit i) :
        (indicator false (T.map g)).testBit i = target σ y := by
      rw [Bool.eq_iff_iff,indicator_bit _ _ _ e,hc.target hi,total,List.map_map]
      simp only [Function.comp_def]
      rw [sum_map_perm_int145 _ ht.symm,List.map_congr_left
        (show ∀ j ∈ σ.Re, signZ ((g j).testBit i) = signZ (oriented σ false y j) from
          fun j hj => congrArg signZ (hy j hj).symm)]
    rw [old f _ eq,old _ (xorDir x z)]
    · exact hf x hx
    intro j hj
    rw [neg_bit _ _ _ e,← eq j hj]
    simp [oriented,signBit,xorDir,Bool.xor_comm]
  simp [e]

#print axioms complement_of_anti
end KnuthNet.TableSearch
