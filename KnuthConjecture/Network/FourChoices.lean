import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.ThreeInputs
import KnuthConjecture.Network.IndependentFour

set_option autoImplicit false

/-! # Free assignment of the three signs and the majority test -/

namespace KnuthChart
open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

theorem major.not_all (x y z : Bool) : major (!x) (!y) (!z) = !(major x y z) := by
  by_cases h : x = y
  · subst y
    cases x <;> simp [major]
  rw [Bool.eq_not_of_ne h]
  cases y <;> simp [major]

theorem major.xor (b x y z : Bool) :
    major (Bool.xor b x) (Bool.xor b y) (Bool.xor b z) = Bool.xor b (major x y z) := by
  cases b <;> simp [major.not_all]

def sides (σ : State145) (v : Bits) (i j q : Nat) :=
  major (signBit σ v i) (signBit σ v j) (signBit σ v q)

namespace IndependentFour
variable (h : IndependentFour σ u i j q)
include h

theorem choose (hi : Inst37 σ) (hv : σ.Dom v) (a b c : Bool) :
    ∃ z, σ.Dom z ∧ signBit σ z i = a ∧ signBit σ z j = b ∧ signBit σ z q = c ∧
      ∀ t ∈ σ.Re, t ∉ [u,i,j,q] → z t = v t := by
  obtain ⟨W,hw⟩ := h.group
  have hn := hw.nodup_iff.mp hi.normal.Renodup
  have mem (t) (ht : t ∈ [u,i,j,q]) : t ∈ σ.Re :=
    hw.mem_iff.mpr (by simp at ht ⊢; grind)
  simp at hn
  obtain ⟨x,hx,xi,_,rx⟩ := h.left.select (xor (signBit σ v i) a)
  obtain ⟨y,hy,yj,_,ry⟩ := h.right.select (xor (signBit σ v j) b)
  obtain ⟨l,hl,lq,_,rl⟩ := h.third.select (xor (signBit σ v q) c)
  have mi := mem i (by simp)
  have mj := mem j (by simp)
  have mq := mem q (by simp)
  have undo (s v a : Bool) : xor s (xor v (xor (xor s v) a)) = a := xor_unshift _ _ _
  refine ⟨_,dom_translate hv ((hx.add hy).add hl),?_,?_,?_,?_⟩
  · simp only [signBit,xorDir,xi,ry _ mi (by grind) (by grind),rl _ mi (by grind) (by grind),Bool.xor_false,undo]
  · simp only [signBit,xorDir,yj,rx _ mj (by grind) (by grind),rl _ mj (by grind) (by grind),Bool.xor_false,Bool.false_xor,undo]
  · simp only [signBit,xorDir,lq,rx _ mq (by grind) (by grind),ry _ mq (by grind) (by grind),Bool.xor_false,Bool.false_xor,undo]
  intro t ht hn
  simp at hn
  simp [xorDir,rx t ht hn.2.1 hn.1,ry t ht hn.2.2.1 hn.1,rl t ht hn.2.2.2 hn.1]

theorem total (hv : σ.Dom v) :
    term σ v u + (term σ v i + (term σ v j + term σ v q)) = 2 * signZ (sides σ v i j q) := by
  have id (a b c d : Bool) (eq : xor b c = xor a (!d)) :
      signZ a + (signZ b + (signZ c + signZ d)) = 2 * signZ (major b c d) := by
    rw [fourth.neg _ _ _ _ eq]
    exact fourSum.major _ _ _
  exact id _ _ _ _ (h.negative _ hv)

theorem answer (hi : Inst37 σ) (hv : σ.Dom v) (hz : σ.Dom z)
    (same : ∀ t ∈ σ.Re, t ∉ [u,i,j,q] → z t = v t)
    (eq : sides σ v i j q = sides σ z i j q) : target σ v = target σ z := by
  obtain ⟨W,hw⟩ := h.group
  have nd := List.nodup_append.mp
    (show ([u,i,j,q] ++ W).Nodup from hw.nodup_iff.mp hi.normal.Renodup)
  have ss (t) (ht : t ∈ W) : term σ z t = term σ v t := by
    have old := hw.mem_iff.mpr (show t ∈ u::i::j::q::W by simp [ht])
    exact congrArg signZ ((signBit_eq σ t).mpr (same t old (fun e => nd.2.2 _ e _ ht rfl)))
  rw [Bool.eq_iff_iff,target_iff (inst11_of_inst37 hi),target_iff (inst11_of_inst37 hi),
    sum_map_perm_int145 _ hw,sum_map_perm_int145 (term σ z) hw]
  simp only [List.map_cons,List.sum_cons,List.map_congr_left ss]
  have h1 := h.total hv
  have h2 := h.total hz
  rw [eq] at h1
  omega

theorem sensitive (hi : Inst37 σ) (len : 4 < σ.Re.length) :
    ∃ v, σ.Dom v ∧ ∀ x y, σ.Dom x → σ.Dom y →
      (∀ t ∈ σ.Re, t ∉ [u,i,j,q] → x t = v t) →
      (∀ t ∈ σ.Re, t ∉ [u,i,j,q] → y t = v t) →
      target σ x = target σ y → sides σ x i j q = sides σ y i j q := by
  obtain ⟨W,hw⟩ := h.group
  have nd := List.nodup_append.mp
    (show ([u,i,j,q] ++ W).Nodup from hw.nodup_iff.mp hi.normal.Renodup)
  have sub : W ⊆ σ.Re := fun t ht => hw.mem_iff.mpr (by simp [ht])
  have ne : W ≠ [] := by intro e;rw [hw.length_eq,e] at len;simp at len
  obtain ⟨z,hz,nz⟩ := signs_vary hi sub nd.2.1 ne σ.sign (-bias σ)
  change (W.map (term σ z)).sum % 3 ≠ _ at nz
  refine ⟨_,hz,?_⟩
  intro x y hx hy sx sy same
  have sum (v) (hv : σ.Dom v) (s : ∀ t ∈ σ.Re, t ∉ [u,i,j,q] → v t = z t) :
      target σ v = true ↔ (bias σ + 2 * signZ (sides σ v i j q) + (W.map (term σ z)).sum) % 3 = 0 := by
    have hs (t) (ht : t ∈ W) : term σ v t = term σ z t :=
      congrArg signZ ((signBit_eq σ t).mpr (s t (sub ht) (fun e => nd.2.2 _ e _ ht rfl)))
    rw [target_iff (inst11_of_inst37 hi),sum_map_perm_int145 _ hw]
    simp only [List.map_cons,List.sum_cons,List.map_congr_left hs]
    have := h.total hv
    omega
  have eq := Bool.eq_iff_iff.mp same
  rw [sum _ hx sx,sum _ hy sy] at eq
  cases ex : sides σ x i j q <;> cases ey : sides σ y i j q <;>
    simp [ex,ey,signZ] at eq ⊢ <;> omega

end IndependentFour
end KnuthChart
