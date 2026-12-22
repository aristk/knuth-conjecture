import KnuthConjecture.Network.FormulaShift
import KnuthConjecture.Network.SignBasis
import KnuthConjecture.Network.SignView

set_option autoImplicit false

/-! # The derivative at one of five independent signs

Normalize the nonzero bias to +1. Changing sign i leaves the answer
unchanged exactly when the other four signs sum to -1 modulo three.
The patterns ---- and -+++ both do. No shift reversing the first of
those four signs can preserve this property on both patterns.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthNet.Formula KnuthEquality

variable {σ : State145} {b : Bool} {z w x : Bits} {i j : Nat}

private def val (σ : State145) (b : Bool) (x : Bits) (i : Nat) : Int :=
  signZ (oriented σ b x i)

private theorem shifted (σ : State145) (b : Bool) (x w : Bits) (i : Nat) :
    oriented σ b (xorDir x w) i = xor (oriented σ b x i) (w i) := by
  simp only [oriented, signBit, xorDir, Bool.xor_assoc]

private theorem at_leaf (hi : Inst37 σ) (hb : Oriented σ b true) (h : Solo σ i z)
    (x : Bits) : derivative z (target σ) x = false ↔
      (1 + ((σ.Re.erase i).map (val σ b x)).sum) % 3 = 0 := by
  have rest (j) (hj : j ∈ σ.Re.erase i) : val σ b (xorDir x z) j = val σ b x j := by
    obtain ⟨ne, mem⟩ := hi.normal.Renodup.mem_erase_iff.mp hj
    rw [val, shifted, h.rest _ mem ne, Bool.xor_false]
    rfl
  have split (y : Bits) : target σ y = true ↔
      (1 + (val σ b y i + ((σ.Re.erase i).map (val σ b y)).sum)) % 3 = 0 := by
    rw [hb.target (inst11_of_inst37 hi), sum_map_perm_int145 _ (List.perm_cons_erase h.real)]
    rfl
  have eq : val σ b (xorDir x z) i = -val σ b x i := by
    simp only [val, shifted, h.flip, Bool.xor_true]
    cases oriented σ b x i <;> simp [signZ]
  have unit : val σ b x i = 1 ∨ val σ b x i = -1 := by unfold val signZ; split <;> simp
  rw [show derivative z (target σ) x = false ↔ target σ x = target σ (xorDir x z) from
    ⟨fun ht => bxor_false145 ht, fun ht => by rw [derivative, ht, Bool.xor_self]⟩,
    Bool.eq_iff_iff, split, split, eq, List.map_congr_left rest]
  omega

theorem Solo.rigid_derivative (h : Solo σ i z) (hi : Inst37 σ) (hm : σ.Re.length = 5)
    (free : FreeOn σ σ.Re) (hb : Oriented σ b true)
    (same : Moves σ w (derivative z (target σ)) false) :
    ∀ j ∈ σ.Re, j ≠ i → w j = false := by
  intro j hj ne
  apply Bool.eq_false_iff.mpr
  intro hwj
  let L := (σ.Re.erase i).erase j
  have nd := hi.normal.Renodup
  have hjL : j ∈ σ.Re.erase i := nd.mem_erase_iff.mpr ⟨ne, hj⟩
  have len : L.length = 3 := by
    rw [List.length_erase_of_mem hjL, List.length_erase_of_mem h.real, hm]
  have left (t) (ht : t ∈ L) : t ≠ j ∧ t ∈ σ.Re := by
    obtain ⟨nt, ht⟩ := (nd.erase i).mem_erase_iff.mp ht
    exact ⟨nt, (nd.mem_erase_iff.mp ht).2⟩
  have test (u : Bits) (d : Bool) (hu : σ.Dom u) (hj' : oriented σ b u j = true)
      (rest : ∀ t ∈ L, oriented σ b u t = d) :
      (2 + (L.map (val σ b (xorDir u w))).sum) % 3 = 0 := by
    have old : derivative z (target σ) u = false := by
      rw [at_leaf hi hb h, sum_map_perm_int145 _ (List.perm_cons_erase hjL), List.map_cons,
        List.sum_cons, List.map_congr_left (show ∀ t ∈ L, val σ b u t = Function.const Nat (signZ d) t from
          fun t ht => congrArg signZ (rest t ht)), List.map_const, List.sum_replicate_int, len]
      simp only [val, hj']
      cases d <;> simp [signZ] <;> omega
    have new := (at_leaf hi hb h _).mp ((bxor_false145 (same u hu)).symm.trans old)
    rw [sum_map_perm_int145 _ (List.perm_cons_erase hjL), List.map_cons, List.sum_cons,
      show val σ b (xorDir u w) j = 1 by rw [val, shifted, hj', hwj]; rfl] at new
    change (1 + (1 + (L.map (val σ b (xorDir u w))).sum)) % 3 = 0 at new
    omega
  obtain ⟨u, hu, eu⟩ := free.oriented b (fun _ => true)
  obtain ⟨v, hv, ev⟩ := free.oriented b (fun t => decide (t = j))
  have a := test u true hu (eu j hj) (fun t ht => eu t (left t ht).2)
  have e (t) (ht : t ∈ L) : oriented σ b v t = false := by
    rw [ev t (left t ht).2, decide_eq_false (left t ht).1]
  have c := test v false hv (by simp [ev j hj]) e
  have opp (t) (ht : t ∈ L) :
      val σ b (xorDir u w) t + val σ b (xorDir v w) t = Function.const Nat (0 : Int) t := by
    rw [val, val, shifted, shifted, eu _ (left t ht).2, e t ht]
    cases w t <;> simp [signZ]
  have total := sum_map_add_int L (val σ b (xorDir u w)) (val σ b (xorDir v w))
  rw [List.map_congr_left opp, List.map_const, List.sum_replicate_int, Int.mul_zero] at total
  omega

/-- Both phases of a free sign occur at accepting points. Flipping it
    rejects in either case, contradicting a uniform orientation. -/
theorem Solo.not_unate (h : Solo σ i z) (hi : Inst37 σ) (hm : σ.Re.length = 5)
    (free : FreeOn σ σ.Re) (hb : Oriented σ b true) :
    ¬Unate σ z (coord i) (target σ) := by
  rintro ⟨a, ha⟩
  have fixed (x) (hx : σ.Dom x) (t : target σ x = true) : xor a (x i) = true := by
    have d : derivative z (target σ) x = true := by
      rw [derivative, t, Bool.eq_false_iff.mpr (h.exclusive hi t), Bool.xor_false]
    exact (ha x hx d).symm.trans t
  let L := σ.Re.erase i
  have len : L.length = 4 := by rw [List.length_erase_of_mem h.real, hm]
  let P := i :: L.take 2
  let R := L.drop 2
  have eq : σ.Re.Perm (P ++ R) := by
    simpa [P, R, L] using List.perm_cons_erase h.real
  have nd := eq.nodup_iff.mp hi.normal.Renodup
  have lp : P.length = 3 := by simp [P, len]
  have lr : R.length = 2 := by simp [R, len]
  have ex (d : Bool) : ∃ x, σ.Dom x ∧ target σ x = true ∧ oriented σ b x i = d := by
    obtain ⟨x, hx, ev⟩ := free.oriented b (fun t => if t ∈ P then d else false)
    have ep (t) (ht : t ∈ P) : oriented σ b x t = d := by
      rw [ev t (eq.mem_iff.mpr (List.mem_append_left _ ht)), ite_eq_left ht]
    have er (t) (ht : t ∈ R) : oriented σ b x t = false := by
      rw [ev t (eq.mem_iff.mpr (List.mem_append_right _ ht))]
      exact ite_eq_right (fun m => (List.nodup_append.mp nd).2.2 t m t ht rfl)
    refine ⟨x, hx, ?_, ep i List.mem_cons_self⟩
    rw [hb.target (inst11_of_inst37 hi), sum_map_perm_int145 _ eq, List.map_append,
      List.sum_append, List.map_congr_left (show ∀ t ∈ P,
        signZ (oriented σ b x t) = Function.const Nat (signZ d) t from
          fun t ht => congrArg signZ (ep t ht)), List.map_congr_left (show ∀ t ∈ R,
        signZ (oriented σ b x t) = Function.const Nat (signZ false) t from
          fun t ht => congrArg signZ (er t ht)), List.map_const, List.map_const,
      List.sum_replicate_int, List.sum_replicate_int, lp, lr]
    cases d <;> simp [signZ] <;> omega
  obtain ⟨x, hx, tx, ex'⟩ := ex false
  obtain ⟨y, hy, ty, ey⟩ := ex true
  have eqi := Bool.xor_right_inj.mp ((fixed x hx tx).trans (fixed y hy ty).symm)
  exact Bool.false_ne_true (ex'.symm.trans ((congrArg (xor b) ((signBit_eq σ i).mpr eqi)).trans ey))

#print axioms Solo.rigid_derivative
#print axioms Solo.not_unate

end KnuthChart
