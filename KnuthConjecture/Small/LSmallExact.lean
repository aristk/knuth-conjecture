import KnuthConjecture.Small.L3Def
import KnuthConjecture.Small.L4Lower7

set_option autoImplicit false
namespace LSmallExact
open L3StructuralLower

theorem tableEval_xor (u v : Bool) : tableEval false true true false u v = xor u v := by
  rw [tableEval_anf]
  bool_ring

theorem tableEval_xnor (u v : Bool) : tableEval true false false true u v = !(xor u v) := by
  rw [tableEval_anf]
  bool_ring

theorem tableEval_and (u v : Bool) : tableEval false false false true u v = (u && v) := by
  rw [tableEval_anf]
  bool_ring

/-- `u ∧ ¬v`. -/
theorem tableEval_and_not (u v : Bool) : tableEval false false true false u v = (u && !v) := by
  rw [tableEval_anf]
  bool_ring

theorem bitN_le (b : Bool) : bitN b ≤ 1 := by
  cases b <;> simp [bitN]

theorem MOD3_3_eq (r : Nat) (x : Nat → Bool) :
    MOD 3 r 3 x = decide ((bitN (x 0) + bitN (x 1) + bitN (x 2)) % 3 = r % 3) := by
  unfold MOD
  rw [popcountBelow_three]

/-- Two bits agree iff their `bitN` values do. -/
theorem xnor_eq_decide (a b : Bool) : (!(xor a b)) = decide (bitN a = bitN b) := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_true_eq,
    show xor a b = (a != b) from rfl, bne_eq_false_iff_eq]
  have code (x : Bool) : bitN x = 1 ↔ x = true := by simp [bitN]
  exact ⟨fun h => congrArg bitN h, fun h => Bool.eq_iff_iff.mpr (by rw [← code, ← code, h])⟩

theorem witness_r0_output (x : Nat → Bool) :
    witness_r0.output x = MOD 3 0 3 x := by
  simp only [witness_r0, B2Circuit.output, runB2Aux, getWire, List.nil_append,
    List.cons_append, List.getD_cons_zero, List.getD_cons_succ, tableEval_xor,
    tableEval_xnor, tableEval_and_not]
  rw [xnor_eq_decide, xnor_eq_decide, MOD3_3_eq, ← Bool.decide_and]
  have h0 := bitN_le (x 0)
  have h1 := bitN_le (x 1)
  have h2 := bitN_le (x 2)
  apply decide_eq_decide.mpr
  omega

end LSmallExact
