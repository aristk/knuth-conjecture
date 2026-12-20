import KnuthConjecture.Small.L3Def
import KnuthConjecture.Small.L4Lower7

set_option autoImplicit false
namespace LSmallExact
open L3StructuralLower

theorem tableEval_xor (u v : Bool) : tableEval false true true false u v = xor u v := by
  cases u <;> cases v <;> rfl

theorem tableEval_xnor (u v : Bool) : tableEval true false false true u v = !(xor u v) := by
  cases u <;> cases v <;> rfl

theorem tableEval_and (u v : Bool) : tableEval false false false true u v = (u && v) := by
  cases u <;> cases v <;> rfl

/-- `u ∧ ¬v`. -/
theorem tableEval_and_not (u v : Bool) : tableEval false false true false u v = (u && !v) := by
  cases u <;> cases v <;> rfl

theorem bitN_le (b : Bool) : bitN b ≤ 1 := by
  cases b <;> simp [bitN]

theorem MOD3_3_eq (r : Nat) (x : Nat → Bool) :
    MOD 3 r 3 x = decide ((bitN (x 0) + bitN (x 1) + bitN (x 2)) % 3 = r % 3) := by
  unfold MOD
  rw [popcountBelow_three]

/-- Two bits agree iff their `bitN` values do. -/
theorem xnor_eq_decide (a b : Bool) : (!(xor a b)) = decide (bitN a = bitN b) := by
  cases a <;> cases b <;> decide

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
