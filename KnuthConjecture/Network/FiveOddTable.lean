import KnuthConjecture.Network.FiveTable
import KnuthConjecture.Network.SearchSplit

set_option autoImplicit false

/-! # The zero-sum test on five signs with a prescribed product -/

namespace KnuthNet.Five

open TableSearch

def parity (p : Bool) := neg p (codeXor four)

set_option maxHeartbeats 150000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem missing (p : Bool) : possible (goal false (parity p :: four)) 6 four = false := by
  -- Separate the first gate choices to bound the memory of each kernel reduction.
  rw [possible,ite_eq_right (by decide)]
  simp only [four,List.map_cons,List.map_nil,pairs,right,List.nil_append,List.cons_append,
    Bool.or_eq_false_iff,and_true]
  cases p
  all_goals repeat' apply And.intro
  all_goals apply stepThree (h := rfl)
  all_goals first | unfold tryGate | skip
  all_goals apply splitGate
  all_goals decide +kernel

theorem full (p : Bool) :
    possible (goal false (parity p :: four)) 5 (parity p :: four) = false := by
  cases p <;> decide +kernel

end KnuthNet.Five
