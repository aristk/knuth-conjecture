import KnuthConjecture.Network.Variation
import KnuthConjecture.Network.SevenTable
import KnuthConjecture.Network.ChoiceTable

set_option autoImplicit false

/-! # Kernel checks for complementary inputs at ranks four and five -/

namespace KnuthNet.TableSearch.Variation

open Seven

def four := [0,1,2,3].map column
def six (p : Bool) := neg p (codeXor (five.take 3)) :: five

set_option maxHeartbeats 60000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem all_four : scan false (goal false four) 6 true [] false (four.map (pack 0)) = false := by
  rw [scan,if_neg (by decide)]
  simp only [four,List.map_cons,List.map_nil,pairs,right,Bool.or_eq_false_iff,
    and_true,List.nil_append,List.cons_append]
  all_goals repeat' apply And.intro
  all_goals decide +kernel

theorem trio (p : Bool) :
    scan false (goal false (six p)) 7 true [] false (five.map (pack 1)) = false := by
  rw [scan,if_neg (by decide)]
  simp only [five,List.map_cons,List.map_nil,pairs,right,Bool.or_eq_false_iff,
    and_true,List.nil_append,List.cons_append]
  cases p <;> repeat' apply And.intro
  all_goals decide +kernel

theorem trio_all (p : Bool) :
    scan false (goal false (six p)) 6 true [] false ((six p).map (pack 1)) = false := by
  cases p <;> decide +kernel

#print axioms all_four
#print axioms trio
#print axioms trio_all

end KnuthNet.TableSearch.Variation
