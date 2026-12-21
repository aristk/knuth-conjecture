import KnuthConjecture.Network.SevenTable
import KnuthConjecture.Network.PrivateSearch

set_option autoImplicit false

/-! # The pair forming the unique triangle in rank five -/

namespace KnuthNet.Six

open TableSearch

def marked := tag true (column 0) :: tag true (column 1) ::
  ([2,3,4].map column).map (tag false)

def separated (p c : Bool) :=
  apartSearch (goal c (neg p (column 0 ^^^ column 1) :: Seven.five)) 7 marked

set_option maxHeartbeats 60000000
set_option Elab.async false

theorem joined (p c : Bool) : separated p c = false := by
  rw [separated,apartSearch,if_neg (by decide)]
  simp only [marked,List.map_cons,List.map_nil,pairs,right,List.nil_append,List.cons_append,
    Bool.or_eq_false_iff,and_true]
  cases p <;> cases c <;> repeat' apply And.intro
  all_goals decide +kernel

#print axioms joined

end KnuthNet.Six
