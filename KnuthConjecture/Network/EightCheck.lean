import KnuthConjecture.Network.Variation

set_option autoImplicit false
set_option exponentiation.threshold 2048

/-! # The balanced test of two disjoint negative quartets

Rows are paired across the two values of the answer. Each half has
32 rows. The most significant three input bits select a triple, the
other two free bits select one of the four triples with the other
majority. Reversing the low three bits changes the answer. -/

namespace KnuthNet.Eight

open KnuthMatrix TableSearch TableSearch.Variation

def repeat32 (x : Nat) := x * ((2^1024 - 1) / (2^32 - 1))

def expand32 : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => (if x % 2 = 1 then 2^32-1 else 0) ||| (expand32 n (x / 2) <<< 32)

def paired (negate : Bool) (x : Nat) :=
  repeat32 x ||| (expand32 32 (if negate then ((2^32-1) ^^^ x) else x) <<< 1024)

/-- The three low columns list 3, 5, 6, 7 for a triple of majority
    zero in the high columns, and 0, 1, 2, 4 otherwise. -/
def inputs := [paired true 0x222b2bbb, paired true 0x444d4ddd, paired true 0x888e8eee,
  paired false 0xf0f0f0f0, paired false 0xff00ff00, paired false 0xffff0000]

def signs (k d r : Nat) (p q : Bool) : List Nat :=
  let u := neg p (codeXor (inputs.take (k+d)))
  let v := neg q (codeXor (inputs.take k ++ (inputs.drop (k+d)).take r))
  u :: v :: inputs

set_option maxHeartbeats 60000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem excluded :
    scan false (goal false (signs 0 3 3 true true)) 8 true [] false (inputs.map (pack 1)) = false := by
  rw [scan,ite_eq_right (by decide)]
  simp only [inputs,List.map_cons,List.map_nil,pairs,right,Bool.or_eq_false_iff,
    and_true,List.nil_append,List.cons_append]
  all_goals repeat' apply And.intro
  all_goals decide +kernel

#print axioms excluded
end KnuthNet.Eight
