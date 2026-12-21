import KnuthConjecture.Network.Variation
import KnuthConjecture.Network.SixTable

set_option autoImplicit false

/-! # Complementary rows when all six signs are in one relation -/

namespace KnuthNet.Six
open TableSearch TableSearch.Variation

def firstChange (t m x y : Nat) (R : List Nat) :=
  advance false t (m + 2 - (R.length + 2)) true []
    (fun p A c => scan false t m p A c) (pack 0 x) (pack 0 y) (R.map (pack 0))

def allSix (p read : Bool) :=
  let z := last 2 3 p
  let t := goal false (z :: [0,1,2,3,4].map column)
  let rest := [2,3,4].map column
  firstChange t (if read then 5 else 6) (column 0) (column 1) (if read then z :: rest else rest)

set_option maxHeartbeats 80000000
set_option maxRecDepth 10000
set_option Elab.async false

private theorem branch {t x y d : Nat} {R : List Nat}
    {k : Bool → List Nat → Bool → List Nat → Bool}
    (hd : 1 ≤ d)
    (a : check t (k (two x y) []) x y (Nat.ble (mark x + mark y) 1) false false R = false)
    (b : check t (k (two x y) []) x y (Nat.ble (mark x + mark y) 1) true false R = false)
    (c : check t (k (two x y) []) x y (Nat.ble (mark x + mark y) 1) false true R = false)
    (e : 1 < d → check t (k (two x y) []) x y (Nat.ble (mark x + mark y) 1) true true R = false) :
    advance false t d true [] k x y R = false := by
  cases d
  · omega
  rename_i d
  cases d
  · simp [advance,after,a,b,c]
  simp [advance,after,a,b,c,e (by omega)]

theorem checked_change (p read : Bool) : allSix p read = false := by
  cases read <;> cases p
  all_goals unfold allSix firstChange
  all_goals refine branch (by decide) ?_ ?_ ?_ ?_
  -- Check each possible truth table in a separate kernel reduction.
  all_goals try (intro hd; first | exact absurd hd (by decide) | clear hd)
  all_goals simp only [check,products,Bool.and_or_distrib_left,Bool.or_eq_false_iff]
  all_goals repeat' apply And.intro
  all_goals decide +kernel

#print axioms checked_change
end KnuthNet.Six
