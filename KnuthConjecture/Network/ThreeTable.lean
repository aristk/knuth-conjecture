import KnuthConjecture.Network.SiblingSearch
import KnuthConjecture.Network.SevenTable

set_option autoImplicit false
set_option exponentiation.threshold 2048

/-! # The three groups at index three

For six inputs take comparisons of assignments with
all single and double changes. Hold the highest changed bit at zero
in the starting row since the order of the two assignments is immaterial.
For five inputs the original table already compares all assignments.
-/

namespace KnuthNet.Three

open TableSearch

def column6 (j : Nat) : Nat :=
  let stripe (n : Nat) := (2^32 - 1) / (2^(2^n) + 1) * 2^(2^n)
  let masks : List Nat := [1,2,4,8,16,32,3,5,9,17,33,6,10,18,34,12,20,36,24,40,48]
  let block (m : Nat) :=
    let x := if m >>> j == 1 then 0 else stripe (if m < 2^j then j-1 else j)
    let y := if m.testBit j then (2^32 - 1) ^^^ x else x
    x ||| (y <<< 1024)
  masks.foldr (fun m r => (r <<< 32) ||| block m) 0

def six := [0,1,2,3,4,5].map column6

def signs (p q r : Bool) :=
  neg p (column6 0 ^^^ column6 1) :: neg q (column6 2 ^^^ column6 3) ::
    neg r (column6 4 ^^^ column6 5) :: six

def pairFive (p q c : Bool) :=
  avoid (goal c (Seven.signs 0 2 2 p q)) (column 0) (column 1) 5 Seven.five

def pairSix (p q r c : Bool) :=
  avoid (goal c (signs p q r)) (column6 0) (column6 1) 6 six

def trialSix (p q r c : Bool) :=
  possible (goal c (signs p q r)) 6 six

set_option maxHeartbeats 5000000
set_option Elab.async false

open KnuthMatrix KnuthChart

theorem five_checked (p q c : Bool) : pairFive p q c = false := by
  cases p <;> cases q <;> cases c <;> decide +kernel

set_option maxHeartbeats 30000000 in
theorem six_checked (p q r c : Bool) : trialSix p q r c = true →
    ((if c then 1 else 0) + signZ p + signZ q + signZ r) % 3 = 0 ∧
      pairSix p q r c = false := by
  cases p <;> cases q <;> cases r <;> cases c <;> decide +kernel

#print axioms five_checked
#print axioms six_checked

end KnuthNet.Three
