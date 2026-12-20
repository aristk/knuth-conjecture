import KnuthConjecture.Network.SignTable

set_option autoImplicit false

/-! # Six signs of rank five

The sixth sign is a signed product of a subset of the other five.
Put the two arguments of the first gate first, then order each group
so the factors come before the other signs. Only the two counts of
factors, the phase, the bias and the presence of the sixth input matter.
-/

namespace KnuthNet.Six

open TableSearch

def factors (a d : Nat) := [0,1].take a ++ [2,3,4].take d

def last (a d : Nat) (p : Bool) := neg p (codeXor ((factors a d).map column))

def limit (a d : Nat) (c : Bool) : Nat :=
  if a + d = 2 ∨ (c = false ∧ (a + d) % 2 = 1) then 11 else 12

def search (a d : Nat) (p c read : Bool) : Bool :=
  let z := last a d p
  let t := goal c (z :: [0,1,2,3,4].map column)
  let rest := [2,3,4].map column
  first t (limit a d c - (if read then 6 else 5)) (column 0) (column 1)
    (if read then z :: rest else rest)

end KnuthNet.Six
