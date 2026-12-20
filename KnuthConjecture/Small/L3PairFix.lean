import KnuthConjecture.Small.L3G2

/-- `delta(n,r) = [n + r = 0 (mod 3)]`, the correction in
    `K(n,r) = 3n - 5 - delta`. -/
def knuthDelta (n r : Nat) : Nat := if (n + r) % 3 = 0 then 1 else 0

/-- `K(n,r) = 3n - 5 - delta(n,r)`, the conjectured value of `L(n,r)`. -/
def knuthK (n r : Nat) : Nat := 3 * n - 5 - knuthDelta n r
