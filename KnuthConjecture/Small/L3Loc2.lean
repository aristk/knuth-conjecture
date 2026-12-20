import KnuthConjecture.Small.L3Permute

/-- A gate's value, given the input and the values of earlier gates. -/
def B2Gate.eval (g : B2Gate) (x : Nat → Bool) (prior : List Bool) : Bool :=
  tableEval g.t00 g.t01 g.t10 g.t11 (getWire x prior g.lhs) (getWire x prior g.rhs)
