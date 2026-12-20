import KnuthConjecture.Small.L3B2

/-- `g0 = x1 <-> x2`, `g1 = x0 + x2`, `g2 = g0 AND NOT g1`: true exactly
    when all three inputs agree, i.e. on `000` and `111`, which is
    `popcount = 0 (mod 3)`. -/
def witness_r0 : B2Circuit :=
  { gates :=
      [ ⟨true,  false, false, true,  Wire.inp 1, Wire.inp 2⟩     -- x1 <-> x2
      , ⟨false, true,  true,  false, Wire.inp 0, Wire.inp 1⟩     -- x0 + x1
      , ⟨false, false, true,  false, Wire.gate 0, Wire.gate 1⟩ ] -- g0 AND NOT g1
    out := Wire.gate 2 }

theorem witness_r0_wf : witness_r0.WF := by
  simp [witness_r0, B2Circuit.WF, B2WFFrom, wireRefOk]
