import KnuthConjecture.Small.ThreeGateCount
import KnuthConjecture.Small.L4Structural

set_option autoImplicit false

/-- All three quadratic terms force the cubic term if a three-gate
circuit contains at most one XOR. -/
theorem three_gate_one_xor_triangle_forces_cubic
    (d : Circuit)
    (hwf : WFFrom 0 d)
    (hlen : d.length = 3)
    (hX : Xcount d ≤ 1)
    (h01 : pairCoeff01 (circuitOutput d) = true)
    (h02 : pairCoeff02 (circuitOutput d) = true)
    (h12 : pairCoeff12 (circuitOutput d) = true) :
    cubicCoeff012 (circuitOutput d) = true := by
  apply Bool.ne_false_iff.mp
  intro flat
  have lower := ThreeFaces.xor_bound hwf hlen (ThreeFaces.triangle h01 h02 h12 flat).separated
  omega

/-- Every three-gate circuit testing equality of three bits uses exactly two XORs. -/
theorem smallSpectrum30 : L4Structural.SmallSpectrum30 := by
  intro d hwf hcomp hlen
  have hle : Xcount d ≤ 2 :=
    mod30_3_xcount_le_two d hwf hcomp hlen
  have hge : 2 ≤ Xcount d :=
    xcount_ge_two_of_triangle_lemma d hcomp (by
      intro hX h01 h02 h12
      exact three_gate_one_xor_triangle_forces_cubic
        d hwf hlen hX h01 h02 h12)
  omega
