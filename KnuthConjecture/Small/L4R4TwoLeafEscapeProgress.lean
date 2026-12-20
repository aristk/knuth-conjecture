import KnuthConjecture.Small.L4R4PrimaryExtractionProgress

set_option autoImplicit false
namespace L4R4TwoLeafEscapeProgress
open L4Canonical
open L4Parity
open L4R4PrimaryExtractionProgress
open L4ActualGraphCounts
open L4R1Extraction
open L4R1GoodCollision
open R1Star
open CircuitTwoBadBridge

/-- Two distinct direct degree-one primary inputs cannot feed the same
    branching XOR in a canonical MOD_3^{0,4} circuit. -/
theorem direct_two_degree_one_same_branch_impossible
    (c : Circuit) (hcan : Canonical40 c)
    {root i j : Nat} {bias : Bool}
    (hroot : root < c.length)
    (hfn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hbranch : 2 ≤ gateOutDeg c root)
    (hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (hleft : (c.getD root GATE_DEFAULT).lhs = Wire.inp i)
    (hright : (c.getD root GATE_DEFAULT).rhs = Wire.inp j)
    (hdi : inpOutDeg c i = 1)
    (hdj : inpOutDeg c j = 1) : False := by
  let Pi : PrivateXorInto c i root :=
    { carrier := Wire.inp i
      carrier_path := PrivateXorPath.input
      carrier_operand := Or.inl hleft
      input_deg1 := hdi }
  let Pj : PrivateXorInto c j root :=
    { carrier := Wire.inp j
      carrier_path := PrivateXorPath.input
      carrier_operand := Or.inr hright
      input_deg1 := hdj }
  have hwf : WF c := by
    simpa [WF] using hcan.1.1
  have hne : root ≠ root :=
    good_branch_positions_distinct
      (i := i) (j := j) (p := root) (q := root)
      0 (by omega) c hcan.1.2.1 hwf
      hi hj hij
      ⟨bias, Pi, hroot, hfn, hbranch⟩
      ⟨bias, Pj, hroot, hfn, hbranch⟩
  exact hne rfl

end L4R4TwoLeafEscapeProgress
