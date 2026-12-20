import KnuthConjecture.Small.L4InputANDXorConsumerBypassFrontier
import KnuthConjecture.Small.L4OutputBypassR2Closure

set_option autoImplicit false
namespace L4InputANDXorConsumerAllTrueImpossible
open L4Canonical
open L4Structural
open L4R3CascadeLength
open L4R3Antichain
open L4R3RestrictionBridge
open L4InputANDXorConsumerOutputBoundary
open L4InputANDXorConsumerBypassFrontier
open L4OutputBypassR2Closure

/--
The explicit all-TRUE branch of the canonical input-AND/XOR-consumer
configuration is impossible.

The hypotheses are exactly the structural package supplied by
`canonical40_two_second_xor_readers`, after the two input polarities of the
direct AND have been specialized to `true`.

First the output-boundary theorem forces the named XOR consumer `q` to be
the output gate.  Fixing the left raw input to `true` then makes

* `p`  -- the direct input AND,
* `q`  -- its named XOR consumer/output, and
* `ri` -- the distinct second XOR reader of that raw input

simultaneously degenerate.  The first and third are internal.  After dropping
the fixed raw input, the six-gate circuit computes `MOD(3,2,3)`.  The general
output-bypass closure theorem then gives the contradiction.
-/
theorem canonical40_explicit_all_true_impossible
    (c : Circuit)
    (hcan : Canonical40 c)
    {p q i j ri rj : Nat}
    {cc aq ari arj : Bool}
    (hpq : p < q)
    (hq : q < c.length)
    (hi : i < 4)
    (hj : j < 4)
    (hij : i ≠ j)
    (hfn :
      (c.getD p GATE_DEFAULT).fn =
        GateFn.andLike true true cc)
    (hL :
      (c.getD p GATE_DEFAULT).lhs =
        .inp i)
    (hR :
      (c.getD p GATE_DEFAULT).rhs =
        .inp j)
    (hqfn :
      (c.getD q GATE_DEFAULT).fn =
        GateFn.xorLike aq)
    (hqread : ReadsGateAt c q p)
    (hri : ri < c.length)
    (hrip : ri ≠ p)
    (hriq : ri ≠ q)
    (hriFn :
      (c.getD ri GATE_DEFAULT).fn =
        GateFn.xorLike ari)
    (hriRead :
      (c.getD ri GATE_DEFAULT).lhs = .inp i ∨
      (c.getD ri GATE_DEFAULT).rhs = .inp i)
    (hrj : rj < c.length)
    (hrjp : rj ≠ p)
    (hrjq : rj ≠ q)
    (hrjFn :
      (c.getD rj GATE_DEFAULT).fn =
        GateFn.xorLike arj)
    (hrjRead :
      (c.getD rj GATE_DEFAULT).lhs = .inp j ∨
      (c.getD rj GATE_DEFAULT).rhs = .inp j) :
    False := by
  have hqOut :
      q + 1 = c.length :=
    canonical40_all_true_forces_named_consumer_output
      c hcan
      hpq hq hi hj hij
      hfn hL hR hqfn hqread
      hri hrip hriq hriFn hriRead
      hrj hrjp hrjq hrjFn hrjRead

  have hp : p < c.length := by omega

  have hblockI :
      BlockedDirectAndAt c i p true :=
    ⟨hp, true, true, cc, hfn,
      Or.inl ⟨hL, rfl⟩⟩

  let fixed := fixInput i true c

  have hpack :
      WFFrom 0 fixed ∧
      fixed.length = c.length ∧
      p + 1 < fixed.length ∧
      ri + 1 < fixed.length ∧
      q + 1 = fixed.length ∧
      DegenAllX fixed p ∧
      DegenAllX fixed q ∧
      DegenAllX fixed ri := by
    dsimp [fixed]
    exact
      all_true_output_consumer_three_degenerate_before_bypass
        c hcan hi hblockI
        hpq hq hqOut hqread
        hri hriq hriRead

  rcases hpack with
    ⟨hwfFixed, hlenFixed,
      hpInternal, hriInternal, hqOutFixed,
      hdegP, hdegQ, hdegRi⟩

  have hlen6 :
      fixed.length = 6 := by
    rw [hlenFixed]
    exact hcan.1.2.2

  have hqFixed :
      q < fixed.length := by omega

  have hcompDrop :
      ∀ x : Nat → Bool,
        circuitOutput
            (dropCircuit4 i fixed) x =
          MOD 3 2 3 x := by
    intro x
    dsimp [fixed]
    simpa [restrictCircuit4] using
      restrictCircuit4_true_computes_r2
        c hcan.1.2.1 hi x

  have hpri : p ≠ ri := by
    intro h
    exact hrip h.symm

  exact
    length6_r2_output_degenerate_with_two_internal_impossible
      fixed hwfFixed hlen6 i hcompDrop
      hqFixed hqOutFixed
      hpInternal hriInternal hpri
      hdegQ hdegP hdegRi

end L4InputANDXorConsumerAllTrueImpossible
