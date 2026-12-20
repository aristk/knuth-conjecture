import KnuthConjecture.Small.L4InputANDXorConsumerFalseOutputBoundary
import KnuthConjecture.Small.L4InputANDXorConsumerFrontier

set_option autoImplicit false
namespace L4InputANDXorConsumerFalsePhaseCut
open L4Canonical
open L4Structural
open L4ActualGraphCounts
open L4R3CascadeLength
open L4R3Antichain
open L4InputANDXorConsumerFrontier
open L4InputANDXorConsumerFalseInternalCounts
open L4InputANDXorConsumerFalseOutputBoundary

/--
A complete FALSE-blocking package already implies the exact
`InputANDThreeGateCut`.

The direct input-AND `p` is automatically internal because it has the later
consumer `q`.  We then split only on whether `q` and the distinct raw-input
XOR reader `r` are internal.

* If both are internal, use the exact three-internal elimination theorem.
* Otherwise one of `q,r` is the output, and the output-boundary theorem
  performs bypass-first reduction and exact count bookkeeping.

Thus this lemma is the single bridge from the structural FALSE package to
the final cut proposition.
-/
theorem false_blocked_package_gives_cut
    (c : Circuit)
    (hcan : Canonical40 c)
    {t p q r : Nat}
    {aq ar : Bool}
    (ht : t < 4)
    (hblock : BlockedDirectAndAt c t p false)
    (hpq : p < q)
    (hq : q < c.length)
    (hqfn :
      (c.getD q GATE_DEFAULT).fn =
        GateFn.xorLike aq)
    (hreadQ : ReadsGateAt c q p)
    (hr : r < c.length)
    (hrp : r ≠ p)
    (hrq : r ≠ q)
    (hrfn :
      (c.getD r GATE_DEFAULT).fn =
        GateFn.xorLike ar)
    (hreadR :
      (c.getD r GATE_DEFAULT).lhs = .inp t ∨
      (c.getD r GATE_DEFAULT).rhs = .inp t)
    (hdegRFixed :
      DegenAllX (fixInput t false c) r) :
    InputANDThreeGateCut c := by
  have hpInternal :
      p + 1 < c.length := by omega

  by_cases hqInternal :
      q + 1 < c.length
  · by_cases hrInternal :
        r + 1 < c.length
    · exact
        false_blocked_three_distinct_internal_gives_r0_counts
          c hcan
          ht hblock hpq hq hqfn hreadQ
          hr hrp hrq hrfn hreadR
          hpInternal hqInternal hrInternal
    · have hrOut :
          r + 1 = c.length := by omega
      exact
        false_blocked_output_boundary_gives_r0_counts
          c hcan
          ht hblock hpq hq hqfn hreadQ
          hr hrp hrq hrfn hdegRFixed
          (Or.inr hrOut)
  · have hqOut :
        q + 1 = c.length := by omega
    exact
      false_blocked_output_boundary_gives_r0_counts
        c hcan
        ht hblock hpq hq hqfn hreadQ
        hr hrp hrq hrfn hdegRFixed
        (Or.inl hqOut)

/--
Shared spine of the canonical FALSE-polarity branch, parametrized over how
the all-TRUE case is discharged.

The full reader package is extracted once using
`canonical40_two_second_xor_readers`.  The two Boolean input polarities of
the direct AND are then split.

* `a = false`: block the left raw input and use its second XOR reader `ri`.
* `a = true, b = false`: block the right raw input and use `rj`.
* `a = true, b = true`: call `hAllTrue` with the full reader package.

The two FALSE cases are handed to `false_blocked_package_gives_cut`, so all
internal/output-boundary distinctions and exact `(Acount,Xcount)` bookkeeping
are hidden behind that lemma.  `canonical40_false_phase_gives_cut` (below)
and `InputANDThreeGateCutProof.inputAndThreeGateCut_of_canonical40` are both
thin instances of this one spine, differing only in `hAllTrue`.
-/
theorem canonical40_false_phase_gives_cut_of_allTrue
    (c : Circuit)
    (hcan : Canonical40 c)
    (hconsumer : HasInputANDXorConsumer c)
    (hAllTrue :
      ∀ {p q i j ri rj : Nat} {cc aq ari arj : Bool},
        p < q → q < c.length → i < 4 → j < 4 → i ≠ j →
        (c.getD p GATE_DEFAULT).fn =
          GateFn.andLike true true cc →
        (c.getD p GATE_DEFAULT).lhs = .inp i →
        (c.getD p GATE_DEFAULT).rhs = .inp j →
        (c.getD q GATE_DEFAULT).fn =
          GateFn.xorLike aq →
        ReadsGateAt c q p →
        ri < c.length → ri ≠ p → ri ≠ q →
        (c.getD ri GATE_DEFAULT).fn =
          GateFn.xorLike ari →
        ((c.getD ri GATE_DEFAULT).lhs = .inp i ∨
          (c.getD ri GATE_DEFAULT).rhs = .inp i) →
        rj < c.length → rj ≠ p → rj ≠ q →
        (c.getD rj GATE_DEFAULT).fn =
          GateFn.xorLike arj →
        ((c.getD rj GATE_DEFAULT).lhs = .inp j ∨
          (c.getD rj GATE_DEFAULT).rhs = .inp j) →
        False) :
    InputANDThreeGateCut c := by
  obtain
    ⟨p, q, i, j,
      a, b, cc, aq,
      ri, rj, ari, arj,
      hpq, hq, hi, hj, hij,
      hfn, hL, hR, hqfn, hqread,
      _hdi, _hdj,
      hri, hrip, hriq, hriFn, hriRead,
      hrj, hrjp, hrjq, hrjFn, hrjRead⟩ :=
    canonical40_two_second_xor_readers
      c hcan hconsumer

  have hp : p < c.length := by omega

  cases ha : a with
  | false =>
      have hblock :
          BlockedDirectAndAt c i p false :=
        ⟨hp, a, b, cc, hfn,
          Or.inl ⟨hL, ha.symm⟩⟩

      have hriReadGet :
          (c.get ⟨ri, hri⟩).lhs = .inp i ∨
          (c.get ⟨ri, hri⟩).rhs = .inp i := by
        rw [
          ← L4ActualGraphCounts.getD_eq_get_of_lt
            c ri hri GATE_DEFAULT]
        exact hriRead

      have hdegRi :
          DegenAllX
            (fixInput i false c) ri :=
        fixInput_degenAllX
          i false c hcan.1.1
          ri hri hriReadGet

      exact
        false_blocked_package_gives_cut
          c hcan
          hi hblock hpq hq hqfn hqread
          hri hrip hriq hriFn hriRead
          hdegRi

  | true =>
      cases hb : b with
      | false =>
          have hblock :
              BlockedDirectAndAt c j p false :=
            ⟨hp, a, b, cc, hfn,
              Or.inr ⟨hR, hb.symm⟩⟩

          have hrjReadGet :
              (c.get ⟨rj, hrj⟩).lhs = .inp j ∨
              (c.get ⟨rj, hrj⟩).rhs = .inp j := by
            rw [
              ← L4ActualGraphCounts.getD_eq_get_of_lt
                c rj hrj GATE_DEFAULT]
            exact hrjRead

          have hdegRj :
              DegenAllX
                (fixInput j false c) rj :=
            fixInput_degenAllX
              j false c hcan.1.1
              rj hrj hrjReadGet

          exact
            false_blocked_package_gives_cut
              c hcan
              hj hblock hpq hq hqfn hqread
              hrj hrjp hrjq hrjFn hrjRead
              hdegRj

      | true =>
          exact False.elim
            (hAllTrue hpq hq hi hj hij
              (by simpa [ha, hb] using hfn)
              hL hR hqfn hqread
              hri hrip hriq hriFn hriRead
              hrj hrjp hrjq hrjFn hrjRead)

end L4InputANDXorConsumerFalsePhaseCut
