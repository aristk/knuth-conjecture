import KnuthConjecture.Small.L4R4ZeroCompanionANDRootClosure
import KnuthConjecture.Small.L4R4ZeroCompanionXORRootBlockerAtTwo

set_option autoImplicit false
namespace L4R4SecondReaderAND
open L4Canonical
open L4Parity

/-- If the retained companion source is the root, the XOR companion's
bad-witness blocker cannot occur at gates 0, 1, or 2.  Therefore its
gate-valued blocker is a later AND at r >= 3, feeding the distinct first
nonlinear reader of k at index >= 4. Its own two operands read prior gates,
not new primary inputs.

All existential witnesses come from the SAME saved certificate F and
its supplied BadWitness; no independent extractor is invoked. -/
theorem zero_companion_root_source_bad_path_after_gate_two
    (c : Circuit) (hcan : Canonical40 c)
    (F : R4ZeroCompanionSourceFrontier40 c)
    (hgroot : F.g = F.root) :
    ∃ (B : R1Star.BadWitness c F.k),
      ∃ (qb : Bool), ∃ (r : Nat),
      ∃ (a b cc : Bool), ∃ (d e : Nat),
      F.root = 1 ∧
      (c.getD F.q GATE_DEFAULT).fn = .xorLike qb ∧
      B.blocker = .gate r ∧
      3 ≤ r ∧ r < B.first ∧
      4 ≤ B.first ∧ B.first < c.length ∧
      ((r = 3 ∧ (B.first = 4 ∨ B.first = 5)) ∨
       (r = 4 ∧ B.first = 5)) ∧
      r ≠ F.q ∧
      (c.getD r GATE_DEFAULT).fn = .andLike a b cc ∧
      (c.getD r GATE_DEFAULT).lhs = .gate d ∧
      (c.getD r GATE_DEFAULT).rhs = .gate e := by
  obtain ⟨B⟩ := F.k_bad
  obtain ⟨hrootOne, qb, hqFn⟩ :=
    zero_companion_root_source_forces_third_XOR_and_root_one
      c hcan F hgroot
  obtain ⟨r, a, b, cc, d, e, hblocker, hrFirst, hrq,
      hrFn, hrL, hrR⟩ :=
    zero_companion_xor_root_source_bad_path_shape
      c hcan F B hqFn hgroot
  have hnotTwo : r ≠ 2 := by
    intro hrTwo
    apply zero_companion_xor_root_bad_blocker_ne_gate_two
      c hcan F B hqFn hgroot
    simpa [hrTwo] using hblocker
  have hnotZero : r ≠ 0 := by
    intro hrZero
    have hbad :=
      (zero_companion_bad_blocker_avoids_pair_xors c hcan F B).2
    apply hbad
    simpa [hrZero] using hblocker
  have hnotOne : r ≠ 1 := by
    intro hrOne
    have hbad :=
      (zero_companion_bad_blocker_avoids_pair_xors c hcan F B).1
    apply hbad
    simpa [hrootOne, hrOne] using hblocker
  have hrLarge : 3 ≤ r := by omega
  have hfirstLarge : 4 ≤ B.first := by omega
  have hlenSix : c.length = 6 := hcan.1.2.2
  have hfirstLt : B.first < c.length := B.first_lt
  have hposition :
      (r = 3 ∧ (B.first = 4 ∨ B.first = 5)) ∨
      (r = 4 ∧ B.first = 5) := by
    omega
  exact ⟨B, qb, r, a, b, cc, d, e,
    hrootOne, hqFn, hblocker, hrLarge, hrFirst, hfirstLarge,
    B.first_lt, hposition, hrq, hrFn, hrL, hrR⟩

end L4R4SecondReaderAND
