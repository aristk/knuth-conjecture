import KnuthConjecture.Small.L3Exact
import KnuthConjecture.Small.L3Extremal

set_option autoImplicit false

/-- The minimal length of a `B2Circuit` computing `MOD 3 r n`, given an
    explicit witness `C0` that the instance is realizable. Partial in the
    sense that it needs the witness as a parameter; total in the sense
    that its VALUE does not depend on which witness was supplied
    (`L_well_defined` below). -/
noncomputable def L_from (n r : Nat)
    (C0 : B2Circuit)
    (hwf0 : C0.WF)
    (hc0 : ∀ x, C0.output x = MOD 3 r n x) : Nat :=
  (Classical.choose
    (exists_optimal_le n r C0 hwf0 hc0)).gates.length

/-- **Independence from the choice of witness.** Both `Classical.choose`d
    optima are optimal for the same instance, so each dominates the
    other's length; `Nat.le_antisymm` closes the gap. This is what makes
    `L_from`'s partial dependence on `C0` harmless: any two witnesses for
    the same `(n, r)` yield the identical number. -/
theorem L_well_defined (n r : Nat)
    (C0 C1 : B2Circuit)
    (hwf0 : C0.WF)
    (hc0 : ∀ x, C0.output x = MOD 3 r n x)
    (hwf1 : C1.WF)
    (hc1 : ∀ x, C1.output x = MOD 3 r n x) :
    L_from n r C0 hwf0 hc0 =
      L_from n r C1 hwf1 hc1 := by
  let O0 : B2Circuit :=
    Classical.choose
      (exists_optimal_le n r C0 hwf0 hc0)
  let O1 : B2Circuit :=
    Classical.choose
      (exists_optimal_le n r C1 hwf1 hc1)
  have hO0 :
      O0.WF ∧
      (∀ x, O0.output x = MOD 3 r n x) ∧
      (∀ D : B2Circuit,
        D.WF →
        (∀ x, D.output x = MOD 3 r n x) →
        O0.gates.length ≤ D.gates.length) :=
    (Classical.choose_spec
      (exists_optimal_le n r C0 hwf0 hc0)).1
  have hO1 :
      O1.WF ∧
      (∀ x, O1.output x = MOD 3 r n x) ∧
      (∀ D : B2Circuit,
        D.WF →
        (∀ x, D.output x = MOD 3 r n x) →
        O1.gates.length ≤ D.gates.length) :=
    (Classical.choose_spec
      (exists_optimal_le n r C1 hwf1 hc1)).1
  have h01 :
      O0.gates.length ≤ O1.gates.length :=
    hO0.2.2 O1 hO1.1 hO1.2.1
  have h10 :
      O1.gates.length ≤ O0.gates.length :=
    hO1.2.2 O0 hO0.1 hO0.2.1
  change O0.gates.length = O1.gates.length
  exact Nat.le_antisymm h01 h10

/-- `L n r`: the minimal `B2Circuit` length computing `MOD 3 r n`, or `0`
    if `(n, r)` is (hypothetically) unrealizable. See the module docstring
    for why the `else 0` branch is a convention, not a claim. -/
noncomputable def L (n r : Nat) : Nat := by
  classical
  exact
    if h : (∃ C : B2Circuit,
        C.WF ∧
        (∀ x, C.output x = MOD 3 r n x)) then
      L_from n r
        (Classical.choose h)
        (Classical.choose_spec h).1
        (Classical.choose_spec h).2
    else
      0

/-- Whenever a witness for `(n, r)` is in hand, the total `L` agrees with
    the partial `L_from` built from it -- the bridge that lets every
    downstream proof work with the always-meaningful partial version. -/
theorem L_eq_from (n r : Nat)
    (C0 : B2Circuit)
    (hwf0 : C0.WF)
    (hc0 : ∀ x, C0.output x = MOD 3 r n x) :
    L n r = L_from n r C0 hwf0 hc0 := by
  classical
  have hExists :
      ∃ C : B2Circuit,
        C.WF ∧
        (∀ x, C.output x = MOD 3 r n x) :=
    ⟨C0, hwf0, hc0⟩
  unfold L
  rw [dite_eq_left hExists]
  exact L_well_defined
    n r
    (Classical.choose hExists)
    C0
    (Classical.choose_spec hExists).1
    (Classical.choose_spec hExists).2
    hwf0
    hc0

/-- **The characterisation `L` exists for.** Given any realizability
    witness, `L n r` is simultaneously a LOWER BOUND on every WF circuit's
    length, and ACHIEVED by some WF circuit -- the two halves that used to
    be proved separately, by hand, for each `(n, r)`. -/
theorem L_spec (n r : Nat)
    (C0 : B2Circuit)
    (hwf0 : C0.WF)
    (hc0 : ∀ x, C0.output x = MOD 3 r n x) :
    (∀ C : B2Circuit,
      C.WF →
      (∀ x, C.output x = MOD 3 r n x) →
      L n r ≤ C.gates.length)
    ∧
    (∃ C : B2Circuit,
      C.WF ∧
      (∀ x, C.output x = MOD 3 r n x) ∧
      C.gates.length = L n r) := by
  rw [L_eq_from n r C0 hwf0 hc0]
  let O : B2Circuit :=
    Classical.choose
      (exists_optimal_le n r C0 hwf0 hc0)
  have hOpt :
      O.WF ∧
      (∀ x, O.output x = MOD 3 r n x) ∧
      (∀ D : B2Circuit,
        D.WF →
        (∀ x, D.output x = MOD 3 r n x) →
        O.gates.length ≤ D.gates.length) :=
    (Classical.choose_spec
      (exists_optimal_le n r C0 hwf0 hc0)).1
  constructor
  · intro C hwf hc
    exact hOpt.2.2 C hwf hc
  · exact ⟨O, hOpt.1, hOpt.2.1, rfl⟩

/-- If a pair `(n, r)` already has BOTH halves of the characterisation
    proved for some concrete `k` (as `L3Exact.exact_r0`/`exact_r1`/
    `exact_r2` do), `L n r = k` follows mechanically: `L n r <= k` from
    `L_spec`'s lower-bound half applied to the length-`k` witness, and
    `k <= L n r` from the hypothesis's own lower bound applied to `L`'s
    own achieving witness. -/
theorem L_eq_of_exact (n r k : Nat)
    (hExact :
      (∀ C : B2Circuit,
        C.WF →
        (∀ x, C.output x = MOD 3 r n x) →
        k ≤ C.gates.length)
      ∧
      (∃ C : B2Circuit,
        C.WF ∧ C.gates.length = k ∧
        (∀ x, C.output x = MOD 3 r n x))) :
    L n r = k := by
  let C : B2Circuit :=
    Classical.choose hExact.2
  have hC :
      C.WF ∧ C.gates.length = k ∧
      (∀ x, C.output x = MOD 3 r n x) :=
    Classical.choose_spec hExact.2
  have hSpec :=
    L_spec n r C hC.1 hC.2.2
  let O : B2Circuit :=
    Classical.choose hSpec.2
  have hO :
      O.WF ∧
      (∀ x, O.output x = MOD 3 r n x) ∧
      O.gates.length = L n r :=
    Classical.choose_spec hSpec.2
  apply Nat.le_antisymm
  · calc
      L n r ≤ C.gates.length := hSpec.1 C hC.1 hC.2.2
      _ = k := hC.2.1
  · calc
      k ≤ O.gates.length := hExact.1 O hO.1 hO.2.1
      _ = L n r := hO.2.2
