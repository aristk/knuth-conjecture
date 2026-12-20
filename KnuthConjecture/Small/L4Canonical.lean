import KnuthConjecture.Small.L4Parity
import KnuthConjecture.Small.L4Structural

namespace L4Canonical
open L4Structural

/-- A length-exactly-six well-formed circuit computing `MOD 3 0 4`. -/
def SixGateCounterexample (c : Circuit) : Prop :=
  WFFrom 0 c ∧ (∀ x, circuitOutput c x = MOD 3 0 4 x) ∧ c.length = 6

/-- Any six-gate counterexample is a `Critical4Witness`, with `ba = 0` and
    `qExcess = 0` chosen so that `g4`'s defining equation
    `c.length = 2*4-2+ba+qExcess+q` becomes `6 = 6+0+0+q`, forced to
    `q = 0` by `omega` -- which is exactly `critical4_zero_slack`'s content
    once this witness is built. Nothing beyond `c.length = 6` is used. -/
def sixGate_critical4Witness {c : Circuit}
    (h : SixGateCounterexample c) :
    Critical4Witness c :=
  { wf := h.1
    computes := h.2.1
    length := h.2.2
    ba := 0
    qExcess := 0
    q := 0
    g4 := by rw [h.2.2] }

/-- Every `SixGateCounterexample` has `Xcount ≤ 3`, hence `Acount ≥ 3`,
    transported directly from `L4Structural.critical4_xcount_le_three` and
    `Xcount_Acount_length` -- no new argument. -/
theorem sixGate_Xcount_le_three {c : Circuit} (h : SixGateCounterexample c) :
    Xcount c ≤ 3 :=
  critical4_xcount_le_three (sixGate_critical4Witness h)

/-- Least witness of a `Nat`-valued predicate known to hold somewhere,
    found by strong induction downward from any witness `a`: either `a` is
    already minimal, or something strictly smaller satisfies `P`, and the
    induction hypothesis applies to THAT smaller witness. `Nat.find` would
    need `DecidablePred P`; the predicates below quantify over circuits and
    are not decidable. -/
theorem exists_min_of_witness (P : Nat → Prop) :
    ∀ (a : Nat), P a → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    by_cases hmin : ∀ k, P k → a ≤ k
    · exact ⟨a, ha, hmin⟩
    · apply Classical.byContradiction
      intro hcon
      apply hmin
      intro k hk
      apply Classical.byContradiction
      intro hklt
      have hklt' : k < a := by omega
      obtain ⟨m, hm, hmle⟩ := ih k hklt' hk
      exact hcon ⟨m, hm, hmle⟩

def Canonical40 (c : Circuit) : Prop :=
  SixGateCounterexample c ∧
    ∀ d : Circuit, SixGateCounterexample d → Acount c ≤ Acount d

/-- **A canonical representative exists whenever ANY six-gate
    counterexample does.** Pure `Nat`-descent on `Acount`, no enumeration
    of circuits: `exists_min_of_witness` finds an `Acount`-minimal witness
    among the (nonempty, by hypothesis) set of six-gate counterexamples,
    and minimality transports along the circuit that realizes it. -/
theorem exists_canonical40_of_witness {c : Circuit}
    (h : SixGateCounterexample c) :
    ∃ c₀ : Circuit, Canonical40 c₀ := by
  obtain ⟨m, ⟨d, hd, hdm⟩, hmin⟩ :=
    exists_min_of_witness
      (fun k => ∃ d : Circuit, SixGateCounterexample d ∧ Acount d = k)
      (Acount c) ⟨c, h, rfl⟩
  refine ⟨d, hd, fun e he => ?_⟩
  rw [hdm]
  exact hmin (Acount e) ⟨e, he, rfl⟩

/-- The canonical representative's basic counts, inherited unconditionally
    from `SixGateCounterexample` -- restated here so downstream files do
    not have to unfold `Canonical40` to reach them. -/
theorem canonical40_Xcount_le_three {c : Circuit} (h : Canonical40 c) :
    Xcount c ≤ 3 :=
  sixGate_Xcount_le_three h.1

end L4Canonical
