import KnuthConjecture.Small.L4SmallSpectrum30Progress

set_option autoImplicit false

/-- A wire that contains no reference to a previously computed gate. -/
def RawWire : Wire → Prop
  | .inp _ => True
  | .const _ => True
  | .gate _ => False

/-- At global position zero, WF forces every operand to be raw. -/
theorem rawWire_of_wireRefOk_zero
    {w : Wire} (h : wireRefOk 0 w) : RawWire w := by
  cases w with
  | inp i => trivial
  | const b => trivial
  | gate k =>
      simp [wireRefOk] at h

/-- A source available at global position one is raw or gate 0. -/
theorem raw_or_gate0_of_wireRefOk_one
    {w : Wire} (h : wireRefOk 1 w) :
    RawWire w ∨ w = .gate 0 := by
  cases w with
  | inp i => exact Or.inl trivial
  | const b => exact Or.inl trivial
  | gate k =>
      have hk : k < 1 := by simpa [wireRefOk] using h
      have hk0 : k = 0 := by omega
      subst k
      exact Or.inr rfl

/-- A source available at global position two is raw, gate 0, or gate 1. -/
theorem raw_or_gate0_or_gate1_of_wireRefOk_two
    {w : Wire} (h : wireRefOk 2 w) :
    RawWire w ∨ w = .gate 0 ∨ w = .gate 1 := by
  cases w with
  | inp i => exact Or.inl trivial
  | const b => exact Or.inl trivial
  | gate k =>
      have hk : k < 2 := by simpa [wireRefOk] using h
      have hkCases : k = 0 ∨ k = 1 := by omega
      rcases hkCases with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/-- A list of length three has exactly three gate definitions. -/
theorem circuit_length_three_shape
    (d : Circuit) (hlen : d.length = 3) :
    ∃ g0 g1 g2 : GateDef, d = [g0, g1, g2] := by
  cases d with
  | nil => simp at hlen
  | cons g0 rest0 =>
      cases rest0 with
      | nil => simp at hlen
      | cons g1 rest1 =>
          cases rest1 with
          | nil => simp at hlen
          | cons g2 rest2 =>
              cases rest2 with
              | nil => exact ⟨g0, g1, g2, rfl⟩
              | cons g3 rest3 => simp at hlen

/-- Exact WF source classes for a three-gate circuit, without enumerating
    any primary-input indices or gate biases. -/
theorem three_gate_wf_source_shape
    (d : Circuit) (hwf : WFFrom 0 d) (hlen : d.length = 3) :
    ∃ g0 g1 g2 : GateDef,
      d = [g0, g1, g2] ∧
      RawWire g0.lhs ∧ RawWire g0.rhs ∧
      (RawWire g1.lhs ∨ g1.lhs = .gate 0) ∧
      (RawWire g1.rhs ∨ g1.rhs = .gate 0) ∧
      (RawWire g2.lhs ∨ g2.lhs = .gate 0 ∨ g2.lhs = .gate 1) ∧
      (RawWire g2.rhs ∨ g2.rhs = .gate 0 ∨ g2.rhs = .gate 1) := by
  obtain ⟨g0, g1, g2, hd⟩ := circuit_length_three_shape d hlen
  subst d
  simp only [WFFrom] at hwf
  rcases hwf with ⟨h0L, h0R, h1L, h1R, h2L, h2R, _⟩
  exact ⟨g0, g1, g2, rfl,
    rawWire_of_wireRefOk_zero h0L,
    rawWire_of_wireRefOk_zero h0R,
    raw_or_gate0_of_wireRefOk_one h1L,
    raw_or_gate0_of_wireRefOk_one h1R,
    raw_or_gate0_or_gate1_of_wireRefOk_two h2L,
    raw_or_gate0_or_gate1_of_wireRefOk_two h2R⟩
