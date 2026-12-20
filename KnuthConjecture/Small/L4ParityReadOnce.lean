import KnuthConjecture.Small.L4Parity

set_option autoImplicit false
namespace L4ParityReadOnce
open L4Parity

/-- Local copy of `R1BridgeClosed.WFFrom_getD` (not imported verbatim --
    that module pulls in a much larger, unrelated dependency chain for a
    fifteen-line lemma). -/
theorem WFFrom_getD
    (off : Nat) (c : Circuit) (hwf : WFFrom off c)
    (k : Nat) (hk : k < c.length) :
    wireRefOk (off + k) (c.getD k GATE_DEFAULT).lhs ∧
    wireRefOk (off + k) (c.getD k GATE_DEFAULT).rhs := by
  induction c generalizing off k with
  | nil =>
      simp at hk
  | cons gd rest ih =>
      rcases hwf with ⟨hl, hr, hrest⟩
      cases k with
      | zero =>
          simpa using And.intro hl hr
      | succ k =>
          have hk' : k < rest.length := by
            exact Nat.lt_of_succ_lt_succ hk
          have hrest' := ih (off + 1) hrest k hk'
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrest'

/-- `gateReads c p w`: gate `p` reads wire `w` directly, as `lhs` or `rhs`. -/
def gateReads (c : Circuit) (p : Nat) (w : Wire) : Prop :=
  (c.getD p GATE_DEFAULT).lhs = w ∨ (c.getD p GATE_DEFAULT).rhs = w

theorem lt_of_gateReads_gate
    (c : Circuit) (hwf : WF c)
    {p j : Nat} (hp : p < c.length)
    (hread : gateReads c p (Wire.gate j)) :
    j < p := by
  have h := WFFrom_getD 0 c hwf p hp
  simp only [Nat.zero_add] at h
  rcases hread with heq | heq
  · have := h.1
    rw [heq] at this
    exact this
  · have := h.2
    rw [heq] at this
    exact this

/-- Local copy of the pattern in `ValidateConeDoubleFlip.unique_gate_reader`
    (not imported verbatim -- that module pulls in a much larger,
    unrelated 23/9-thread dependency chain for a ten-line lemma). Restated
    over the `gateReads` `Prop` used here instead of `refsGateB`'s `Bool`. -/
theorem gate_reader_unique_of_outDeg_one
    (c : Circuit) (j p q : Nat)
    (hj : gateOutDeg c j = 1)
    (hp : p < c.length) (hq : q < c.length)
    (hreadP : gateReads c p (Wire.gate j))
    (hreadQ : gateReads c q (Wire.gate j)) :
    p = q := by
  have hreadP' : refsGateB (c.getD p GATE_DEFAULT) j = true := by
    unfold refsGateB
    rcases hreadP with heq | heq
    · rw [heq]; simp
    · rw [heq]; simp
  have hreadQ' : refsGateB (c.getD q GATE_DEFAULT) j = true := by
    unfold refsGateB
    rcases hreadQ with heq | heq
    · rw [heq]; simp
    · rw [heq]; simp
  unfold gateOutDeg at hj
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hj
  have hmem : ∀ k, k < c.length → refsGateB (c.getD k GATE_DEFAULT) j = true → k = a := by
    intro k hk hkr
    have : k ∈ (List.range c.length).filter (fun k => refsGateB (c.getD k GATE_DEFAULT) j) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hk, hkr⟩
    rw [ha] at this
    simpa using this
  rw [hmem p hp hreadP', hmem q hq hreadQ']

/-- No `xorLike` gate reads the same wire on both `lhs` and `rhs`. This is
    an intended consequence of canonical minimality (a self-XOR gate is
    always constant `false` and could be deleted), NOT derived here --
    used only as a named hypothesis, matching the project's convention of
    keeping every unproved structural fact explicit rather than folded
    silently into a proof. -/
def NoSelfXor (c : Circuit) : Prop :=
  ∀ k, k < c.length →
    ∀ a : Bool,
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
      (c.getD k GATE_DEFAULT).lhs ≠
        (c.getD k GATE_DEFAULT).rhs

/--
`InternalReads c fuel w j` means that `j` is an internal private XOR
position in the syntactic backward cone rooted at `w`, within `fuel`
expansion steps.

This is syntax-directed recursion on `(fuel, w)`, not recursion on a
`ParityBranch` proof term, so it does not use large elimination from `Prop`.
-/
def InternalReads (c : Circuit) : Nat → Wire → Nat → Prop
  | 0, _, _ => False
  | Nat.succ _, .inp _, _ => False
  | Nat.succ _, .const _, _ => False
  | Nat.succ fuel, .gate k, j =>
      PrivateXorNode c k ∧
      (j = k ∨
       InternalReads c fuel (c.getD k GATE_DEFAULT).lhs j ∨
       InternalReads c fuel (c.getD k GATE_DEFAULT).rhs j)

/--
A path followed in the forward direction from a private XOR node to a later
private XOR ancestor. Every non-final node has its unique consumer on the
path.
-/
inductive PrivateUpPath (c : Circuit) : Nat → Nat → Prop
  | refl
      (j : Nat)
      (hj : PrivateXorNode c j) :
      PrivateUpPath c j j
  | step
      (j p k : Nat)
      (hj : PrivateXorNode c j)
      (hp : p < c.length)
      (hread : gateReads c p (.gate j))
      (hrest : PrivateUpPath c p k) :
      PrivateUpPath c j k

theorem privateUpPath_start_private
    (c : Circuit)
    {j k : Nat}
    (h : PrivateUpPath c j k) :
    PrivateXorNode c j := by
  cases h with
  | refl j hj => exact hj
  | step j p k hj hp hread hrest => exact hj

theorem privateUpPath_le
    (c : Circuit)
    (hwf : WF c)
    {j k : Nat}
    (h : PrivateUpPath c j k) :
    j ≤ k := by
  induction h with
  | refl j hj => exact Nat.le_refl j
  | step j p k hj hp hread hrest ih =>
      have hjp : j < p := lt_of_gateReads_gate c hwf hp hread
      exact Nat.le_trans (Nat.le_of_lt hjp) ih

theorem privateUpPath_append_one
    (c : Circuit)
    {j p k : Nat}
    (h : PrivateUpPath c j p)
    (hk : PrivateXorNode c k)
    (hread : gateReads c k (.gate p)) :
    PrivateUpPath c j k := by
  induction h generalizing k with
  | refl j hj =>
      exact PrivateUpPath.step j k k hj hk.1 hread (PrivateUpPath.refl k hk)
  | step j r p hj hr hreadJR hrest ih =>
      exact PrivateUpPath.step j r k hj hr hreadJR (ih hk hread)

theorem internalReads_wire_is_gate
    (c : Circuit)
    {fuel : Nat} {w : Wire} {j : Nat}
    (h : InternalReads c fuel w j) :
    ∃ k : Nat, w = .gate k := by
  cases fuel with
  | zero => simp [InternalReads] at h
  | succ fuel =>
      cases w with
      | inp i => simp [InternalReads] at h
      | const b => simp [InternalReads] at h
      | gate k => exact ⟨k, rfl⟩

theorem internalReads_to_upPath
    (c : Circuit) :
    ∀ fuel k j,
      InternalReads c fuel (.gate k) j →
      PrivateUpPath c j k := by
  intro fuel
  induction fuel with
  | zero =>
      intro k j h
      simp [InternalReads] at h
  | succ fuel ih =>
      intro k j h
      change
        PrivateXorNode c k ∧
        (j = k ∨
         InternalReads c fuel (c.getD k GATE_DEFAULT).lhs j ∨
         InternalReads c fuel (c.getD k GATE_DEFAULT).rhs j) at h
      rcases h with ⟨hk, hjk | hL | hR⟩
      · subst j
        exact PrivateUpPath.refl k hk
      · rcases internalReads_wire_is_gate c hL with ⟨p, hpWire⟩
        have hL' : InternalReads c fuel (.gate p) j := by
          rw [hpWire] at hL; exact hL
        have hpPath : PrivateUpPath c j p := ih p j hL'
        have hread : gateReads c k (.gate p) := Or.inl hpWire
        exact privateUpPath_append_one c hpPath hk hread
      · rcases internalReads_wire_is_gate c hR with ⟨p, hpWire⟩
        have hR' : InternalReads c fuel (.gate p) j := by
          rw [hpWire] at hR; exact hR
        have hpPath : PrivateUpPath c j p := ih p j hR'
        have hread : gateReads c k (.gate p) := Or.inr hpWire
        exact privateUpPath_append_one c hpPath hk hread

/--
In a graph in which every node on both paths has outdegree one, two upward
paths from the same private XOR node are comparable.
-/
theorem privateUpPath_comparable
    (c : Circuit)
    {j a b : Nat}
    (hA : PrivateUpPath c j a)
    (hB : PrivateUpPath c j b) :
    a = b ∨ PrivateUpPath c a b ∨ PrivateUpPath c b a := by
  induction hA generalizing b with
  | refl j hj =>
      exact Or.inr (Or.inl hB)
  | step j p a hj hp hreadP hrest ih =>
      cases hB with
      | refl _ _ =>
          exact Or.inr (Or.inr (PrivateUpPath.step j p a hj hp hreadP hrest))
      | step _ q b hj' hq hreadQ hrestQ =>
          have hpq : p = q :=
            gate_reader_unique_of_outDeg_one c j p q hj.2.1 hp hq hreadP hreadQ
          subst q
          exact ih hrestQ

theorem privateUpPath_first_reader
    (c : Circuit)
    (hwf : WF c)
    {j k : Nat}
    (h : PrivateUpPath c j k)
    (hne : j ≠ k) :
    ∃ p : Nat, p < c.length ∧ gateReads c p (.gate j) ∧ p ≤ k := by
  cases h with
  | refl j hj => exact False.elim (hne rfl)
  | step j p k hj hp hread hrest =>
      exact ⟨p, hp, hread, privateUpPath_le c hwf hrest⟩

/--
The private backward cones of the two operands of an XOR gate are disjoint.

This is the read-once core required by R9(2). It uses `NoSelfXor` only in
the case where the two private chains merge immediately below the same
parent.
-/
theorem internalReads_operands_disjoint
    (c : Circuit)
    (hwf : WF c)
    (hself : NoSelfXor c)
    {root : Nat}
    (hroot : root < c.length)
    {a : Bool}
    (hfn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike a)
    {fuelL fuelR j : Nat}
    (hL : InternalReads c fuelL (c.getD root GATE_DEFAULT).lhs j)
    (hR : InternalReads c fuelR (c.getD root GATE_DEFAULT).rhs j) :
    False := by
  rcases internalReads_wire_is_gate c hL with ⟨leftRoot, hLeftWire⟩
  rcases internalReads_wire_is_gate c hR with ⟨rightRoot, hRightWire⟩
  have hL' : InternalReads c fuelL (.gate leftRoot) j := by
    rw [hLeftWire] at hL; exact hL
  have hR' : InternalReads c fuelR (.gate rightRoot) j := by
    rw [hRightWire] at hR; exact hR
  have pathL : PrivateUpPath c j leftRoot := internalReads_to_upPath c fuelL leftRoot j hL'
  have pathR : PrivateUpPath c j rightRoot := internalReads_to_upPath c fuelR rightRoot j hR'
  have readL : gateReads c root (.gate leftRoot) := Or.inl hLeftWire
  have readR : gateReads c root (.gate rightRoot) := Or.inr hRightWire
  have leftBeforeRoot : leftRoot < root := lt_of_gateReads_gate c hwf hroot readL
  have rightBeforeRoot : rightRoot < root := lt_of_gateReads_gate c hwf hroot readR
  rcases privateUpPath_comparable c pathL pathR with hEq | hLR | hRL
  · subst rightRoot
    exact (hself root hroot a hfn) (hLeftWire.trans hRightWire.symm)
  · by_cases hEqRoots : leftRoot = rightRoot
    · subst rightRoot
      exact (hself root hroot a hfn) (hLeftWire.trans hRightWire.symm)
    · rcases privateUpPath_first_reader c hwf hLR hEqRoots with
        ⟨reader, hreaderLt, hreaderReads, hreaderLe⟩
      have hleftPrivate : PrivateXorNode c leftRoot := privateUpPath_start_private c hLR
      have hreaderEqRoot : reader = root :=
        gate_reader_unique_of_outDeg_one c leftRoot reader root
          hleftPrivate.2.1 hreaderLt hroot hreaderReads readL
      rw [hreaderEqRoot] at hreaderLe
      exact (Nat.not_le_of_lt rightBeforeRoot) hreaderLe
  · by_cases hEqRoots : rightRoot = leftRoot
    · subst leftRoot
      exact (hself root hroot a hfn) (hLeftWire.trans hRightWire.symm)
    · rcases privateUpPath_first_reader c hwf hRL hEqRoots with
        ⟨reader, hreaderLt, hreaderReads, hreaderLe⟩
      have hrightPrivate : PrivateXorNode c rightRoot := privateUpPath_start_private c hRL
      have hreaderEqRoot : reader = root :=
        gate_reader_unique_of_outDeg_one c rightRoot reader root
          hrightPrivate.2.1 hreaderLt hroot hreaderReads readR
      rw [hreaderEqRoot] at hreaderLe
      exact (Nat.not_le_of_lt leftBeforeRoot) hreaderLe

end L4ParityReadOnce
