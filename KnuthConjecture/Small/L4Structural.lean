import KnuthConjecture.Foundations.MOD3AcountBound
import KnuthConjecture.Small.L4ParityQuantities

namespace L4Structural

/--
R1f/G4's edge identity.  `n₁` counts vertices of outdegree one and `n₂`
counts vertices of outdegree at least two; `Q` is the excess above two.
The hypotheses are the three graph-count equations, so no target-function
or SAT-specific fact is involved.
-/
theorem g4_edge_identity
    (n g n₁ n₂ BA BX d₁ Q q : Nat)
    (hn : 2 ≤ n)
    (hd₁ : d₁ ≤ n)
    (hq : d₁ ≤ BX + 1)
    (hedges : 2 * g = n₁ + 2 * n₂ + Q)
    (hvertices : n₁ + n₂ = n + g - 1)
    (hbranch : n₂ = n - d₁ + BX + BA)
    (hqdef : q = 1 + BX - d₁) :
    g = 2 * n - 2 + BA + Q + q := by omega

/-- A gate with two primary-input operands and a nonlinear truth function. -/
def HasInputAND (c : Circuit) : Prop :=
  ∃ (p : Nat) (hp : p < c.length) (a b cc : Bool) (i j : Nat),
    (c.get ⟨p, hp⟩).fn = GateFn.andLike a b cc ∧
    (c.get ⟨p, hp⟩).lhs = Wire.inp i ∧
    (c.get ⟨p, hp⟩).rhs = Wire.inp j

def HasInputANDXorConsumer (c : Circuit) : Prop :=
  ∃ (p : Nat) (hp : p < c.length) (a b cc : Bool) (i j : Nat),
    (c.get ⟨p, hp⟩).fn = GateFn.andLike a b cc ∧
    (c.get ⟨p, hp⟩).lhs = Wire.inp i ∧
    (c.get ⟨p, hp⟩).rhs = Wire.inp j ∧
    ∃ (q : Nat) (hq : q < c.length) (aq : Bool),
      refsGateB (c.get ⟨q, hq⟩) p ∧
      (c.get ⟨q, hq⟩).fn = GateFn.xorLike aq

/--
An input-AND gate all of whose direct consumers are themselves nonlinear
(`andLike`) -- the case the earlier draft of this file did not account
for. `HasInputAND c ↔ HasInputANDXorConsumer c ∨ HasInputANDNonlinearOnly c`
is NOT proved here (an input-AND gate could also be entirely unread, or be
the circuit's own output -- those degenerate sub-cases still need sorting
into one side or excluding separately); this definition only names the
case `InputANDThreeGateCut`'s exact profile does not cover.
-/
def HasInputANDNonlinearOnly (c : Circuit) : Prop :=
  ∃ (p : Nat) (hp : p < c.length) (a b cc : Bool) (i j : Nat),
    (c.get ⟨p, hp⟩).fn = GateFn.andLike a b cc ∧
    (c.get ⟨p, hp⟩).lhs = Wire.inp i ∧
    (c.get ⟨p, hp⟩).rhs = Wire.inp j ∧
    ∀ (q : Nat) (hq : q < c.length),
      refsGateB (c.get ⟨q, hq⟩) p →
      ∀ a2, (c.get ⟨q, hq⟩).fn ≠ GateFn.xorLike a2

/-- The specialised R3/R4/R9 conclusion used when there is no input AND.

The subtraction is in `Nat`; `m >= 3` and `p <= 2` make it the intended
integer expression in every use below.
-/
def NoInputANDParity (c : Circuit) (q : Nat) : Prop :=
  ∃ m p : Nat,
    3 ≤ m ∧
    p ≤ 2 ∧
    4 + m - 2 - p ≤ Xcount c ∧
    (m = 3 → 1 ≤ q)

/-- The exact residual information required by the G2-style input-AND cut,
    for the XOR-CONSUMER sub-case specifically (see `HasInputANDXorConsumer`
    docstring for why the nonlinear-consumer sub-case needs a different
    hypothesis, not this one). -/
def InputANDThreeGateCut (c : Circuit) : Prop :=
  ∃ d : Circuit,
    WFFrom 0 d ∧
    (∀ x, circuitOutput d x = MOD 3 0 3 x) ∧
    d.length = 3 ∧
    Acount c = Acount d + 1 ∧
    Xcount c = Xcount d + 2

def InputANDNonlinearConsumerImpossible40 (c : Circuit) : Prop :=
  HasInputANDNonlinearOnly c → False

def SmallSpectrum30 : Prop :=
  ∀ (d : Circuit), WFFrom 0 d →
    (∀ x, circuitOutput d x = MOD 3 0 3 x) →
    d.length = 3 → Xcount d = 2

/--
The data used by the specialised G4 identity.  The fields `ba`, `qExcess`
and `q` are natural numbers, so their non-negativity is automatic.

Minimality and canonicality are intentionally not baked into this record:
they are only needed by the future proofs of the two structural fields
below, not by the arithmetic contradiction itself.
-/
structure Critical4Witness (c : Circuit) where
  wf : WFFrom 0 c
  computes : ∀ x, circuitOutput c x = MOD 3 0 4 x
  length : c.length = 6
  ba : Nat
  qExcess : Nat
  q : Nat
  g4 : c.length = 2 * 4 - 2 + ba + qExcess + q

theorem critical4_zero_slack {c : Circuit} (h : Critical4Witness c) :
    h.ba = 0 ∧ h.qExcess = 0 ∧ h.q = 0 := by
  have hlen := h.length
  have hg4 := h.g4
  omega

/-- `MOD_3^{0,4}` has full degree, hence needs at least three nonlinear gates. -/
theorem mod40_acount_ge_three {c : Circuit} (h : Critical4Witness c) :
    3 ≤ Acount c := by
  have hA := Acount_ge_of_computes_MOD3 c h.wf 4 0 (by omega) (by decide)
    h.computes
  omega

theorem critical4_xcount_le_three {c : Circuit} (h : Critical4Witness c) :
    Xcount c ≤ 3 := by
  have hA := mod40_acount_ge_three h
  have hpart := Xcount_Acount_length c
  rw [h.length] at hpart
  omega

/--
The `n = 3` residual count extracted from the small XOR spectrum and the
partition of the three gates into XOR-like and nonlinear gates.
-/
theorem mod30_len3_counts
    (hspectrum : SmallSpectrum30)
    (d : Circuit)
    (hwf : WFFrom 0 d)
    (hcomp : ∀ x, circuitOutput d x = MOD 3 0 3 x)
    (hlen : d.length = 3) :
    Xcount d = 2 ∧ Acount d = 1 := by
  have hX := hspectrum d hwf hcomp hlen
  have hpart := Xcount_Acount_length d
  rw [hlen, hX] at hpart
  omega

theorem critical4_no_input_and_impossible
    {c : Circuit} (h : Critical4Witness c)
    (hparity : NoInputANDParity c h.q) :
    False := by
  rcases hparity with ⟨m, p, hm, hp, hX, hq⟩
  have hXle := critical4_xcount_le_three h
  have hm_eq : m = 3 := by omega
  have hp_eq : p = 2 := by omega
  have hqpos : 1 ≤ h.q := hq hm_eq
  have hz := critical4_zero_slack h
  omega

theorem critical4_input_and_impossible
    {c : Circuit} (h : Critical4Witness c)
    (hcut : InputANDThreeGateCut c)
    (hspectrum : SmallSpectrum30) :
    False := by
  rcases hcut with ⟨d, hdwf, hdcomp, hdlen, hA, hX⟩
  have hcounts := mod30_len3_counts hspectrum d hdwf hdcomp hdlen
  have hAc : Acount c = 2 := by
    rw [hA, hcounts.2]
  have hXc : Xcount c = 4 := by
    rw [hX, hcounts.1]
  have hAge3 := mod40_acount_ge_three h
  omega

end L4Structural
