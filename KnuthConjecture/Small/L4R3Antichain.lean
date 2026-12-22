import KnuthConjecture.Foundations.BooleanRing
import KnuthConjecture.Small.L4Canonical
import KnuthConjecture.Small.L4R3Algebra
import KnuthConjecture.Small.L4R3ReplaceGateAt

set_option autoImplicit false
namespace L4R3Antichain
open L4Parity
open L4Canonical
open L4R3ReplaceGateAt
open L4R3Algebra

def ReadsGateAt
    (c : Circuit) (q p : Nat) : Prop :=
  (c.getD q GATE_DEFAULT).lhs = Wire.gate p ∨
  (c.getD q GATE_DEFAULT).rhs = Wire.gate p

def IsDirectAndConsumerAt
    (c : Circuit) (i k : Nat) : Prop :=
  k < c.length ∧
  ∃ a b cc : Bool,
    (c.getD k GATE_DEFAULT).fn =
      GateFn.andLike a b cc ∧
    ((c.getD k GATE_DEFAULT).lhs = Wire.inp i ∨
     (c.getD k GATE_DEFAULT).rhs = Wire.inp i)

def nestedReplacement
    (i p : Nat)
    (pa pc qa qz qc : Bool) : GateDef :=
  if qa = pa then
    if qz = pc then
      ⟨GateFn.xorLike (xor pc qc),
        Wire.gate p, Wire.const false⟩
    else
      ⟨GateFn.xorLike (xor pa (xor pc qc)),
        Wire.inp i, Wire.gate p⟩
  else
    if qz = pc then
      ⟨GateFn.xorLike qc,
        Wire.const false, Wire.const false⟩
    else
      ⟨GateFn.xorLike (xor qa qc),
        Wire.inp i, Wire.const false⟩

def symbolicWireValue
    (x z : Bool) : Wire → Bool
  | .inp _ => x
  | .gate _ => z
  | .const b => b

theorem nestedReplacement_is_xor
    (i p : Nat)
    (pa pc qa qz qc : Bool) :
    ∃ t : Bool,
      (nestedReplacement i p pa pc qa qz qc).fn =
        GateFn.xorLike t := by
  unfold nestedReplacement
  split <;> split <;> exact ⟨_, rfl⟩

theorem nestedReplacement_refs
    (i p q : Nat)
    (hpq : p < q)
    (pa pc qa qz qc : Bool) :
    wireRefOk q
        (nestedReplacement i p pa pc qa qz qc).lhs ∧
      wireRefOk q
        (nestedReplacement i p pa pc qa qz qc).rhs := by
  unfold nestedReplacement
  split <;> split <;> simp [wireRefOk, hpq]

theorem nestedReplacement_symbolic_correct
    (i p : Nat)
    (x u z pa pu pc qa qz qc : Bool)
    (hz :
      z = evalGate (.andLike pa pu pc) x u) :
    let gd' :=
      nestedReplacement i p pa pc qa qz qc
    evalGate gd'.fn
        (symbolicWireValue x z gd'.lhs)
        (symbolicWireValue x z gd'.rhs) =
      evalGate (.andLike qa qz qc) x z := by
  subst z
  -- The replacement depends only on whether the shared literals
  -- agree and whether the second input is complemented.
  by_cases same : qa = pa <;> by_cases phase : qz = pc
  · subst qa; subst qz
    simp only [nestedReplacement,ite_true,symbolicWireValue,evalGate]
    bool_ring
  · subst qa
    simp only [nestedReplacement,ite_true,ite_eq_right phase,symbolicWireValue,evalGate]
    rw [Bool.eq_not_of_ne phase]
    bool_ring
  · subst qz
    simp only [nestedReplacement,ite_eq_right same,ite_true,symbolicWireValue,evalGate]
    rw [Bool.eq_not_of_ne same]
    bool_ring
  · simp only [nestedReplacement,ite_eq_right same,ite_eq_right phase,symbolicWireValue,evalGate]
    rw [Bool.eq_not_of_ne same,Bool.eq_not_of_ne phase]
    bool_ring

theorem nestedReplacement_computedWire
    (c : Circuit) (x : Nat → Bool)
    (i p : Nat)
    (pa pc qa qz qc : Bool) :
    let gd' :=
      nestedReplacement i p pa pc qa qz qc
    let z :=
      computedWireFrom x [] c (.gate p)
    computedWireFrom x [] c gd'.lhs =
        symbolicWireValue (x i) z gd'.lhs ∧
      computedWireFrom x [] c gd'.rhs =
        symbolicWireValue (x i) z gd'.rhs := by
  unfold nestedReplacement
  split <;> split <;>
    simp [computedWireFrom, symbolicWireValue, getWire]

theorem normalized_nested_replacement_local
    (c : Circuit) (_hwf : WFFrom 0 c)
    (i p q : Nat)
    (_hp : p < c.length)
    (_hq : q < c.length)
    (hpq : p < q)
    (pa pu pc qa qz qc : Bool)
    (other : Wire)
    (hpsem :
      ∀ x : Nat → Bool,
        computedWireFrom x [] c (.gate p) =
          evalGate (.andLike pa pu pc)
            (x i)
            (computedWireFrom x [] c other))
    (hqsem :
      ∀ x : Nat → Bool,
        evalGate
            (c.getD q GATE_DEFAULT).fn
            (computedWireFrom x [] c
              (c.getD q GATE_DEFAULT).lhs)
            (computedWireFrom x [] c
              (c.getD q GATE_DEFAULT).rhs) =
          evalGate (.andLike qa qz qc)
            (x i)
            (computedWireFrom x [] c (.gate p))) :
    let gd' :=
      nestedReplacement i p pa pc qa qz qc
    wireRefOk q gd'.lhs ∧
      wireRefOk q gd'.rhs ∧
      (∃ t : Bool, gd'.fn = GateFn.xorLike t) ∧
      (∀ x : Nat → Bool,
        evalGate gd'.fn
            (computedWireFrom x [] c gd'.lhs)
            (computedWireFrom x [] c gd'.rhs) =
          evalGate
            (c.getD q GATE_DEFAULT).fn
            (computedWireFrom x [] c
              (c.getD q GATE_DEFAULT).lhs)
            (computedWireFrom x [] c
              (c.getD q GATE_DEFAULT).rhs)) := by
  dsimp
  obtain ⟨hL, hR⟩ :=
    nestedReplacement_refs i p q hpq pa pc qa qz qc
  refine ⟨hL, hR,
    nestedReplacement_is_xor i p pa pc qa qz qc, ?_⟩
  intro x
  let z :=
    computedWireFrom x [] c (.gate p)
  let u :=
    computedWireFrom x [] c other
  have hz :
      z =
        evalGate (.andLike pa pu pc) (x i) u := by
    simpa [z, u] using hpsem x
  have hsym :=
    nestedReplacement_symbolic_correct
      i p (x i) u z pa pu pc qa qz qc hz
  obtain ⟨hWL, hWR⟩ :=
    nestedReplacement_computedWire
      c x i p pa pc qa qz qc
  calc
    evalGate
        (nestedReplacement i p pa pc qa qz qc).fn
        (computedWireFrom x [] c
          (nestedReplacement i p pa pc qa qz qc).lhs)
        (computedWireFrom x [] c
          (nestedReplacement i p pa pc qa qz qc).rhs) =
      evalGate
        (nestedReplacement i p pa pc qa qz qc).fn
        (symbolicWireValue (x i) z
          (nestedReplacement i p pa pc qa qz qc).lhs)
        (symbolicWireValue (x i) z
          (nestedReplacement i p pa pc qa qz qc).rhs) := by
            rw [hWL, hWR]
    _ = evalGate (.andLike qa qz qc) (x i) z := hsym
    _ = evalGate
          (c.getD q GATE_DEFAULT).fn
          (computedWireFrom x [] c
            (c.getD q GATE_DEFAULT).lhs)
          (computedWireFrom x [] c
            (c.getD q GATE_DEFAULT).rhs) := by
            symm
            simpa [z] using hqsem x

theorem direct_and_predecessor_lt
    (c : Circuit) (hwf : WFFrom 0 c)
    {p q : Nat}
    (hq : q < c.length)
    (hread : ReadsGateAt c q p) :
    p < q := by
  have href :=
    WFFrom_getD_local 0 c hwf q hq
  rcases hread with hL | hR
  · have h := href.1
    rw [hL] at h
    simpa [wireRefOk] using h
  · have h := href.2
    rw [hR] at h
    simpa [wireRefOk] using h

/-- The shared tail of `canonical40_direct_and_antichain`'s four symmetric
    cases: given the two gates' semantics in `nestedReplacement`-normal form,
    replace gate `q` by the fused XOR and contradict `Canonical40`'s
    `Acount`-minimality. -/
private theorem antichain_replace_and_win
    (c : Circuit) (hwf : WFFrom 0 c) (hcan : Canonical40 c)
    {i p q : Nat} (hpLt : p < c.length) (hqLt : q < c.length) (hpq : p < q)
    {a₂ b₂ c₂ : Bool}
    (hqFn : (c.getD q GATE_DEFAULT).fn = GateFn.andLike a₂ b₂ c₂)
    (pa pu pc qa qz qc : Bool) (other : Wire)
    (hpsem :
      ∀ x : Nat → Bool,
        computedWireFrom x [] c (.gate p) =
          evalGate (.andLike pa pu pc) (x i)
            (computedWireFrom x [] c other))
    (hqsem :
      ∀ x : Nat → Bool,
        evalGate
            (c.getD q GATE_DEFAULT).fn
            (computedWireFrom x [] c (c.getD q GATE_DEFAULT).lhs)
            (computedWireFrom x [] c (c.getD q GATE_DEFAULT).rhs) =
          evalGate (.andLike qa qz qc) (x i)
            (computedWireFrom x [] c (.gate p))) :
    False := by
  let gd' := nestedReplacement i p pa pc qa qz qc
  obtain ⟨hnewL, hnewR, ⟨t, hnewFn⟩, hlocal⟩ :=
    normalized_nested_replacement_local
      c hwf i p q hpLt hqLt hpq
      pa pu pc qa qz qc other hpsem hqsem
  let d := replaceGateAt q gd' c
  have hwfD : WFFrom 0 d := WF_replaceGateAt c hwf q gd' hnewL hnewR
  have hcompD : ∀ x : Nat → Bool, circuitOutput d x = MOD 3 0 4 x := by
    intro x
    calc
      circuitOutput d x = circuitOutput c x :=
        circuitOutput_replaceGateAt c hwf q hqLt gd' hnewL hnewR hlocal x
      _ = MOD 3 0 4 x := hcan.1.2.1 x
  have hlenD : d.length = 6 := by
    calc
      d.length = c.length := replaceGateAt_length c q gd'
      _ = 6 := hcan.1.2.2
  have hAeq : Acount d + 1 = Acount c :=
    Acount_replaceGateAt_and_to_xor c q hqLt gd' hqFn hnewFn
  have hmin : Acount c ≤ Acount d := hcan.2 d ⟨hwfD, hcompD, hlenD⟩
  omega

theorem canonical40_direct_and_antichain
    (c : Circuit)
    (hcan : Canonical40 c)
    {i p q : Nat}
    (hp : IsDirectAndConsumerAt c i p)
    (hq : IsDirectAndConsumerAt c i q) :
    ¬ ReadsGateAt c q p := by
  intro hread
  rcases hp with
    ⟨hpLt, a₁, b₁, c₁, hpFn, hpInp⟩
  rcases hq with
    ⟨hqLt, a₂, b₂, c₂, hqFn, hqInp⟩

  have hwf : WFFrom 0 c := hcan.1.1
  have hpq : p < q :=
    direct_and_predecessor_lt c hwf hqLt hread

  rcases hpInp with hpL | hpR
  ·
    let other := (c.getD p GATE_DEFAULT).rhs
    have hpsem :
        ∀ x : Nat → Bool,
          computedWireFrom x [] c (.gate p) =
            evalGate (.andLike a₁ b₁ c₁)
              (x i)
              (computedWireFrom x [] c other) := by
      intro x
      have h :=
        computedWireFrom_gate_eval c hwf x hpLt
      rw [hpFn, hpL] at h
      have hi : computedWireFrom x [] c (Wire.inp i) = x i := rfl
      rw [hi] at h
      exact h

    rcases hqInp with hqL | hqR
    ·
      rcases hread with hreadL | hreadR
      ·
        have : Wire.inp i = Wire.gate p := by
          calc
            Wire.inp i =
                (c.getD q GATE_DEFAULT).lhs := hqL.symm
            _ = Wire.gate p := hreadL
        cases this
      ·
        have hqsem :
            ∀ x : Nat → Bool,
              evalGate
                  (c.getD q GATE_DEFAULT).fn
                  (computedWireFrom x [] c
                    (c.getD q GATE_DEFAULT).lhs)
                  (computedWireFrom x [] c
                    (c.getD q GATE_DEFAULT).rhs) =
                evalGate (.andLike a₂ b₂ c₂)
                  (x i)
                  (computedWireFrom x [] c (.gate p)) := by
          intro x
          rw [hqFn, hqL, hreadR]
          rfl
        exact
          antichain_replace_and_win
            c hwf hcan hpLt hqLt hpq hqFn
            a₁ b₁ c₁ a₂ b₂ c₂ other hpsem hqsem
    ·
      rcases hread with hreadL | hreadR
      ·
        have hqsem :
            ∀ x : Nat → Bool,
              evalGate
                  (c.getD q GATE_DEFAULT).fn
                  (computedWireFrom x [] c
                    (c.getD q GATE_DEFAULT).lhs)
                  (computedWireFrom x [] c
                    (c.getD q GATE_DEFAULT).rhs) =
                evalGate (.andLike b₂ a₂ c₂)
                  (x i)
                  (computedWireFrom x [] c (.gate p)) := by
          intro x
          calc
            evalGate
                (c.getD q GATE_DEFAULT).fn
                (computedWireFrom x [] c
                  (c.getD q GATE_DEFAULT).lhs)
                (computedWireFrom x [] c
                  (c.getD q GATE_DEFAULT).rhs) =
              evalGate (.andLike a₂ b₂ c₂)
                (computedWireFrom x [] c (.gate p))
                (x i) := by
                  rw [hqFn, hqR, hreadL]
                  rfl
            _ = evalGate (.andLike b₂ a₂ c₂)
                (x i)
                (computedWireFrom x [] c (.gate p)) := by
                  exact andLike_swap a₂ b₂ c₂
                    (computedWireFrom x [] c (.gate p))
                    (x i)
        exact
          antichain_replace_and_win
            c hwf hcan hpLt hqLt hpq hqFn
            a₁ b₁ c₁ b₂ a₂ c₂ other hpsem hqsem
      ·
        have : Wire.inp i = Wire.gate p := by
          calc
            Wire.inp i =
                (c.getD q GATE_DEFAULT).rhs := hqR.symm
            _ = Wire.gate p := hreadR
        cases this
  ·
    let other := (c.getD p GATE_DEFAULT).lhs
    have hpsem :
        ∀ x : Nat → Bool,
          computedWireFrom x [] c (.gate p) =
            evalGate (.andLike b₁ a₁ c₁)
              (x i)
              (computedWireFrom x [] c other) := by
      intro x
      have h :=
        computedWireFrom_gate_eval c hwf x hpLt
      rw [hpFn, hpR] at h
      have hi : computedWireFrom x [] c (Wire.inp i) = x i := rfl
      rw [hi] at h
      calc
        computedWireFrom x [] c (.gate p) =
            evalGate (.andLike a₁ b₁ c₁)
              (computedWireFrom x [] c other)
              (x i) := h
        _ = evalGate (.andLike b₁ a₁ c₁)
              (x i)
              (computedWireFrom x [] c other) := by
                exact andLike_swap a₁ b₁ c₁
                  (computedWireFrom x [] c other)
                  (x i)

    rcases hqInp with hqL | hqR
    ·
      rcases hread with hreadL | hreadR
      ·
        have : Wire.inp i = Wire.gate p := by
          calc
            Wire.inp i =
                (c.getD q GATE_DEFAULT).lhs := hqL.symm
            _ = Wire.gate p := hreadL
        cases this
      ·
        have hqsem :
            ∀ x : Nat → Bool,
              evalGate
                  (c.getD q GATE_DEFAULT).fn
                  (computedWireFrom x [] c
                    (c.getD q GATE_DEFAULT).lhs)
                  (computedWireFrom x [] c
                    (c.getD q GATE_DEFAULT).rhs) =
                evalGate (.andLike a₂ b₂ c₂)
                  (x i)
                  (computedWireFrom x [] c (.gate p)) := by
          intro x
          rw [hqFn, hqL, hreadR]
          rfl
        exact
          antichain_replace_and_win
            c hwf hcan hpLt hqLt hpq hqFn
            b₁ a₁ c₁ a₂ b₂ c₂ other hpsem hqsem
    ·
      rcases hread with hreadL | hreadR
      ·
        have hqsem :
            ∀ x : Nat → Bool,
              evalGate
                  (c.getD q GATE_DEFAULT).fn
                  (computedWireFrom x [] c
                    (c.getD q GATE_DEFAULT).lhs)
                  (computedWireFrom x [] c
                    (c.getD q GATE_DEFAULT).rhs) =
                evalGate (.andLike b₂ a₂ c₂)
                  (x i)
                  (computedWireFrom x [] c (.gate p)) := by
          intro x
          calc
            evalGate
                (c.getD q GATE_DEFAULT).fn
                (computedWireFrom x [] c
                  (c.getD q GATE_DEFAULT).lhs)
                (computedWireFrom x [] c
                  (c.getD q GATE_DEFAULT).rhs) =
              evalGate (.andLike a₂ b₂ c₂)
                (computedWireFrom x [] c (.gate p))
                (x i) := by
                  rw [hqFn, hqR, hreadL]
                  rfl
            _ = evalGate (.andLike b₂ a₂ c₂)
                (x i)
                (computedWireFrom x [] c (.gate p)) := by
                  exact andLike_swap a₂ b₂ c₂
                    (computedWireFrom x [] c (.gate p))
                    (x i)
        exact
          antichain_replace_and_win
            c hwf hcan hpLt hqLt hpq hqFn
            b₁ a₁ c₁ b₂ a₂ c₂ other hpsem hqsem
      ·
        have : Wire.inp i = Wire.gate p := by
          calc
            Wire.inp i =
                (c.getD q GATE_DEFAULT).rhs := hqR.symm
            _ = Wire.gate p := hreadR
        cases this

end L4R3Antichain
