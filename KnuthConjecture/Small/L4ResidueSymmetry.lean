import KnuthConjecture.Small.L4R1Complete

set_option autoImplicit false
namespace L4ResidueSymmetry

def flip4 (x : Nat → Bool) : Nat → Bool :=
  fun i => if i < 4 then !(x i) else x i

def wireFlip4 : Wire → Bool
  | .inp i => decide (i < 4)
  | .gate _ => false
  | .const _ => false

def repolarize4Fn (gd : GateDef) : GateFn :=
  match gd.fn with
  | .xorLike a =>
      .xorLike
        (xor (xor a (wireFlip4 gd.lhs))
          (wireFlip4 gd.rhs))
  | .andLike a b c =>
      .andLike
        (xor a (wireFlip4 gd.lhs))
        (xor b (wireFlip4 gd.rhs))
        c

def repolarize4Gate (gd : GateDef) : GateDef :=
  { gd with fn := repolarize4Fn gd }

def repolarize4 (c : Circuit) : Circuit :=
  c.map repolarize4Gate

theorem getWire_flip4
    (x : Nat → Bool)
    (prior : List Bool)
    (w : Wire) :
    getWire (flip4 x) prior w =
      xor (getWire x prior w) (wireFlip4 w) := by
  cases w with
  | inp i =>
      by_cases hi : i < 4
      · simp [flip4, wireFlip4, getWire, hi]
      · simp [flip4, wireFlip4, getWire, hi]
  | gate k =>
      simp [wireFlip4, getWire]
  | const b =>
      simp [wireFlip4, getWire]

theorem evalGate_repolarize4
    (gd : GateDef)
    (x : Nat → Bool)
    (prior : List Bool) :
    evalGate (repolarize4Fn gd)
        (getWire x prior gd.lhs)
        (getWire x prior gd.rhs) =
      evalGate gd.fn
        (getWire (flip4 x) prior gd.lhs)
        (getWire (flip4 x) prior gd.rhs) := by
  rw [getWire_flip4, getWire_flip4]
  cases hfn : gd.fn with
  | xorLike a =>
      cases hl : wireFlip4 gd.lhs <;>
      cases hr : wireFlip4 gd.rhs <;>
      cases hv1 : getWire x prior gd.lhs <;>
      cases hv2 : getWire x prior gd.rhs <;>
      simp [repolarize4Fn, hfn, hl, hr,
        evalGate]
  | andLike a b c =>
      cases hl : wireFlip4 gd.lhs <;>
      cases hr : wireFlip4 gd.rhs <;>
      cases hv1 : getWire x prior gd.lhs <;>
      cases hv2 : getWire x prior gd.rhs <;>
      simp [repolarize4Fn, hfn, hl, hr,
        evalGate]

theorem repolarize4_length
    (c : Circuit) :
    (repolarize4 c).length = c.length := by
  simp [repolarize4]

theorem WFFrom_repolarize4
    (off : Nat) (c : Circuit)
    (hwf : WFFrom off c) :
    WFFrom off (repolarize4 c) := by
  induction c generalizing off with
  | nil =>
      simpa [repolarize4]
  | cons gd rest ih =>
      rcases hwf with ⟨hl, hr, hrest⟩
      have hrest' :=
        ih (off := off + 1) hrest
      exact ⟨hl, hr, hrest'⟩

theorem runCircuitAux_repolarize4
    (x : Nat → Bool)
    (prior : List Bool)
    (c : Circuit) :
    runCircuitAux x prior (repolarize4 c) =
      runCircuitAux (flip4 x) prior c := by
  induction c generalizing prior with
  | nil =>
      rfl
  | cons gd rest ih =>
      have hv :
          evalGate (repolarize4Fn gd)
              (getWire x prior gd.lhs)
              (getWire x prior gd.rhs) =
            evalGate gd.fn
              (getWire (flip4 x) prior gd.lhs)
              (getWire (flip4 x) prior gd.rhs) :=
        evalGate_repolarize4 gd x prior
      simp [repolarize4, repolarize4Gate,
        runCircuitAux, hv]
      exact ih _

theorem circuitOutput_repolarize4
    (c : Circuit)
    (x : Nat → Bool) :
    circuitOutput (repolarize4 c) x =
      circuitOutput c (flip4 x) := by
  unfold circuitOutput
  rw [runCircuitAux_repolarize4]

theorem flip4_involutive
    (x : Nat → Bool) :
    flip4 (flip4 x) = x := by
  funext i
  by_cases hi : i < 4
  · simp [flip4, hi]
  · simp [flip4, hi]

private theorem range4 : List.range 4 = [0, 1, 2, 3] := rfl

theorem MOD3_4_flip4_zero_one
    (x : Nat → Bool) :
    MOD 3 0 4 (flip4 x) =
      MOD 3 1 4 x := by
  cases h0 : x 0 <;>
  cases h1 : x 1 <;>
  cases h2 : x 2 <;>
  cases h3 : x 3 <;>
  simp [MOD, popcountBelow, range4, flip4,
    h0, h1, h2, h3]

theorem MOD3_4_flip4_one_zero
    (x : Nat → Bool) :
    MOD 3 1 4 (flip4 x) =
      MOD 3 0 4 x := by
  have h :=
    MOD3_4_flip4_zero_one (flip4 x)
  rw [flip4_involutive] at h
  exact h.symm

theorem computes_one_to_zero
    (c : Circuit)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x = MOD 3 1 4 x) :
    ∀ x : Nat → Bool,
      circuitOutput (repolarize4 c) x =
        MOD 3 0 4 x := by
  intro x
  rw [circuitOutput_repolarize4, hcomp]
  exact MOD3_4_flip4_one_zero x

def CircuitLower4 (r k : Nat) : Prop :=
  ∀ c : Circuit,
    WFFrom 0 c →
    (∀ x : Nat → Bool,
      circuitOutput c x = MOD 3 r 4 x) →
    k ≤ c.length

/-- Shared shape of `lower4_zero_to_one`/`lower4_one_to_zero`: transport a
    `CircuitLower4` bound across `repolarize4` given how it moves the
    computed residue. -/
private theorem lower4_repolarize_transport {r r' k : Nat}
    (htransport : ∀ (c : Circuit),
      (∀ x : Nat → Bool, circuitOutput c x = MOD 3 r 4 x) →
      ∀ x : Nat → Bool, circuitOutput (repolarize4 c) x = MOD 3 r' 4 x)
    (h : CircuitLower4 r' k) :
    CircuitLower4 r k := by
  intro c hwf hcomp
  let d := repolarize4 c
  have hwfD : WFFrom 0 d := WFFrom_repolarize4 0 c hwf
  have hh := h d hwfD (htransport c hcomp)
  simpa [d, repolarize4_length] using hh

theorem lower4_zero_to_one
    (k : Nat)
    (h0 : CircuitLower4 0 k) :
    CircuitLower4 1 k :=
  lower4_repolarize_transport computes_one_to_zero h0

end L4ResidueSymmetry
