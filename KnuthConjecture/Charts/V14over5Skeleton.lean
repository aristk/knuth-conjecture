import KnuthConjecture.Charts.Case5aRichStep
import KnuthConjecture.Charts.ConeDoubleFlip
import KnuthConjecture.Charts.V11over4Skeleton

open ValidateWeightedGENormalization (referencesInput)

/-- The number of gate input ports of `c` that read the wire `w`. -/
def ports145 (c : Circuit) (w : Wire) : Nat :=
  (c.map (fun gd => (if gd.lhs = w then 1 else 0) + (if gd.rhs = w then 1 else 0))).sum

/-- A private pair: an AND gate on two different raw coordinates, each read once. -/
def privPairB145 (c : Circuit) (gd : GateDef) : Bool :=
  match gd.fn, gd.lhs, gd.rhs with
  | .andLike _ _ _, .inp u, .inp v =>
      decide (u ≠ v) && decide (ports145 c (Wire.inp u) = 1) &&
        decide (ports145 c (Wire.inp v) = 1)
  | _, _, _ => false

/-- The number `p` of private pairs. -/
def privPairs145 (c : Circuit) : Nat := (c.filter (privPairB145 c)).length

/-- A circuit, a target and an affine domain given by a chart. -/
structure State145 where
  c : Circuit
  sign : Nat → Bool
  r : Nat
  x0 : Nat → Bool
  S : List Nat
  Re : List Nat
  Fp : List Nat
  dir : Nat → Nat → Bool

/-- The point of the domain with parameters `mask`. -/
def State145.point (σ : State145) (mask : List Bool) : Nat → Bool :=
  fun i => xor (σ.x0 i) (spanShift (chartDirs σ.Fp σ.dir) mask i)

/-- A normal state of `2.8.tex` §1. -/
structure State145.Normal (σ : State145) : Prop where
  wf : WF σ.c
  Snodup : σ.S.Nodup
  Renodup : σ.Re.Nodup
  realSub : ∀ i ∈ σ.Re, i ∈ σ.S
  covers : ∀ k, referencesInput σ.c k = true → k ∈ σ.S
  chart : DirectionChart σ.Fp σ.dir
  pivotsSub : ∀ p ∈ σ.Fp, p ∈ σ.S
  nonzero : ∀ i ∈ σ.S, ∃ p ∈ σ.Fp, σ.dir p i = true
  distinct : ∀ i ∈ σ.S, ∀ j ∈ σ.S, i ≠ j → ∃ p ∈ σ.Fp, σ.dir p i ≠ σ.dir p j
  realSpan : ∀ mask : List Bool,
    (∀ i ∈ σ.Re, spanShift (chartDirs σ.Fp σ.dir) mask i = false) →
      ∀ p ∈ σ.Fp, spanShift (chartDirs σ.Fp σ.dir) mask p = false
  correct : CorrectOnCoset σ.sign σ.r σ.Re σ.c σ.x0 (chartDirs σ.Fp σ.dir)

/-- The target is `1` somewhere on the domain. -/
def State145.Accepting (σ : State145) : Prop :=
  ∃ mask : List Bool, circuitOutput σ.c (σ.point mask) = true

/-- `n0`, the number of auxiliary coordinates. -/
def aux145 (σ : State145) : Nat := σ.S.length - σ.Re.length

/-- `U`, the number of coordinates the circuit reads. -/
def reads145 (σ : State145) : Nat := (σ.S.filter (referencesInput σ.c)).length

/-- The full cube on `n` coordinates, all real. -/
def fullState145 (c : Circuit) (sign : Nat → Bool) (r : Nat) (x0 : Nat → Bool) (n : Nat) :
    State145 :=
  { c := c, sign := sign, r := r, x0 := x0, S := List.range n, Re := List.range n,
    Fp := List.range n, dir := unitDir }

theorem fullState145_normal (n : Nat) (c : Circuit) (sign : Nat → Bool) (r : Nat)
    (x0 : Nat → Bool) (hwf : WF c) (hinp : InputsInUniverse c n)
    (hcorrect : CorrectOnCoset sign r (List.range n) c x0 (fullDirs n)) :
    (fullState145 c sign r x0 n).Normal := by
  have hnd : (List.range n).Nodup := List.nodup_range
  refine ⟨hwf, hnd, hnd, fun i hi => hi, ?_, directionChart_unit _ hnd, fun p hp => hp,
    ?_, ?_, ?_, ?_⟩
  · exact (fullState114_ok n c sign r x0 hwf hinp hcorrect).covers
  · intro i hi
    refine ⟨i, hi, ?_⟩
    simp [fullState145, unitDir]
  · intro i hi j _ hij
    refine ⟨i, hi, ?_⟩
    simp [fullState145, unitDir, Ne.symm hij]
  · intro mask h p hp
    exact h p hp
  · show CorrectOnCoset sign r (List.range n) c x0 (chartDirs (List.range n) unitDir)
    rw [chartDirs_unit]
    exact hcorrect

theorem fullState145_accepting (n : Nat) (hn : 2 ≤ n) (c : Circuit) (sign : Nat → Bool)
    (r : Nat) (x0 : Nat → Bool)
    (hcorrect : CorrectOnCoset sign r (List.range n) c x0 (fullDirs n)) :
    (fullState145 c sign r x0 n).Accepting := by
  have hnd : (List.range n).Nodup := List.nodup_range
  obtain ⟨y, hy⟩ := wsumOver_hit_residue sign (List.range n) hnd (by simpa using hn) r
  obtain ⟨mask, hmask⟩ := subCoset_point_exists x0 (fun i => if i < n then y i else x0 i)
    (List.range n) hnd (fun i hi => by
      have : ¬ i < n := fun h => hi (List.mem_range.mpr h)
      simp [this])
  have h := hcorrect mask
  unfold fullDirs at h
  refine ⟨mask, ?_⟩
  show circuitOutput c (fun i => xor (x0 i) (spanShift (chartDirs (List.range n) unitDir) mask i))
    = true
  rw [chartDirs_unit, h, hmask]
  rw [GMOD3_congr_on sign r (List.range n) (fun i => if i < n then y i else x0 i) y
    (fun i hi => by simp [List.mem_range.mp hi])]
  unfold GMOD3
  exact decide_eq_true hy

theorem one_le_ports145 {c : Circuit} {gd : GateDef} {w : Wire} (hm : gd ∈ c)
    (hr : gd.lhs = w ∨ gd.rhs = w) : 1 ≤ ports145 c w := by
  induction c with
  | nil => cases hm
  | cons g t ih =>
    have hsplit : ports145 (g :: t) w =
        ((if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)) + ports145 t w := by
      simp [ports145]
    rcases List.mem_cons.mp hm with h | h
    · have hg : g.lhs = w ∨ g.rhs = w := h ▸ hr
      rcases hg with hg | hg <;> rw [hsplit, ite_eq_left hg] <;> omega
    · have := ih h
      omega
