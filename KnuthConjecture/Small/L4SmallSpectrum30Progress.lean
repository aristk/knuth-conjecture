import KnuthConjecture.Foundations.GateEliminationMOD3Degree
import KnuthConjecture.Small.L4Rank

set_option autoImplicit false

/-- `MOD 3 0 3` has ANF degree exactly 2: its `x₀x₁` coefficient is
    nonzero. Pure definitional unfolding, not a search. -/
theorem mod30_3_topCoeff_two : topCoeff (MOD 3 0 3) 2 = true := by rfl

/-- Any WF circuit computing `MOD 3 0 3` has at least one nonlinear gate:
    an `Acount = 0` (all-`XOR`) circuit is affine (`HasDegLE _ 1`), but
    `MOD 3 0 3` is not, by `mod30_3_topCoeff_two`. -/
theorem mod30_3_acount_ge_one
    (d : Circuit) (hwf : WFFrom 0 d)
    (hcomp : ∀ x, circuitOutput d x = MOD 3 0 3 x) :
    1 ≤ Acount d := by
  apply Classical.byContradiction
  intro hlt
  have hA0 : Acount d = 0 := by omega
  have hdeg : HasDegLE (circuitOutput d) 1 :=
    circuitOutput_degLE 0 d hA0 hwf
  have hdeg' : HasDegLE (MOD 3 0 3) 1 :=
    L4Rank.hasDegLE_of_eq hdeg (fun x => (hcomp x).symm)
  exact not_hasDegLE_of_topCoeff (MOD 3 0 3) 2 (by omega)
    mod30_3_topCoeff_two hdeg'

/-- Corollary at length 3: `Xcount ≤ 2`; the matching lower bound is supplied
    by the triangle bridge in `L4SmallSpectrum30TriangleBridges`. -/
theorem mod30_3_xcount_le_two
    (d : Circuit) (hwf : WFFrom 0 d)
    (hcomp : ∀ x, circuitOutput d x = MOD 3 0 3 x)
    (hlen : d.length = 3) :
    Xcount d ≤ 2 := by
  have hA1 := mod30_3_acount_ge_one d hwf hcomp
  have hXA := Xcount_Acount_length d
  omega

def pairCoeff01 (f : (Nat → Bool) → Bool) : Bool := topCoeff f 2

def pairCoeff02 (f : (Nat → Bool) → Bool) : Bool :=
  topCoeff (fun y => f (fun i => if i = 0 then y 0 else if i = 2 then y 1 else false)) 2

def pairCoeff12 (f : (Nat → Bool) → Bool) : Bool :=
  topCoeff (fun y => f (fun i => if i = 1 then y 0 else if i = 2 then y 1 else false)) 2

def cubicCoeff012 (f : (Nat → Bool) → Bool) : Bool := topCoeff f 3

/-- `MOD 3 0 3`'s ANF is `1 + x₀ + x₁ + x₂ + x₀x₁ + x₀x₂ + x₁x₂` (no cubic
    term): all three quadratic edges present, cubic coefficient absent.
    Four `rfl`s, each a fixed-arity definitional unfolding. -/
theorem mod30_3_pairCoeff01 : pairCoeff01 (MOD 3 0 3) = true := by rfl
theorem mod30_3_pairCoeff02 : pairCoeff02 (MOD 3 0 3) = true := by rfl
theorem mod30_3_pairCoeff12 : pairCoeff12 (MOD 3 0 3) = true := by rfl
theorem mod30_3_cubicCoeff012 : cubicCoeff012 (MOD 3 0 3) = false := by rfl

/-- `topCoeff` only ever evaluates its argument pointwise, so it agrees on
    pointwise-equal functions. -/
theorem topCoeff_congr :
    ∀ (n : Nat) (f g : (Nat → Bool) → Bool),
      (∀ x, f x = g x) → topCoeff f n = topCoeff g n := by
  intro n
  induction n with
  | zero => intro f g h; exact h _
  | succ n ih =>
      intro f g h
      show
        xor (topCoeff (fun x => f (updAt x n true)) n)
            (topCoeff (fun x => f (updAt x n false)) n) =
          xor (topCoeff (fun x => g (updAt x n true)) n)
            (topCoeff (fun x => g (updAt x n false)) n)
      rw [ih (fun x => f (updAt x n true)) (fun x => g (updAt x n true))
            (fun x => h (updAt x n true))]
      rw [ih (fun x => f (updAt x n false)) (fun x => g (updAt x n false))
            (fun x => h (updAt x n false))]

theorem pairCoeff01_congr {f g : (Nat → Bool) → Bool} (h : ∀ x, f x = g x) :
    pairCoeff01 f = pairCoeff01 g := topCoeff_congr 2 f g h

theorem pairCoeff02_congr {f g : (Nat → Bool) → Bool} (h : ∀ x, f x = g x) :
    pairCoeff02 f = pairCoeff02 g :=
  topCoeff_congr 2 _ _ (fun _ => h _)

theorem pairCoeff12_congr {f g : (Nat → Bool) → Bool} (h : ∀ x, f x = g x) :
    pairCoeff12 f = pairCoeff12 g :=
  topCoeff_congr 2 _ _ (fun _ => h _)

theorem cubicCoeff012_congr {f g : (Nat → Bool) → Bool} (h : ∀ x, f x = g x) :
    cubicCoeff012 f = cubicCoeff012 g := topCoeff_congr 3 f g h

/-- **The whole of `SmallSpectrum30` reduces to exactly one remaining
    lemma.** Given `three_gate_one_xor_triangle_forces_cubic`-shaped
    `htriangle` (any `d` with `Xcount d ≤ 1` and all three quadratic
    coefficients present in `circuitOutput d` must also have the cubic
    coefficient present), `MOD 3 0 3`'s own zero cubic coefficient forces
    `2 ≤ Xcount d`. Combined with `mod30_3_xcount_le_two`, this pins
    `Xcount d = 2` exactly -- `SmallSpectrum30` in full. -/
theorem xcount_ge_two_of_triangle_lemma
    (d : Circuit)
    (hcomp : ∀ x, circuitOutput d x = MOD 3 0 3 x)
    (htriangle :
      Xcount d ≤ 1 →
      pairCoeff01 (circuitOutput d) = true →
      pairCoeff02 (circuitOutput d) = true →
      pairCoeff12 (circuitOutput d) = true →
      cubicCoeff012 (circuitOutput d) = true) :
    2 ≤ Xcount d := by
  apply Classical.byContradiction
  intro hlt
  have hX1 : Xcount d ≤ 1 := by omega
  have h01 : pairCoeff01 (circuitOutput d) = true := by
    rw [pairCoeff01_congr hcomp]; exact mod30_3_pairCoeff01
  have h02 : pairCoeff02 (circuitOutput d) = true := by
    rw [pairCoeff02_congr hcomp]; exact mod30_3_pairCoeff02
  have h12 : pairCoeff12 (circuitOutput d) = true := by
    rw [pairCoeff12_congr hcomp]; exact mod30_3_pairCoeff12
  have hcubic := htriangle hX1 h01 h02 h12
  rw [cubicCoeff012_congr hcomp, mod30_3_cubicCoeff012] at hcubic
  exact Bool.noConfusion hcubic
