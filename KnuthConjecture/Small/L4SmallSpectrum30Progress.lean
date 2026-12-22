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

/-- At length three at least one gate must be nonlinear. -/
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

/-- Coefficients depend only on the function computed. -/
theorem topCoeff_congr :
    ∀ (n : Nat) (f g : (Nat → Bool) → Bool),
      (∀ x, f x = g x) → topCoeff f n = topCoeff g n := by
  intro n f g h
  exact congrArg (fun u => topCoeff u n) (funext h)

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

/-- Equality of three bits has all three quadratic terms but no cubic term. -/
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
  rw [funext hcomp] at htriangle
  have two (h : Xcount d ≤ 1) : False := by
    have e := htriangle h mod30_3_pairCoeff01 mod30_3_pairCoeff02 mod30_3_pairCoeff12
    rw [mod30_3_cubicCoeff012] at e
    contradiction
  exact Nat.lt_of_not_ge two
