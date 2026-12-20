import KnuthConjecture.Charts.GMOD3NotAffine
import KnuthConjecture.Charts.V14over5Skeleton

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

/-- `V = G + U`: the gates and the distinct inputs the circuit reads. -/
def vWeight37 (σ : State145) : Nat := σ.c.length + reads145 σ

/-- The potential `P = 6 f - 2 m - V` of Theorem 2, with `f` the dimension and `m` the number of
    real coordinates. -/
def pot37 (σ : State145) : Int :=
  6 * (σ.Fp.length : Int) - 2 * (σ.Re.length : Int) - (vWeight37 σ : Int)

/-- An instance of Theorem 2: a normal accepting state without auxiliary coordinates. -/
structure Inst37 (σ : State145) : Prop where
  normal : σ.Normal
  accepting : σ.Accepting
  noAux : aux145 σ = 0

/-- The full cube of a correct circuit is an instance. -/
theorem inst37_fullState (n : Nat) (hn : 2 ≤ n) (c : Circuit) (sign : Nat → Bool) (r : Nat)
    (x0 : Nat → Bool) (hwf : WF c) (hinp : InputsInUniverse c n)
    (hcorrect : CorrectOnCoset sign r (List.range n) c x0 (fullDirs n)) :
    Inst37 (fullState145 c sign r x0 n) :=
  ⟨fullState145_normal n c sign r x0 hwf hinp hcorrect,
    fullState145_accepting n hn c sign r x0 hcorrect,
    by simp [aux145, fullState145]⟩
