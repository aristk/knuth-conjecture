import KnuthConjecture.Charts.AffineChart
import KnuthConjecture.Charts.Case4cdClassifyResidual
import KnuthConjecture.Charts.RichCosetEntry

open ValidateWeightedGENormalization (referencesInput)

def pureWire114 (prior : List Bool) : Wire → Bool
  | .inp _ => true
  | .const _ => true
  | .gate j => prior.getD j false

def pureFlagsAux114 : List Bool → Circuit → List Bool
  | _, [] => []
  | prior, gd :: rest =>
      let v := (match gd.fn with
        | .xorLike _ => true
        | .andLike _ _ _ => false) && pureWire114 prior gd.lhs && pureWire114 prior gd.rhs
      v :: pureFlagsAux114 (prior ++ [v]) rest

/-- Gate `g` is an XOR signal with no AND ancestor. -/
def pureGate114 (c : Circuit) (g : Nat) : Bool := (pureFlagsAux114 [] c).getD g false

inductive Sym114 where
  | coord (i : Nat)
  | gate (g : Nat)
  | bit (k : Nat)
deriving DecidableEq

structure Eqn114 where
  syms : List Sym114
  rhs : Bool

def symVal114 (c : Circuit) (x b : Nat → Bool) : Sym114 → Bool
  | .coord i => x i
  | .gate g => (runCircuitAux x [] c).getD g false
  | .bit k => b k

def eqnHolds114 (c : Circuit) (x b : Nat → Bool) (e : Eqn114) : Prop :=
  (e.syms.map (symVal114 c x b)).foldr xor false = e.rhs

def SymOK114 (c : Circuit) (S : List Nat) (h : Nat) : Sym114 → Prop
  | .coord i => i ∈ S
  | .gate g => g < c.length ∧ pureGate114 c g = true
  | .bit k => k < h

def InChart114 (S Fp : List Nat) (dir : Nat → Nat → Bool) (x0 x : Nat → Bool) : Prop :=
  ∃ mask : List Bool, ∀ i ∈ S, x i = xorDir x0 (spanShift (chartDirs Fp dir) mask) i

def Describes114 (c : Circuit) (S Fp : List Nat) (dir : Nat → Nat → Bool)
    (x0 : Nat → Bool) (E : List Eqn114) (h : Nat) : Prop :=
  (∀ e ∈ E, e.syms.length ≤ 3 ∧ ∀ s ∈ e.syms, SymOK114 c S h s) ∧
  ∀ x : Nat → Bool, InChart114 S Fp dir x0 x ↔ ∃ b : Nat → Bool, ∀ e ∈ E, eqnHolds114 c x b e

structure State114 where
  c : Circuit
  sign : Nat → Bool
  r : Nat
  x0 : Nat → Bool
  S : List Nat
  Fp : List Nat
  dir : Nat → Nat → Bool
  d : Nat
  T : List Nat
  E : List Eqn114
  h : Nat

structure State114.OK (n : Nat) (σ : State114) : Prop where
  wf : WF σ.c
  inputs : InputsInUniverse σ.c n
  Snodup : σ.S.Nodup
  active : ∀ x ∈ σ.S, x < n
  chart : DirectionChart σ.Fp σ.dir
  pivotsActive : ∀ x ∈ σ.Fp, x ∈ σ.S
  codim : σ.Fp.length + σ.d = σ.S.length
  Tnodup : σ.T.Nodup
  marksActive : ∀ t ∈ σ.T, t ∈ σ.S
  covers : ∀ k, referencesInput σ.c k = true → k ∈ σ.T
  adapted : ∀ p ∈ σ.Fp, p ∉ σ.T → ∀ t ∈ σ.T, σ.dir p t = false
  describes : Describes114 σ.c σ.S σ.Fp σ.dir σ.x0 σ.E σ.h
  correct : CorrectOnCoset σ.sign σ.r σ.S σ.c σ.x0 (chartDirs σ.Fp σ.dir)

def fullState114 (c : Circuit) (sign : Nat → Bool) (r : Nat) (x0 : Nat → Bool) (n : Nat) :
    State114 :=
  { c := c, sign := sign, r := r, x0 := x0, S := List.range n, Fp := List.range n,
    dir := unitDir, d := 0, T := List.range n, E := [], h := 0 }

theorem fullState114_ok (n : Nat) (c : Circuit) (sign : Nat → Bool) (r : Nat)
    (x0 : Nat → Bool) (hwf : WF c) (hinp : InputsInUniverse c n)
    (hcorrect : CorrectOnCoset sign r (List.range n) c x0 (fullDirs n)) :
    (fullState114 c sign r x0 n).OK n := by
  have hnd : (List.range n).Nodup := List.nodup_range
  refine ⟨hwf, hinp, hnd, ?_, directionChart_unit _ hnd, fun x hx => hx, ?_, hnd,
    fun t ht => ht, ?_, ?_, ?_, hcorrect⟩
  · intro x hx
    exact List.mem_range.mp hx
  · show (List.range n).length + 0 = (List.range n).length
    rfl
  · intro k hk
    change referencesInput c k = true at hk
    show k ∈ List.range n
    apply List.mem_range.mpr
    unfold referencesInput at hk
    obtain ⟨gd, hgd, href⟩ := List.any_eq_true.mp hk
    obtain ⟨q, hq, hqeq⟩ := List.getElem_of_mem hgd
    have hq' := hinp q hq k
    have hget : c.getD q GATE_DEFAULT = gd := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
      simpa using hqeq
    apply hq'
    rw [hget]
    unfold refsInpB
    exact href
  · intro p hpF hp
    exact absurd hpF hp
  · refine ⟨?_, ?_⟩
    · intro e he
      exact absurd he (List.not_mem_nil)
    · intro x
      constructor
      · intro _
        exact ⟨fun _ => false, fun e he => absurd he (List.not_mem_nil)⟩
      · intro _
        obtain ⟨mask, hmask⟩ := subCoset_point_exists x0
          (fun i => if i < n then x i else x0 i) (List.range n) hnd
          (fun i hi => by
            have : ¬ i < n := fun h => hi (List.mem_range.mpr h)
            simp [this])
        refine ⟨mask, fun i hi => ?_⟩
        have hin : i < n := List.mem_range.mp hi
        have := congrFun hmask i
        simp only [hin, ite_true] at this
        show x i = xor (x0 i) (spanShift (chartDirs (List.range n) unitDir) mask i)
        rw [chartDirs_unit]
        exact this.symm
