import KnuthConjecture.Network.ComparisonCodes
import KnuthConjecture.Network.SymbolicCodes

set_option autoImplicit false

/-! # A selector at the corrected input must be unchanged -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

def controlBit (stop shift d bit : Bool) : Bool :=
  if d then (if stop then shift else xor shift bit) else bit

def selectorJ (a b stop shift : Bool) : SignalCode :=
  fun d _ i _ q => xor a (xor d q) && xor b (controlBit stop shift d (xor q i))

def selectorK (c d stop shift e : Bool) : SignalCode :=
  fun x _ i j q => xor c (xor (x && e) j) && xor d (controlBit stop shift x (xor q i))

instance (s : Bool) (F G : CodeBit) : Decidable (Distinguishes s F G) := by
  unfold Distinguishes
  infer_instance

theorem selector_open (a b c d : Bool)
    (h : Distinguishes true
      (fun i _ q => xor a q && xor b (xor q i))
      (fun i j q => xor c j && xor d (xor q i))) :
    a = c ∧ b = true ∧ d = false := by
  refine ⟨?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro ne
    exact h.left (j := c) (q := a) (bne_iff_ne.mpr (Ne.symm ne)) (by simp) (by simp)
  · rw [← Bool.not_eq_false]
    intro off
    exact h.diagonal c (by simp [off]) (by simp)
  rw [← Bool.not_eq_true]
  intro off
  exact h.middle (i := false) (q := true) rfl rfl (by simp [off])

private theorem selector_shut (a stop l shut r e s : Bool)
    (h : Distinguishes s
      (onCube (selectorJ a true stop l) true s)
      (onCube (selectorK a false shut r e) true s)) :
    stop = false ∧ l = false := by
  -- At j = e ⊕ a the second signal vanishes for all i and q.
  have off (i q) : onCube (selectorK a false shut r e) true s i (xor e a) q = false := by
    simp [onCube, selectorK]
  refine ⟨?_, ?_⟩
  · rw [← Bool.not_eq_true]
    intro block
    have eq : xor (xor e a) (xor (xor e a) s) = s := by
      rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    exact h.left eq (by simp [onCube, selectorJ, controlBit, block])
      ((off _ _).trans (off _ _).symm)
  rw [← Bool.not_eq_true]
  intro change
  exact h.diagonal (xor e a) (by simp [onCube, selectorJ, controlBit, change])
    ((off _ _).trans (off _ _).symm)

theorem TestsBoth.selector {a b c d stop l shut r e : Bool}
    (h : TestsBoth (selectorJ a b stop l) (selectorK c d shut r e)) :
    stop = false ∧ l = false := by
  obtain ⟨eq,eb,ed⟩ := selector_open a b c d (by simpa [Distinguishes,onCube,selectorJ,selectorK,controlBit] using h.1)
  obtain ⟨s,hs⟩ := h.2
  subst c b d
  exact selector_shut _ _ _ _ _ _ _ hs

end KnuthNet
