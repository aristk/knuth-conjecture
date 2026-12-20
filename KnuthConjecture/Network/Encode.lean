import KnuthConjecture.Network.Trace

set_option autoImplicit false

/-!
# Naming an ordinary circuit

Inputs use their own indices below a fresh bound m. The single
name m carries a constant up to phase. Gate j has name m+1+j.
-/

namespace KnuthNet

open KnuthMatrix
open ValidateWeightedGENormalization (referencesInput)

def label (m : Nat) : Wire → Nat
  | .inp i => i
  | .const _ => m
  | .gate i => m + 1 + i

def conjOf : GateFn → Bool
  | .xorLike _ => false
  | .andLike _ _ _ => true

def encode (m k : Nat) (c : Circuit) : Program :=
  c.mapIdx (fun i g => ⟨m + 1 + (k + i), label m g.lhs, label m g.rhs, conjOf g.fn⟩)

def values (m : Nat) (c : Circuit) : Values :=
  fun x i => if i < m then x i else if i = m then false else
    (runCircuitAux x [] c).getD (i - (m + 1)) false

def Available (U : List Nat) (m k : Nat) : Prop :=
  m ∈ U ∧ (∀ j, j < k → m + 1 + j ∈ U) ∧ (∀ i ∈ U, i ≤ m + k)

def coord (i : Nat) : Sig := fun x => x i

theorem values_lt {m i : Nat} (hi : i < m) (c : Circuit) :
    wire (values m c) i = coord i := by
  funext x
  simp [wire, values, hi, coord]

#print axioms values_lt

theorem values_gate (m j : Nat) (c : Circuit) (x : Bits) :
    values m c x (m + 1 + j) = (runCircuitAux x [] c).getD j false := by
  simp [values, show ¬m + 1 + j < m by omega, show m + 1 + j ≠ m by omega]

#print axioms values_gate

theorem values_const (m : Nat) (c : Circuit) (x : Bits) : values m c x m = false := by
  simp [values]

#print axioms values_const

theorem encode_length (m k : Nat) (c : Circuit) : (encode m k c).length = c.length := by
  simp [encode]

#print axioms encode_length

theorem encoded_op (D : Domain) (g : GateFn) (a b : Sig) :
    Op D (conjOf g) a b (fun x => evalGate g (a x) (b x)) := by
  cases g with
  | xorLike c =>
    exact Same.of_phase (b := c) (fun _ _ => Bool.xor_comm _ _)
  | andLike u v c =>
    refine ⟨u, v, Same.of_phase (b := c) ?_⟩
    intro x _
    simp only [evalGate, Bool.xor_comm (a x) u, Bool.xor_comm (b x) v, Bool.xor_comm _ c]

#print axioms encoded_op

end KnuthNet
