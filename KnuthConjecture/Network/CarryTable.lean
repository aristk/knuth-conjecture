import KnuthConjecture.Network.CarryCode

set_option autoImplicit false

/-! # The only two replacements required by the four-point test -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


def slopeBit (X Y e a b : Bool) : Bool := xor e (xor (X && a) (Y && b))

def reading (L R : Bool → Bool) (X Y e a b : Bool) : Bool :=
  gateCode L R (slopeBit X Y e a b) a b

def replacement (d b : Bool) : Bool := if d then !b else true

def TestsPair (F : Bool → Bool → Bool) : Prop :=
  ∀ a b c d, F a b = F c d → selectPair true a b = selectPair true c d

def Replaces (L R : Bool → Bool) (X Y d : Bool) : Prop :=
  (d = true → R false = R true ∧ Y = true) ∧
  ∀ e a b, let old := reading L R X Y e
           let new := gateCode L R (replacement d b) a b
           (TestsPair old → old a b = new) ∧ ∃ c f, old c f = new

private def twoBits (x y b : Bool) := if b then y else x

set_option maxHeartbeats 2000000 in
private theorem table :
    ∀ l₀ l₁ r₀ r₁ X Y : Bool,
      (∃ e, TestsPair (reading (twoBits l₀ l₁) (twoBits r₀ r₁) X Y e)) →
      ∃ d, Replaces (twoBits l₀ l₁) (twoBits r₀ r₁) X Y d := by
  unfold Replaces TestsPair
  decide

theorem gateCode.replacement (L R : Bool → Bool) (X Y : Bool)
    (test : ∃ e, TestsPair (reading L R X Y e)) : ∃ d, Replaces L R X Y d := by
  have eq (f : Bool → Bool) : twoBits (f false) (f true) = f := by funext b; cases b <;> rfl
  have h := table (L false) (L true) (R false) (R true) X Y
  rw [eq L,eq R] at h
  exact h test

end KnuthNet
