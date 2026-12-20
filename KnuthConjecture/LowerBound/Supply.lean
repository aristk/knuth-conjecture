import KnuthConjecture.LowerBound.Net

set_option autoImplicit false
namespace X11

def Supply (σ : State145) (E : List S) (n : Nat) : Prop :=
  ∃ m ≤ n, ∃ L, Net σ L m ∧ ∀ x ∈ E, Fixed σ x ∨ x ∈ L

def Bill (σ τ : State145) (A E : List S) (n : Nat) (d : Int) : Prop :=
  Sub σ τ ∧ (∀ x ∈ A, Fixed τ x) ∧
    ∃ m ≤ n, Supply τ E m ∧
      phi11 σ - phi11 τ + m + mass τ E ≤ (n : Int) + E.length + d

def Pay (σ : State145) (A E : List S) (n : Nat) (d : Int) : Prop :=
  ∃ τ, Bill σ τ A E n d

def One (N : Nat) : Prop :=
  ∀ {σ : State145} {x : S} {E : List S} {n : Nat}, Inst11 σ → n ≤ N →
    Net σ (x :: E) n → Pay σ [x] E n 3

end X11
