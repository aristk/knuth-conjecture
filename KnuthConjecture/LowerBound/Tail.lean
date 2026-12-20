import KnuthConjecture.LowerBound.Net

set_option autoImplicit false
namespace X11

/-- A fixed gate saves an extra node if it branches or has a live operand. -/
def Gain (σ τ : State145) (j : Nat) : Prop :=
  ∃ hj : j < σ.c.length, Fixed τ (gv11 σ.c j) ∧
    (2 ≤ ports145 σ.c (.gate j) ∨
      ¬ Fixed τ (fun v => wv11 σ.c v σ.c[j].lhs) ∨
      ¬ Fixed τ (fun v => wv11 σ.c v σ.c[j].rhs))

def Bonus (σ τ : State145) (J : List Nat) := ∃ j ∈ J, Gain σ τ j

inductive Tail (σ : State145) (out : S) : List S → Nat → List Nat → Prop
  | done {z : S} : Same σ out z → Tail σ out [z] 0 []
  | step {J : List Nat} {j : Nat} {E L T : List S} {n : Nat} {x y z : S} {f : GateFn} :
      Tail σ out T n J → Same σ z (fun v => evalGate f (x v) (y v)) →
      (∀ u ∈ L, Same σ u z) → L ≠ [] → T.Perm (L ++ E) →
      (∀ τ, Gain σ τ j → Fixed τ z ∧ (2 ≤ L.length ∨ ¬ Fixed τ x ∨ ¬ Fixed τ y)) →
      Tail σ out (x :: y :: E) (n+1) (j :: J)

end X11
