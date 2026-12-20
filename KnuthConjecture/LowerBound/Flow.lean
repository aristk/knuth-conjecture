import KnuthConjecture.LowerBound.Supply
import KnuthConjecture.LowerBound.Tail

set_option autoImplicit false
namespace X11

structure Pin where
  val : S
  single : Bool
  gate : Bool
  paths : Nat

def Group (σ : State145) (T : List Pin) (z : S) (b : Bool) : Prop :=
  ∀ t ∈ T, Same σ t.val z ∧ (t.single = true ↔ T.length = 1) ∧ t.gate = b

def total (L : List Pin) := (L.map Pin.paths).sum

inductive Flow (σ : State145) (strong : Bool) : List Pin → Nat → Prop
  | nil : Flow σ strong [] 0
  | atom {E L T : List Pin} {n : Nat} {x : S} :
      Flow σ strong E n → Atom σ x → Group σ L x false →
      T.Perm (L ++ E) → Flow σ strong T (n+1)
  | gate {E L T : List Pin} {n : Nat} {x y : Pin} {z : S} :
      Flow σ strong (x :: y :: E) n → Sum σ x.val y.val z → Group σ L z true →
      x.paths = total L → y.paths = total L →
      (strong = true → total L = 1 → x.single = false ∧ y.single = false) →
      T.Perm (L ++ E) → L ≠ [] → Flow σ strong T (n+1)

inductive Roots (σ : State145) : List Pin → Nat → Prop
  | nil : Roots σ [] 0
  | atom {E L T : List Pin} {n : Nat} {x : S} :
      Roots σ E n → Atom σ x → Group σ L x false →
      T.Perm (L ++ E) → Roots σ T (n+1)

inductive Peel (σ : State145) (strong : Bool) : List Pin → Nat → Prop
  | base {T n} : Roots σ T n → Peel σ strong T n
  | gate {E L T : List Pin} {n : Nat} {x y : Pin} {z : S} :
      Peel σ strong (x :: y :: E) n → Sum σ x.val y.val z → Group σ L z true →
      x.paths = total L → y.paths = total L →
      (strong = true → total L = 1 → x.single = false ∧ y.single = false) →
      T.Perm (L ++ E) → L ≠ [] → Peel σ strong T (n+1)

abbrev vals (L : List Pin) := L.map Pin.val
def debt (A : List Pin) : Int := 2 * (A.length : Int) + ((A.filter Pin.single).length : Int)

end X11
