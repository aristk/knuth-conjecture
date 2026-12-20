import KnuthConjecture.LowerBound.Branch

set_option autoImplicit false
namespace X11

abbrev S := Signal11
def Fixed (σ : State145) (x : S) : Prop := ∃ b, ∀ y, σ.Dom y → x y = b
def Same (σ : State145) (x z : S) : Prop := ∃ b, ∀ y, σ.Dom y → x y = xor (z y) b
def Atom (σ : State145) (x : S) : Prop :=
  Fixed σ x ∨ ∃ i ∈ σ.S, Same σ x (input11 i)
def Sum (σ : State145) (x y z : S) : Prop :=
  Same σ z (fun v => xor (x v) (y v))
structure Sub (σ τ : State145) : Prop where
  inst : Inst11 τ
  dom : ∀ y, τ.Dom y → σ.Dom y
  target : ∀ y, τ.Dom y → circuitOutput τ.c y = circuitOutput σ.c y
  atoms : ∀ x, Atom σ x → Atom τ x
  dim : τ = σ ∨ τ.Fp.length < σ.Fp.length

open Classical in

noncomputable def wt (σ : State145) (x : S) : Nat := if Fixed σ x then 0 else 1
noncomputable def mass (σ : State145) (E : List S) : Nat := (E.map (wt σ)).sum

/-- One output list per node. Each occurrence is one wire, with free phase. -/
inductive Net (σ : State145) : List S → Nat → Prop
  | nil : Net σ [] 0
  | atom {E L T : List S} {n : Nat} {x : S} :
      Net σ E n → Atom σ x → (∀ u ∈ L, Same σ u x) → T.Perm (L ++ E) → Net σ T (n+1)
  | gate {E L T : List S} {n : Nat} {x y z : S} :
      Net σ (x :: y :: E) n → Sum σ x y z → (∀ u ∈ L, Same σ u z) →
      T.Perm (L ++ E) → Net σ T (n+1)

end X11
