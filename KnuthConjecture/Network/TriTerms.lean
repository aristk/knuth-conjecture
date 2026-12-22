import KnuthConjecture.Network.TriRead

set_option autoImplicit false

/-! # Replacing each signed triangle by one AND and a constant -/

namespace KnuthNet.Three

open KnuthMatrix KnuthChart Restriction Restriction.Three

variable {σ : State145} {n : Net} {a f : Nat → Nat} {G : Program}
    {o i j r s d t u v w : Nat} {V : Values} {T : List Nat}

def pair (f : Nat → Nat) (i j : Nat) (p : Bool) : Group :=
  ⟨f i,f j,true,p⟩

def lone (f : Nat → Nat) (i : Nat) : Group :=
  ⟨f i,f i,false,false⟩

def raw (p : Bool) (x : Word → Bool) : Word → Bool := fun t => xor (!p) (x t)

theorem collapse (p x y : Bool) :
    (signZ (xor p (xor x y)) + signZ (xor (!p) x) + signZ (xor (!p) y)) % 3 =
      (signZ p + signZ (xor p (x && y))) % 3 := by
  cases x <;> simp only [Bool.false_xor,Bool.true_xor,Bool.not_xor,Bool.xor_not,
    Bool.not_not,Bool.xor_true,Bool.xor_false,Bool.false_and,Bool.true_and,signZ_not] <;> omega

theorem triangle {z : Bits} {x y : Bool}
    (h : Relates σ [u,i,j]) (hz : σ.Dom z)
    (hi : signBit σ z i = xor (!(triple σ u i j)) x)
    (hj : signBit σ z j = xor (!(triple σ u i j)) y) :
    (term σ z u + term σ z i + term σ z j) % 3 =
      (signZ (triple σ u i j) + signZ (xor (triple σ u i j) (x && y))) % 3 := by
  let p := triple σ u i j
  have e := h.value false hz
  have r : signBit σ z u = xor p (xor (signBit σ z i) (signBit σ z j)) := by
    simpa [oriented,p,triple,parityOver] using e
  unfold term
  rw [r,hi,hj,xor_exchange (!triple σ u i j),Bool.xor_self,Bool.false_xor]
  exact collapse _ _ _

theorem Reading.present (h : Reading σ n a G V o)
    (inv : ∀ i ∈ n.X, f (a i) = i) {row : Word → Bits} (dom : ∀ t, σ.Dom (row t))
    (hi : i ∈ n.X.map a) (hj : j ∈ n.X.map a)
    {p : Bool} {x : Word → Duo}
    (ei : (fun t => signBit σ (row t) i) = raw p (fun t => (x t).1))
    (ej : (fun t => signBit σ (row t) j) = raw p (fun t => (x t).2)) :
    Present V row (pair f i j p) x :=
  ⟨h.input inv hi dom (p := !p) ei,fun _ => h.input inv hj dom (p := !p) ej⟩

end KnuthNet.Three
