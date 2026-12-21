import KnuthConjecture.Network.CarryValues

set_option autoImplicit false

/-! # A two-bit code for both readings of the common gate -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


variable {T' : Box} {P' : Settings} {r' s' δ θ : Bool} {L' R' : Bool → Bool}

def gateCode (L R : Bool → Bool) (m a b : Bool) : Bool :=
  (if m then L a else !a) && R b

structure CarryCode (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring)
    (u i j : Nat) (A B : Box) (e c : Nat) (T : Box)
    (P : Settings) (s : Sig) (δ θ : Bool) (L R : Bool → Bool) : Prop
    extends Carry σ τ n a q t p b g H m f u i j A B e c T where
  follows : Follows σ.Dom n.v P n.G
  input : ∃ w, g.reads w ∧ w ≠ q ∧ Same σ.Dom s (n.port w)
  formula : ∀ x, σ.Dom x → n.v x g.dst = xor δ (xor (t x) b && s x)
  pair : R false = R true → OnPair H q j
  eval : ∀ x, σ.Dom x → xor (t x) b = true → ∀ v : Bits,
    (∀ l ∈ n.U, v l = n.v x l) → AtGates P H v →
    v A.dst = xor θ (gateCode L R (xor δ (v g.dst))
      (mismatch σ (triple τ u (a i) (a j)) (a i) x) (mismatch σ (triple τ u (a i) (a j)) (a j) x))

namespace Carry
variable (h : Carry σ τ n a q t p b g H m f u i j A B e c T')
include h

local notation "π" => triple τ u (a i) (a j)
local notation "F" => ThreeFiber σ t u (a i) (a j)
local notation "α" => mismatch σ π (a i)
local notation "β" => mismatch σ π (a j)
local notation "χ" => fun x => xor (t x) b

theorem code : ∃ P s δ θ L R, CarryCode σ τ n a q t p b g H m f u i j A B e c T' P s δ θ L R := by
  obtain ⟨P,hs⟩ := h.fit.run.sound.settings
  obtain ⟨s,δ,hw,hm⟩ := h.partner
  obtain ⟨r,l,θ,tab⟩ := A.ordered_and P h.andA h.ae h.other.ae (h.diff h.other)
  have he (x) (hx : σ.Dom x) : n.v x A.dst = xor θ (xor r (n.v x e) && xor l (n.v x c)) :=
    (hs _ h.ag x hx).trans (tab _)
  have hr := h.literal (r := r) (s := l) (c := c) (Same.of_phase (b := θ) he)
  obtain ⟨L,hl⟩ := h.left_value hs (δ := δ) (by
    intro x hx
    obtain ⟨hx',tx⟩ := (h.face.dom _).mp hx
    rw [hm _ hx',tx];simp) hr
  obtain ⟨R,pair,right⟩ := h.right_side l
  refine ⟨P,s,δ,θ,L,R,h,hs,hw,hm,pair,?_⟩
  intro x hx tx v hold ev
  rw [ev _ h.old,tab,hl x hx v hold ev,h.right_value hs hx hold ev,right x hx tx]
  rfl

end Carry
end KnuthNet
