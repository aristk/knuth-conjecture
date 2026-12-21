import KnuthConjecture.Network.OneLoss
import KnuthConjecture.Network.Measured

set_option autoImplicit false

/-! # Preserving all unaffected signs when assigning an input or a pair -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e l u : Nat} {s : Row}

theorem Lin.measured_fix (h : Lin X Y R P) (hv : Holds σ.Dom v R) (hi : Inst11 σ)
    (ha : Atom σ (wire v i)) (hx : i ∈ X) (ht : Toll σ τ α) (he : α ≤ 4)
    (hf : Fixed τ.Dom (wire v i)) (hr : Fixed σ.Dom (wire v i) → σ = τ) :
    ∃ S Q, Measured σ τ v X Y R P (X.erase i) Y S Q
      (α - 1 - (R.flatten ++ P).count i) 0 ∧
      ∀ j, j ≠ i → (R.flatten ++ P).count j = (S.flatten ++ Q).count j := by
  obtain ⟨S,Q,hs,back,paid,hk⟩ := h.fix_traced hv hx ht hf
  exact ⟨_,_,⟨hs,fun eq hc => .ordinary (Limited.fixed hs.toll hi eq (by have := ht.price;omega)
    hc ha hr hf) paid back⟩,hk⟩

theorem single_request (hi : Inst11 σ) (ha : Atom σ t) :
    ∃ τ, Toll σ τ 4 ∧ Fixed τ.Dom t ∧ (Fixed σ.Dom t → σ = τ) := by
  by_cases hf : Fixed σ.Dom t
  · exact ⟨σ,(Toll.refl hi).mono (by decide),hf,fun _ => rfl⟩
  obtain ⟨τ,ht,hf'⟩ := atomToll hi ha
  exact ⟨_,ht,hf',fun h => (hf h).elim⟩

theorem pair_request {t' : Sig} (hi : Inst11 σ) (ha : Atom σ t) (hb : Atom σ t') :
    ∃ τ, ((Toll σ τ 4 ∧ Same τ.Dom t t') ∨ (Toll σ τ 7 ∧ Fixed τ.Dom t ∧ Fixed τ.Dom t')) ∧
      (Same σ.Dom t t' → σ = τ) := by
  by_cases he : Same σ.Dom t t'
  · exact ⟨σ,.inl ⟨(Toll.refl hi).mono (by decide),he⟩,fun _ => rfl⟩
  obtain ⟨τ,h⟩ := pairToll hi ha hb
  exact ⟨_,h,fun eq => (he eq).elim⟩

theorem Lin.measured_pair (h : Lin X Y R P) (hv : Holds σ.Dom v R) (hi : Inst11 σ)
    (ha : Atoms σ v X) (hp : p ∈ X) (hq : q ∈ X) (hne : p ≠ q)
    (ht : (Toll σ τ 4 ∧ Same τ.Dom (wire v p) (wire v q)) ∨
      (Toll σ τ 7 ∧ Fixed τ.Dom (wire v p) ∧ Fixed τ.Dom (wire v q)))
    (hr : Same σ.Dom (wire v p) (wire v q) → σ = τ) :
    ∃ T S Q, Measured σ τ v X Y R P T Y S Q
      (3 + (if (R.flatten ++ P).count p = 0 then 1 else 0) +
        (if (R.flatten ++ P).count q = 0 then 1 else 0)) 1 ∧
      Same τ.Dom (wire v p) (wire v q) ∧
      ∀ j ∈ X, j ≠ p → j ≠ q → j ∈ T ∧ (R.flatten ++ P).count j = (S.flatten ++ Q).count j := by
  obtain ⟨T,S,Q,hs,back,paid,eq,keep⟩ := h.price_pair_traced hv hp hq hne ht
  have bound : bill σ τ < 8 := ht.elim (fun h => by have := h.1.price;omega)
    (fun h => by have := h.1.price;omega)
  exact ⟨_,_,_,⟨hs,fun e hc => .ordinary (Limited.pair hs.toll hi e (by omega) hc ha hp hq hr eq
    (fun _ hj ep eq => (keep _ hj ep eq).1)) paid back⟩,eq,keep⟩

end KnuthNet
