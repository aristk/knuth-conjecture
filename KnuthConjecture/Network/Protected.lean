import KnuthConjecture.Network.LinearShadow

set_option autoImplicit false

/-! # Tracking which original signs and readings survive separately -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e l u : Nat} {s : Row}

/-- Outside of D every surviving sign is alone in its class, and none
of its old readings has been discarded. -/
def Protected (σ τ : State145) (v : Values) (X T D : List Nat) : Prop :=
  ∀ p ∈ τ.S, p ∉ D →
    (∀ i ∈ σ.S, Same τ.Dom (coord i) (coord p) → i = p) ∧
    ∀ q ∈ X, Same σ.Dom (wire v q) (coord p) → q ∈ T

def Limited (σ τ : State145) (v : Values) (X T : List Nat) (d : Nat) : Prop :=
  ∃ D, D.length ≤ d ∧ Protected σ τ v X T D

namespace Limited

theorem refl (hi : Inst11 σ) : Limited σ σ v X X d :=
  ⟨[],by simp,fun _ hp _ => ⟨fun _ he eq => eq.name hi he hp,fun _ h _ => h⟩⟩

theorem mono (h : Limited σ τ v X T d) (he : d ≤ e) : Limited σ τ v X T e := by
  obtain ⟨D,hd,hp⟩ := h
  exact ⟨_,Nat.le_trans hd he,hp⟩

theorem congr (h : Limited σ τ w X T d) (he : ∀ i ∈ X, ∀ x, w x i = v x i) :
    Limited σ τ v X T d := by
  obtain ⟨D,hd,hp⟩ := h
  refine ⟨_,hd,fun p hl hn => ⟨(hp p hl hn).1,?_⟩⟩
  intro q hq eq
  exact (hp p hl hn).2 q hq ((Same.of_eq (fun z _ => he q hq z)).trans eq)

theorem trans (h : Limited σ τ v X T d) (k : Limited τ ρ v T U e)
    (hs : Sub σ τ) (ht : Sub τ ρ) (hr : ρ.S ⊆ τ.S) :
    Limited σ ρ v X U (d+e) := by
  obtain ⟨D,hd,hp⟩ := h
  obtain ⟨E,he,hq⟩ := k
  refine ⟨D++E,by rw [List.length_append];omega,?_⟩
  intro p hl hn
  obtain ⟨nd,ne⟩ := not_or.mp (mt List.mem_append.mpr hn)
  obtain ⟨s,u⟩ := hp _ (hr hl) nd
  obtain ⟨t,w⟩ := hq _ hl ne
  refine ⟨?_,fun i hi eq => w i (u i hi eq) (eq.restrict hs.dom)⟩
  intro l hm eq
  have ha : Atom σ (coord l) := atom_iff.mpr (.inr ⟨_,hm,.refl _ _⟩)
  rcases atom_iff.mp (hs.atoms _ ha) with hf | ⟨r,hr',es⟩
  · exact (varying_coord ht.inst hl (eq.symm.fixed (hf.restrict ht.dom))).elim
  have ep := t _ hr' ((es.symm.restrict ht.dom).trans eq)
  exact s _ hm (ep ▸ es)

end Limited

/-- Only steps with an exact final price on a clean chart need a
bound on the number of exceptional sign classes. -/
structure Measured (σ τ : State145) (v : Values) (X Y : List Nat) (R : Rows) (P T Z : List Nat)
    (S : Rows) (Q : List Nat) (α : Int) (d : Nat) : Prop
    extends Step σ τ v X Y R P T Z S Q α where
  bound : bill σ τ = cost X Y R P + α - cost T Z S Q → aux145 τ = 0 →
    Limited σ τ v X T d

namespace Measured
variable (h : Measured σ τ v X Y R P T Z S Q α d)

theorem refl (hl : Lin X Y R P) (hv : Holds σ.Dom v R) (hi : Inst11 σ) :
    Measured σ σ v X Y R P X Y R P 0 d :=
  ⟨Step.refl hl hv hi,fun _ _ => Limited.refl hi⟩

theorem strict (hs : Step σ τ v X Y R P T Z S Q α) (he : α < β) :
    Measured σ τ v X Y R P T Z S Q β d :=
  ⟨hs.mono (by omega),fun eq _ => by have := hs.toll.price;omega⟩

include h

theorem mono (he : α ≤ β) (hd : α = β → d ≤ e) :
    Measured σ τ v X Y R P T Z S Q β e := by
  refine ⟨h.toStep.mono he,fun eq hc => ?_⟩
  have := h.toll.price
  exact (h.bound (by omega) hc).mono (hd (by omega))

theorem trans (k : Measured τ ρ v T Z S Q U V K L β e) :
    Measured σ ρ v X Y R P U V K L (α+β) (d+e) := by
  refine ⟨h.toStep.trans k.toStep,fun eq hc => ?_⟩
  have := h.toll.price
  have := k.toll.price
  have a : bill σ τ = cost X Y R P + α - cost T Z S Q := by unfold bill at *;omega
  have b : bill τ ρ = cost T Z S Q + β - cost U V K L := by unfold bill at *;omega
  have clean := ((k.toll.trail.weaken (fun _ : True => b)).clean h.sub.inst hc).1
  exact (h.bound a clean).trans (k.bound b hc) h.sub k.sub k.toll.trail.subset

end Measured
end KnuthNet
