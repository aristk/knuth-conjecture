import KnuthConjecture.Network.Protected
import KnuthConjecture.Network.ColorPivot

set_option autoImplicit false

/-! # Accounting for sign classes in an exact restriction -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {v : Values} {X Y P Q T Z : List Nat} {R S : Rows} {U V L : List Nat}
    {K : Rows} {α β : Int} {d e : Nat}

/-- The pivot with four other positions consumes the one special
operation. It preserves every surviving sign separately and leaves
wide rows. In this case only changes affecting one original read at
a time are needed. -/
def SparseBack (D : Domain) (v : Values) (X : List Nat) (R S : Rows) : Prop :=
  ∀ ⦃x y z⦄, D x → D y → D z → DisjointChange v X x y z →
    SingleChange v X x y → SingleChange v X x z → QuietRows v x y z S → PlainRows v x y z R

def Recovery (σ τ : State145) (v : Values) (X Y : List Nat) (R : Rows) (T Z : List Nat)
    (S : Rows) (d : Nat) : Prop :=
  Carried τ.Dom v X R S ∨
    (d = 1 ∧ (∃ i ∈ Y, i ∉ Z) ∧ WideRows S ∧ Limited σ τ v X T 0 ∧ SparseBack τ.Dom v X R S)

structure Receipt (σ τ : State145) (v : Values) (X Y : List Nat) (R : Rows) (P T Z : List Nat)
    (S : Rows) (Q : List Nat) (d : Nat) : Prop where
  limited : Limited σ τ v X T d
  track : d ≤ 1 → Solvent Y R P → Solvent Z S Q ∧ Recovery σ τ v X Y R T Z S d

theorem Recovery.prefix (h : Recovery τ ρ v T Z S U V K e)
    (hs : Sub σ τ) (ht : Sub τ ρ) (hr : ρ.S ⊆ τ.S) (hd : d + e ≤ 1)
    (hx : T ⊆ X) (hy : Z ⊆ Y) (hp : Carried τ.Dom v X R S)
    (hl : Limited σ τ v X T d) : Recovery σ ρ v X Y R U V K (d+e) := by
  rcases h with ha | ⟨eq,⟨i,hi,ne⟩,hw,he,hb⟩
  · exact .inl (hp.trans ha ht.dom hx)
  have hz : d = 0 := by omega
  subst d
  refine .inr ⟨by omega,⟨_,hy hi,ne⟩,hw,hl.trans he hs ht hr,?_⟩
  intro x y z h₁ h₂ h₃ ha one two ht'
  apply hp (ht.dom _ h₁) (ht.dom _ h₂) (ht.dom _ h₃) ha
  exact hb h₁ h₂ h₃ (fun _ e => ha _ (hx e)) (fun _ e _ f => one _ (hx e) _ (hx f))
    (fun _ e _ f => two _ (hx e) _ (hx f)) ht'

theorem Receipt.mono (h : Receipt σ τ v X Y R P T Z S Q d) (hd : d ≤ e) :
    Receipt σ τ v X Y R P T Z S Q e := by
  refine ⟨h.limited.mono hd,?_⟩
  intro he hp
  obtain ⟨paid,hr⟩ := h.track (by omega) hp
  refine ⟨paid,?_⟩
  rcases hr with hc | ⟨ed,rest⟩
  · exact .inl hc
  exact .inr ⟨by omega,rest⟩

theorem Receipt.trans (h : Receipt σ τ v X Y R P T Z S Q d)
    (k : Receipt τ ρ v T Z S Q U V K L e)
    (hs : Sub σ τ) (ht : Sub τ ρ) (hr : ρ.S ⊆ τ.S) (hx : T ⊆ X) (hy : Z ⊆ Y)
    (ok : d = 0 ∨ Y = Z ∨ 1 ≤ e) : Receipt σ ρ v X Y R P U V K L (d+e) := by
  refine ⟨h.limited.trans k.limited hs ht hr,?_⟩
  intro hd hp
  obtain ⟨paid,ha⟩ := h.track (by omega) hp
  obtain ⟨paid',hb⟩ := k.track (by omega) paid
  refine ⟨paid',hb.prefix hs ht hr hd hx hy ?_ h.limited⟩
  rcases ha with hc | ⟨ed,⟨i,hi,ne⟩,_⟩
  · exact hc
  have eq : Y = Z := (ok.resolve_left (by omega)).resolve_right (by omega)
  exact (ne (eq ▸ hi)).elim

theorem Receipt.ordinary (hl : Limited σ τ v X T d)
    (hp : Solvent Y R P → Solvent Z S Q) (hc : Carried τ.Dom v X R S) :
    Receipt σ τ v X Y R P T Z S Q d := ⟨hl,fun _ e => ⟨hp e,.inl hc⟩⟩

theorem Receipt.pre (h : Receipt σ τ v X Z S Q T V K L d)
    (sub : Z ⊆ Y) (hp : Solvent Y R P → Solvent Z S Q)
    (hc : Solvent Y R P → Carried τ.Dom v X R S) : Receipt σ τ v X Y R P T V K L d := by
  refine ⟨h.limited,?_⟩
  intro hd paid
  obtain ⟨out,hr⟩ := h.track hd (hp paid)
  refine ⟨out,?_⟩
  rcases hr with he | ⟨ed,⟨i,hi,ne⟩,hw,hl,hr⟩
  · exact .inl ((hc paid).trans he (fun _ e => e) (List.Subset.refl _))
  exact .inr ⟨ed,⟨i,sub hi,ne⟩,hw,hl,fun _ _ _ a b c e f g k =>
    hc paid a b c e (hr a b c e f g k)⟩

/-! ## A restriction with control at exact cost -/

/-- Only steps with an exact final price on a clean chart need a
bound on the number of exceptional sign classes. -/
structure Measured (σ τ : State145) (v : Values) (X Y : List Nat) (R : Rows) (P T Z : List Nat)
    (S : Rows) (Q : List Nat) (α : Int) (d : Nat) : Prop
    extends Step σ τ v X Y R P T Z S Q α where
  bound : bill σ τ = cost X Y R P + α - cost T Z S Q → aux145 τ = 0 →
    Receipt σ τ v X Y R P T Z S Q d

namespace Measured
variable (h : Measured σ τ v X Y R P T Z S Q α d)

theorem refl (hl : Lin X Y R P) (hv : Holds σ.Dom v R) (hi : Inst11 σ) :
    Measured σ σ v X Y R P X Y R P 0 d :=
  ⟨Step.refl hl hv hi,fun _ _ => .ordinary (.refl hi) id RowTest.refl.colors⟩

include h

theorem mono (he : α ≤ β) (hd : α = β → d ≤ e) :
    Measured σ τ v X Y R P T Z S Q β e := by
  refine ⟨h.toStep.mono he,fun eq hc => ?_⟩
  have := h.toll.price
  exact (h.bound (by omega) hc).mono (hd (by omega))

theorem trans (k : Measured τ ρ v T Z S Q U V K L β e)
    (ok : d = 0 ∨ Y = Z ∨ 1 ≤ e) :
    Measured σ ρ v X Y R P U V K L (α+β) (d+e) := by
  refine ⟨h.toStep.trans k.toStep,fun eq hc => ?_⟩
  have := h.toll.price
  have := k.toll.price
  have a : bill σ τ = cost X Y R P + α - cost T Z S Q := by unfold bill at *;omega
  have b : bill τ ρ = cost T Z S Q + β - cost U V K L := by unfold bill at *;omega
  have clean := ((k.toll.trail.weaken (fun _ : True => b)).clean h.sub.inst hc).1
  exact (h.bound a clean).trans (k.bound b hc) h.sub k.sub k.toll.trail.subset
    h.move.inputs h.move.names ok

end Measured

end KnuthNet
