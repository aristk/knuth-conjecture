import KnuthConjecture.Network.Frozen

set_option autoImplicit false

/-! # Replaying the linear restriction on a translate -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {F : Int} {W : List Nat} {w : Values} {D : Domain} {s : Sig}

/-- The output seen on a translate of the final chart. -/
def translated (σ : State145) (z : Bits) : Sig :=
  fun x => target σ (xorDir x z)

/-- The linear restriction can be replayed after translation.
The form t is zero in the absence of a blocked AND. -/
structure Slides (σ τ : State145) (t : Sig) (F : Int) : Prop where
  replay : ∀ z, Shift σ z → t z = false → ¬Fixed τ.Dom (translated σ z) →
    ∃ m, Runs τ.Dom (translated σ z) m ∧ Atoms τ m.v m.X ∧
      Separating τ m.v m.X ∧ (m.price : Int) + 6 + F ≤ phi11 τ

structure Family (σ τ : State145) (t : Sig) (F : Int) : Prop extends Slides σ τ t F where
  inst : Inst37 σ
  below : Below RankClaims σ
  trail : X11.Trail (F = 0) σ τ
  rank : τ.Fp.length < σ.Fp.length
  residual : Residual τ F
  budget : 4 * drop σ τ ≤ bill σ τ + 2 * F
  linear : BoolLinearForm t

theorem Routes.congr (hp : ∀ i ∈ P, Same D (wire v i) (wire w i)) :
    Routes D v w P P :=
  ⟨some,List.filterMap_some.symm,hp⟩

theorem Move.congr (h : Move D v X Y R P T Z S Q) (hp : P ⊆ X ++ Y)
    (he : ∀ i ∈ X ++ Y, Same D (wire w i) (wire v i)) :
    Move D w X Y R P T Z S Q := by
  have keep (i) (hi : i ∈ T ++ Z) : Same D (wire w i) (wire v i) := by
    apply he
    exact List.mem_append.mpr ((List.mem_append.mp hi).imp (h.inputs i) (h.names i))
  refine ⟨h.lin,h.holds.congr (fun _ e => keep _ (h.lin.rows _ e)),h.inputs,h.names,?_⟩
  exact ((Routes.congr (fun _ e => he _ (hp e))).trans h.route).trans
    (Routes.congr (fun _ e => (keep _ (h.lin.ports _ e)).symm))

theorem Affine.translate (h : Affine σ.Dom s) (hz : Shift σ z)
    (hd : ∀ x, D x → σ.Dom x) : Same D (fun x => s (xorDir x z)) s := by
  obtain ⟨l,hl,he⟩ := h
  obtain ⟨b,hb⟩ := he.phase
  refine Same.of_phase (b := l z) fun x hx => ?_
  rw [hb _ (dom_translate (hd _ hx) hz),hl.map_xor,hb _ (hd _ hx)]
  simp [Bool.xor_comm,Bool.xor_left_comm]

theorem Fit.sample (h : Fit σ n) (hz : Shift σ z) (hs : Sub σ τ) :
    let m := {n with v := fun x => n.v (xorDir x z)}
    Runs τ.Dom (translated σ z) m ∧ Atoms τ m.v n.X ∧
      (∀ i ∈ n.U, Same τ.Dom (m.port i) (n.port i)) := by
  intro m
  have he (i) (hi : i ∈ n.U) : Same τ.Dom (m.port i) (n.port i) :=
    (h.atoms.affine h.run.lin h.run.holds i hi).translate hz hs.dom
  exact ⟨h.run.sample (fun x => xorDir x z) (fun x hx => dom_translate (hs.dom _ hx) hz)
    (fun _ _ => rfl),fun i hi => (he i (List.mem_append_left _ hi)).atom
      (hs.atoms _ (h.atoms i hi)),he⟩

theorem Separating.congr (h : Separating τ v T)
    (he : ∀ i ∈ T, Same τ.Dom (wire w i) (wire v i)) : Separating τ w T :=
  fun _ hx _ hy e => h _ hx _ hy fun i hi => (he i hi).symm.agree hx hy (e i hi)

theorem MainCase.slides (h : MainCase σ n a) (hs : Sub σ τ)
    (hm : Move τ.Dom n.v n.X n.Y n.R n.P T Z S Q) :
    Slides σ τ t (margin σ τ n T Z S Q) := by
  constructor
  intro z hz _ hv
  obtain ⟨run,ha,he⟩ := h.fit.sample hz hs
  have lift := hm.congr (fun _ e => h.fit.run.lin.ports _ e) he
  obtain ⟨m,f,re,hx,hc⟩ := run.move ⟨h.basic.normal,h.basic.used,h.basic.live⟩ hv lift
  refine ⟨m,re.run,?_,?_,?_⟩
  · rw [re.val,hx]
    exact ha.subset hm.inputs
  · rw [re.val,hx]
    exact (hm.determines (h.port_span.sub hs.dom)).congr (fun _ e =>
      he _ (List.mem_append_left _ (hm.inputs _ e)))
  have := h.price
  change m.price + _ + n.linearCost ≤ n.price + _ at hc
  unfold margin bill
  omega

end KnuthNet
