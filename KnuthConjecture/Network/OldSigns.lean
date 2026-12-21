import KnuthConjecture.Network.Exposure

set_option autoImplicit false

/-! # Single surviving signs and motions supported on a triple -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

def SingleSign (σ τ : State145) (i : Nat) : Prop :=
  ∀ l ∈ σ.Re, Same τ.Dom (coord l) (coord i) → l = i

def Singles (σ τ : State145) (B : List Nat) : Prop := ∀ i ∈ B, SingleSign σ τ i

def SupportedOn (τ : State145) (B : List Nat) (z : Bits) : Prop :=
  Shift τ z ∧ ∀ l ∈ τ.Re, l ∉ B → z l = false

def Unblocked (σ τ : State145) (n : Net) (f : Wiring) (B : List Nat) : Prop :=
  ∀ z, SupportedOn τ B z → ClearAt σ τ n f z

theorem Same.shift_eq (he : Same τ.Dom (coord i) (coord j)) (hz : Shift τ z) : z i = z j := by
  simpa [coord,xorDir] using he.diff (base τ) (dom_translate (base τ) hz)

theorem _root_.KnuthChart.Shift.coherent (hz : Shift τ z) (σ : State145) : Coherent σ τ z :=
  fun _ _ _ _ he => he.shift_eq hz

theorem sign_or_fixed (hs : Sub σ τ) (hi : Inst37 σ) (ht : Inst37 τ)
    (hp : p ∈ σ.Re) :
    Fixed τ.Dom (coord p) ∨ ∃ l ∈ τ.Re, Same τ.Dom (coord p) (coord l) := by
  have ha : Atom σ (coord p) := atom_iff.mpr (.inr ⟨_,hi.normal.realSub _ hp,.refl _ _⟩)
  rcases atom_iff.mp (hs.atoms _ ha) with hf | ⟨j,hj,e⟩
  · exact .inl hf
  exact .inr ⟨j,real_of_mem ht hj,e⟩

theorem reflect_motion (hi : Inst37 σ) (ht : Inst37 τ) (hs : Sub σ τ)
    (he : SingleSign σ τ i) (hu : SingleSign σ τ u)
    (hx : Motion τ (fun _ => false) i u x) : Motion σ (fun _ => false) i u x := by
  refine ⟨hx.shift.lift hs.dom,rfl,hx.first,hx.second,?_⟩
  intro l hl li lu
  rcases sign_or_fixed hs hi ht hl with hf | ⟨v,hv,eq⟩
  · exact hx.shift.still hf
  rw [eq.shift_eq hx.shift]
  exact hx.rest _ hv (fun e => li (he _ hl (e ▸ eq))) (fun e => lu (hu _ hl (e ▸ eq)))

theorem _root_.KnuthChart.Direct.left_motion (h : Direct τ u i j) :
    ∃ z, Motion τ (fun _ => false) i u z ∧ SupportedOn τ [u,i,j] z := by
  obtain ⟨z,hz⟩ := h.mobile.left
  exact ⟨_,hz,hz.shift,fun l hl he => hz.rest _ hl
    (fun e => he (by simp [e])) (fun e => he (by simp [e]))⟩

theorem _root_.KnuthChart.Direct.clear (h : Direct τ u i j) (hz : Shift τ z) :
    ∃ w, Shift τ w ∧ (∀ l ∈ [u,i,j], w l = false) ∧ ∀ l ∈ τ.Re, l ∉ [u,i,j] → w l = z l := by
  obtain ⟨x,hx,hx'⟩ := h.left_motion
  obtain ⟨y,hy,hy'⟩ := h.swap.left_motion
  have ne := h.mobile.distinct
  have eq := h.rel.pair.dir (coordinateEvaluation_boolLinear _) hz
  change xor (z i) (z j) = z u at eq
  refine ⟨_,(hz.add (toggle_shift hx.shift (z i))).add (toggle_shift hy.shift (z j)),?_,?_⟩
  · intro l hl
    simp at hl
    rcases hl with rfl | rfl | rfl <;>
      simp [xorDir,toggleBit,hx.first,hy.first,hx.second,hy.second,
        hx.rest _ h.rel.pair.right ne.2.2.symm ne.2.1,hy.rest _ h.rel.pair.left ne.2.2 ne.1,← eq] <;> cases z i <;> cases z j <;> decide
  intro l hl hn
  simp [xorDir,toggleBit,hx'.2 _ hl hn,hy'.2 _ hl (by simp at hn ⊢;grind)]

theorem independent_of_shifts {D : Domain} (hi : Inst37 σ) (ht : Inst37 τ) (hs : Sub σ τ)
    (old : τ.Re ⊆ σ.Re) (hp : p ∈ τ.Re) (hu : SingleSign σ τ p)
    (hz : ∀ z, D z → Shift τ z)
    (ha : ∃ z, D z ∧ z p = true)
    (sep : ∀ l ∈ τ.Re, l ≠ p → ∃ z, D z ∧ z p ≠ z l) :
    IndependentSign σ D p := by
  refine ⟨old hp,ha,?_⟩
  intro l hl ne
  rcases sign_or_fixed hs hi ht hl with hf | ⟨j,hj,he⟩
  · obtain ⟨z,hz',ho⟩ := ha
    exact ⟨_,hz',by simp [(hz _ hz').still hf,ho]⟩
  obtain ⟨z,hz',hn⟩ := sep _ hj (fun e => ne (hu _ hl (e ▸ he)))
  exact ⟨_,hz',by rw [he.shift_eq (hz _ hz')];exact hn⟩

end KnuthNet
