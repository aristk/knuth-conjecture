import KnuthConjecture.Network.DirectSlice

set_option autoImplicit false

/-! # The task outside a direct triangle -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ τ ρ : State145} {W : List Nat} {u i j : Nat} {x z : Bits} {b : Bool}

structure Exterior (σ ρ : State145) (W : List Nat) (u i j : Nat) (b : Bool) : Prop where
  clean : Inst37 ρ
  real : ρ.Re = W
  rank : ρ.Fp.length + 2 = σ.Fp.length
  price : phi11 ρ = phi11 σ - 6
  view : View σ ρ W
  dom : ∀ x, ρ.Dom x ↔ σ.Dom x ∧ signBit σ x i = b ∧
    signBit σ x j = !triple σ u i j
  constant : bias ρ % 3 = (bias σ - signZ (triple σ u i j)) % 3
  answer : ∀ x, ρ.Dom x → target ρ x = target σ x

theorem Slice.exterior (h : Slice σ τ W u i j b)
    (hi : Inst37 σ) (hp : 16 < phi11 σ) (hr : Relates σ [u,i,j])
    (hw : σ.Re.Perm (u :: i :: j :: W)) : ∃ ρ, Exterior σ ρ W u i j b := by
  let d := triple σ u i j
  obtain ⟨z,hz⟩ := h.solo
  have ht := h.price
  obtain ⟨ρ,hρ,real,rank,price,view,dom,bias'⟩ := hz.drop h.clean (by omega)
    (List.Perm.of_eq h.real) d (bias σ - signZ d)
  have he := h.view.trans view
  have hd (x) : ρ.Dom x ↔ σ.Dom x ∧ signBit σ x i = b ∧ signBit σ x j = !d := by
    rw [dom,h.dom,and_assoc]
    have eq : signBit τ x j = !signBit σ x j := by
      simp only [signBit,xorDir,h.reversed,Bool.not_xor]
    have neg (b c : Bool) : (!b) = c ↔ b = !c := Bool.not_eq_eq_eq_not
    rw [eq,neg]
  refine ⟨ρ,hρ,real,by have := h.rank; omega,by omega,he,hd,bias',?_⟩
  intro x hx
  obtain ⟨hx',_,hj⟩ := (hd _).mp hx
  have rest (t) (ht : t ∈ W) : term ρ x t = term σ x t := by
    simp [term,signBit,xorDir,he.signs t ht]
  apply Bool.eq_iff_iff.mpr
  rw [target_iff (inst11_of_inst37 hρ),real,List.map_congr_left rest,hr.formula hi hw hx']
  unfold term
  rw [hj]
  unfold d at *
  split <;> cases eq : triple σ u i j <;> simp [eq,signZ] at bias' ⊢ <;> omega

theorem Exterior.inside (h : Exterior σ ρ W u i j b)
    (hs : Slice σ τ W u i j b) (hx : ρ.Dom x) : τ.Dom x :=
  (hs.dom _).mpr ⟨h.view.sub _ hx,((h.dom _).mp hx).2.1⟩

theorem Exterior.varies (h : Exterior σ ρ W u i j b)
    (hs : Slice σ τ W u i j b) (hp : 6 < phi11 σ) :
    ¬Fixed τ.Dom (target σ) := by
  rintro ⟨b,hb⟩
  apply nonconstant h.clean (by have := h.price; omega)
  exact ⟨b,fun _ hx => (h.answer _ hx).trans (hb _ (h.inside hs hx))⟩

theorem Slice.fictitious (h : Slice σ τ W u i j (!triple σ u i j))
    (hi : Inst37 σ) (hr : Relates σ [u,i,j]) (hw : σ.Re.Perm (u :: i :: j :: W))
    (hz : Solo τ j z) (hx : τ.Dom x) : target σ x = target σ (xorDir x z) := by
  obtain ⟨hx,ha⟩ := (h.dom _).mp hx
  have hy := dom_translate ((h.dom _).mpr ⟨hx,ha⟩) hz.shift
  obtain ⟨hy,hb⟩ := (h.dom _).mp hy
  have hn := List.nodup_cons.mp (h.real ▸ h.clean.normal.Renodup : (j :: W).Nodup)
  have he (t) (ht : t ∈ W) : term σ (xorDir x z) t = term σ x t := by
    have := hz.rest _ (h.view.new ht) (fun e => hn.1 (e ▸ ht))
    simp [term,signBit,xorDir,this]
  apply Bool.eq_iff_iff.mpr
  rw [hr.formula hi hw hx,hr.formula hi hw hy,List.map_congr_left he,ha,hb]
  simp

#print axioms Slice.exterior
#print axioms Slice.fictitious

end KnuthChart
