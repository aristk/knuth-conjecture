import KnuthConjecture.Network.CutTrail

set_option autoImplicit false

/-! # Free choices of the relative phases of projected names -/

namespace KnuthChart
open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {w y : Bits} {l : Signal11}

theorem Shift.origin (σ : State145) : Shift σ (fun _ => false) :=
  ⟨[],by funext i; simp [spanShift_nil_right37]⟩

theorem Shift.still (hz : Shift τ z) (hf : Fixed τ.Dom (coord i)) : z i = false := by
  have he := hf.eq (base τ) (dom_translate (base τ) hz)
  change τ.x0 i = xor (τ.x0 i) (z i) at he
  cases h : τ.x0 i <;> simpa [h] using he.symm

theorem varying_coord (h : Inst11 σ) (hi : i ∈ σ.S) : ¬Fixed σ.Dom (coord i) := by
  obtain ⟨p,hp,ho⟩ := h.nonzero i hi
  exact fun hf => Bool.false_ne_true ((Shift.still (generator σ hp) hf).symm.trans ho)

/-- A phase pattern respects the identifications made by a restriction. -/
def Projects (σ τ : State145) (w : Bits) : Prop :=
  ∀ i ∈ σ.S, (Fixed τ.Dom (coord i) ∧ w i = false) ∨
    ∃ j ∈ τ.S, Same τ.Dom (coord i) (coord j) ∧ w i = w j

theorem Projects.fixed (h : Projects σ τ w) (ht : Inst11 τ) (hi : i ∈ σ.S)
    (hf : Fixed τ.Dom (coord i)) : w i = false := by
  rcases h i hi with e | ⟨j,hj,he,_⟩
  · exact e.2
  exact (varying_coord ht hj (he.symm.fixed hf)).elim

theorem Projects.same (h : Projects σ τ w) (ht : Inst11 τ) (hi : i ∈ σ.S) (hj : j ∈ σ.S)
    (he : Same τ.Dom (coord i) (coord j)) : w i = w j := by
  rcases h i hi with ⟨hf,hw⟩ | ⟨c,hc,ec,ew⟩
  · exact hw.trans (h.fixed ht hj (he.symm.fixed hf)).symm
  rcases h j hj with ⟨hf,hw⟩ | ⟨d,hd,ed,ez⟩
  · exact (h.fixed ht hi (he.fixed hf)).trans hw.symm
  rw [ew,ez,((ec.symm.trans he).trans ed).name ht hc hd]

/-- Every assignment to the lost coordinates and to the relative
phases of the merged coordinates is induced by a translation. -/
def Phases (σ τ : State145) : Prop :=
  ∀ w : Bits, ∃ z, Shift σ z ∧ Projects σ τ (xorDir w z)

theorem Phases.trans (h : Phases σ τ) (k : Phases τ ρ) (hs : Sub σ τ) (ht : Sub τ ρ) :
    Phases σ ρ := by
  intro w
  obtain ⟨x,hx,he⟩ := h w
  obtain ⟨y,hy,hf⟩ := k (xorDir w x)
  refine ⟨_,hx.add (hy.lift hs.dom),?_⟩
  rw [show xorDir w (xorDir x y) = xorDir (xorDir w x) y by
    funext; simp [xorDir]]
  intro i hi
  rcases he i hi with ⟨fa,ea⟩ | ⟨j,hj,sj,ej⟩
  · exact .inl ⟨fa.restrict ht.dom,by rw [xorDir,ea,hy.still fa];rfl⟩
  have e : xorDir (xorDir w x) y i = xorDir (xorDir w x) y j := by
    change xor (xorDir w x i) (y i) = xor (xorDir w x j) (y j)
    rw [ej,sj.shift hy]
  have s := sj.restrict ht.dom
  rcases hf j hj with ⟨fb,eb⟩ | ⟨u,hu,su,eu⟩
  · exact .inl ⟨s.fixed fb,e.trans eb⟩
  exact .inr ⟨u,hu,s.trans su,e.trans eu⟩

theorem Phases.few (hi : Inst11 σ) (hs : Sub σ τ) (sub : τ.S ⊆ σ.S)
    (hlen : σ.S.length ≤ τ.S.length + 1) : Phases σ τ := by
  intro w
  by_cases e : σ.S ⊆ τ.S
  · exact ⟨_,Shift.origin σ,fun i he => .inr ⟨i,e he,.refl _ _,rfl⟩⟩
  obtain ⟨i,hi',he⟩ : ∃ i ∈ σ.S, i ∉ τ.S := by
    apply Classical.byContradiction
    intro hn
    exact e fun i hh => Classical.byContradiction fun ne => hn ⟨i,hh,ne⟩
  have perm : (i :: τ.S).Perm σ.S :=
    perm_of_nodup_subset145 _ _ (List.nodup_cons.mpr ⟨he,hs.inst.pre.Snodup⟩)
      (by intro j hj; rcases List.mem_cons.mp hj with rfl | hj; exact hi';exact sub hj)
      (by simpa)
  suffices ∃ z, Shift σ z ∧ ((Fixed τ.Dom (coord i) ∧ xorDir w z i = false) ∨
      ∃ j ∈ τ.S, Same τ.Dom (coord i) (coord j) ∧ xorDir w z i = xorDir w z j) by
    obtain ⟨z,hz,h⟩ := this
    refine ⟨z,hz,fun j hj => ?_⟩
    rcases List.mem_cons.mp (perm.mem_iff.mpr hj) with rfl | hj
    · exact h
    exact .inr ⟨j,hj,.refl _ _,rfl⟩
  have ha : Atom σ (coord i) := atom_iff.mpr (.inr ⟨i,hi',.refl _ _⟩)
  rcases atom_iff.mp (hs.atoms _ ha) with hf | ⟨j,hj,hs'⟩
  · obtain ⟨p,hp,ho⟩ := hi.nonzero i hi'
    cases hw : w i
    · exact ⟨_,Shift.origin σ,.inl ⟨hf,by simp [xorDir,hw]⟩⟩
    exact ⟨_,generator σ hp,.inl ⟨hf,by simp [xorDir,hw,ho]⟩⟩
  by_cases hw : w i = w j
  · exact ⟨_,Shift.origin σ,.inr ⟨j,hj,hs',by simp [xorDir,hw]⟩⟩
  obtain ⟨p,hp,ho⟩ := hi.distinct i hi' j (sub hj) (fun eq => he (eq ▸ hj))
  exact ⟨_,generator σ hp,.inr ⟨j,hj,hs',by
    simp [xorDir,Bool.eq_not_of_ne hw,Bool.eq_not_of_ne ho]⟩⟩

theorem phases_of_price (h : X11.Trail True σ τ) (hi : Inst11 σ) (he : aux145 τ = 0) :
    Phases σ τ := by
  induction h with
  | refl => exact fun _ => ⟨_,Shift.origin _,fun i e => .inr ⟨i,e,.refl _ _,rfl⟩⟩
  | @cut σ l p b hi hl hp ho hc =>
    have h := X11.Trail.cut hi hl hp ho hc
    have := (h.clean hi he).2
    have := cut_dim11 l hp b
    exact Phases.few hi (h.sub hi) h.subset (by omega)
  | trans h k ih ik =>
    have ht := h.sub hi
    exact (ih hi (k.clean ht.inst he).1).trans (ik ht.inst he) ht (k.sub ht.inst)

end KnuthChart
