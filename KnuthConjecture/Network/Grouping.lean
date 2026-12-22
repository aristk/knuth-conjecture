import KnuthConjecture.Network.FiveSection

set_option autoImplicit false

/-! # The surviving names, constants and extra members of merged groups -/

namespace KnuthChart
open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {W U : List Nat} {rep : Nat → Nat} {w : Bits} {l : Sig}

structure Grouping (σ τ : State145) (W U : List Nat) (rep : Nat → Nat) : Prop where
  old : Inst37 σ
  clean : Inst37 τ
  frozen : Frozen σ τ W
  perm : σ.Re.Perm ((τ.Re ++ W) ++ U)
  rep : ∀ i ∈ U, rep i ∈ τ.Re ∧ Same τ.Dom (coord i) (coord (rep i))

theorem Frozen.grouping (h : Frozen σ τ W) (hi : Inst37 σ) (ht : Inst37 τ)
    {P : Prop} (path : X11.Trail P σ τ) : ∃ U rep, Grouping σ τ W U rep := by
  classical
  have hs := path.sub (inst11_of_inst37 hi)
  have old : τ.Re ⊆ σ.Re := fun i e => real_of_mem hi (path.subset (ht.normal.realSub i e))
  have nd : (τ.Re ++ W).Nodup := List.nodup_append.mpr
    ⟨ht.normal.Renodup,h.nd,fun i he j hj eq =>
      h.absent hs.inst hj (ht.normal.realSub _ (eq ▸ he))⟩
  obtain ⟨U,hu⟩ := split_subset hi.normal.Renodup nd fun i e =>
    (List.mem_append.mp e).elim (fun k => old k) (fun k => h.sub k)
  have hd := (List.nodup_append.mp (hu.nodup_iff.mp hi.normal.Renodup)).2.2
  have exists_rep (i) (he : i ∈ U) :
      ∃ j ∈ τ.Re, Same τ.Dom (coord i) (coord j) := by
    have hm := hu.mem_iff.mpr (List.mem_append_right _ he)
    have ha : Atom σ (coord i) := atom_iff.mpr (.inr ⟨i,hi.normal.realSub i hm,.refl _ _⟩)
    rcases atom_iff.mp (hs.atoms _ ha) with hf | ⟨j,hj,hij⟩
    · exact (hd _ (List.mem_append_right _ ((h.mem _ hm).mpr hf)) i he rfl).elim
    exact ⟨j,real_of_mem ht hj,hij⟩
  let rep (i) := if he : i ∈ U then Classical.choose (exists_rep i he) else i
  exact ⟨U,rep,hi,ht,h,hu,fun i he => by
    simp only [rep,dite_eq_left he]
    exact Classical.choose_spec (exists_rep i he)⟩

namespace Grouping
variable (h : Grouping σ τ W U rep)
include h

theorem nd : U.Nodup :=
  (List.nodup_append.mp (h.perm.nodup_iff.mp h.old.normal.Renodup)).2.1

theorem old_name (hi : i ∈ τ.Re) : i ∈ σ.Re :=
  h.perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hi))

theorem extra (hi : i ∈ U) : i ∈ σ.Re ∧ i ∉ τ.Re ∧ i ∉ W := by
  have d := (List.nodup_append.mp (h.perm.nodup_iff.mp h.old.normal.Renodup)).2.2
  exact ⟨h.perm.mem_iff.mpr (List.mem_append_right _ hi),
    fun e => d _ (List.mem_append_left _ e) i hi rfl,
    fun e => d _ (List.mem_append_right _ e) i hi rfl⟩

theorem coherent : Coherent σ τ z ↔ ∀ i ∈ U, z i = z (rep i) := by
  constructor
  · intro hc i he
    exact hc i (h.old.normal.realSub _ (h.extra he).1) _
      (h.clean.normal.realSub _ (h.rep i he).1) (h.rep i he).2
  intro eq i hi j hj he
  have ht := inst11_of_inst37 h.clean
  rcases List.mem_append.mp (h.perm.mem_iff.mp (real_of_mem h.old hi)) with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rw [he.name ht (h.clean.normal.realSub _ hm) hj]
    exact (h.frozen.unfixed ht hj he hm).elim
  rw [eq i hm, ((h.rep i hm).2.symm.trans he).name ht
    (h.clean.normal.realSub _ (h.rep i hm).1) hj]

theorem determines (hz : Shift σ z) (hc : Coherent σ τ z)
    (hw : ∀ i ∈ W, z i = false) (hr : ∀ i ∈ τ.Re, z i = false) :
    z = fun _ => false := by
  apply hz.zero_of_real h.old
  intro i hi
  rcases List.mem_append.mp (h.perm.mem_iff.mp hi) with hm | hm
  · exact (List.mem_append.mp hm).elim (hr i) (hw i)
  exact (h.coherent.mp hc i hm).trans (hr _ (h.rep i hm).1)

end Grouping

end KnuthChart
