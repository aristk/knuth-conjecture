import KnuthConjecture.Network.SevenBasis

set_option autoImplicit false

/-! # No proper subset of the basis can give a period -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {σ : State145} {B A C : List Nat} {u v : Nat} {x : Bits}

theorem coord_list (nd : B.Nodup) : (B.map coord).Nodup := by
  refine List.Pairwise.map coord (fun i j ne e => ?_) nd
  have eq := congrFun e (fun x => decide (x = i))
  simp [coord] at eq
  exact ne eq.symm

theorem Basis.moves (b : Basis σ B u v A C) (hi : Inst37 σ)
    (l : B.length = 5) (d : σ.Fp.length = 5) :
    Moves (answer (bias σ) B (productOn σ u A) (productOn σ v C)) (B.map coord) := by
  classical
  intro T R pm lo upper
  have tl := pm.length_eq
  rw [List.length_map,List.length_append,l] at tl
  have dis := (List.nodup_append.mp (pm.nodup_iff.mp (coord_list (b.nd hi)))).2.2
  obtain ⟨t,ht,eq⟩ := b.free (fun i => xor (σ.x0 i) (decide (coord i ∈ T)))
  let z := xorDir σ.x0 t
  have shift : Shift σ z := difference_direction (base σ) ht
  have rule (i) (m : i ∈ B) : z i = true ↔ coord i ∈ T := by simp [z,xorDir,eq i m]
  have first (g) (hg : g ∈ T) : g z = true := by
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp (pm.mem_iff.mpr (List.mem_append_left _ hg))
    exact (rule i m).mpr hg
  have last (g) (hg : g ∈ R) : g z = false := by
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp (pm.mem_iff.mpr (List.mem_append_right _ hg))
    exact Bool.eq_false_iff.mpr (fun e => dis _ ((rule i m).mp e) _ hg rfl)
  have nonzero : z ≠ fun _ => false := by
    obtain ⟨g,hg⟩ := T.exists_mem_of_ne_nil (by intro h; simp [h] at lo)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (pm.mem_iff.mpr (List.mem_append_left _ hg))
    intro zero
    have := first _ hg
    simp [zero,coord] at this
  have change : ∃ x, σ.Dom x ∧ target σ x ≠ target σ (xorDir x z) := by
    apply Classical.byContradiction
    intro no
    have len := b.names.length_eq
    simp only [List.length_cons] at len
    have all := (period_all hi (by omega) shift nonzero
      (fun x hx => Classical.byContradiction fun ne => no ⟨x,hx,ne⟩)).2
    obtain ⟨g,hg⟩ := R.exists_mem_of_ne_nil (by intro h;simp [h] at tl;omega)
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp (pm.mem_iff.mpr (List.mem_append_right _ hg))
    have on := all i (hi.normal.realSub _ (b.names.mem_iff.mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))))
    exact Bool.false_ne_true ((last _ hg).symm.trans on)
  obtain ⟨x,hx,change⟩ := change
  refine ⟨signBit σ x,signBit σ (xorDir x z),?_,?_,?_⟩
  · intro g hg
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp (pm.mem_iff.mpr (List.mem_append_left _ hg))
    simp [coord,signBit,xorDir,show z i = true from first _ hg]
  · intro g hg
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp (pm.mem_iff.mpr (List.mem_append_right _ hg))
    simp [coord,signBit,xorDir,show z i = false from last _ hg]
  have val (y) (hy : σ.Dom y) := b.evaluate (inst11_of_inst37 hi) hy
    (t := signBit σ y) (fun _ _ => rfl)
  rwa [← val _ hx,← val _ (dom_translate hx shift)]

#print axioms Basis.moves

end KnuthNet.Seven
