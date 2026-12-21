import KnuthConjecture.Network.SignBasis

set_option autoImplicit false

/-! # The unread signs in a read basis -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {B : List Nat} {u : Nat}

theorem FreeOn.unit (h : FreeOn σ B) (i : Nat) :
    ∃ z, Shift σ z ∧ ∀ j ∈ B, z j = unitDir i j := by
  obtain ⟨x, hx, hx'⟩ := h (fun _ => false)
  obtain ⟨y, hy, hy'⟩ := h (unitDir i)
  exact ⟨_, difference_direction hx hy, fun j hj => by
    simp [xorDir, hx' _ hj, hy' _ hj]⟩

/-- Determine the expansion of a linear form by changing each basis
    bit separately, then check it on an arbitrary translation. -/
theorem FreeOn.linear (h : FreeOn σ B) (hn : B.Nodup)
    (hz : ∀ z, Shift σ z → (∀ j ∈ B, z j = false) → z = fun _ => false)
    {l : Sig} (hl' : BoolLinearForm l) :
    ∃ L, L.Nodup ∧ (∀ i ∈ L, i ∈ B) ∧ ∀ z, Shift σ z → l z = parityOver L z := by
  let v (i) := Classical.choose (h.unit i)
  have hv (i) : Shift σ (v i) ∧ ∀ j ∈ B, v i j = unitDir i j :=
    Classical.choose_spec (h.unit i)
  let L := B.filter (fun i => l (v i))
  have hl : L.Nodup := hn.filter _
  have sub (i) (hi : i ∈ L) := (List.mem_filter.mp hi).1
  have key (i) (hi : i ∈ B) : l (v i) = parityOver L (v i) := by
    rw [par_congr (fun j hj => (hv i).2 j (sub j hj)), count_unit]
    cases h : l (v i)
    · have hnot : i ∉ L := fun e => Bool.false_ne_true (h.symm.trans (List.mem_filter.mp e).2)
      rw [List.count_eq_zero.mpr hnot]
      rfl
    rw [count_once hl (List.mem_filter.mpr ⟨hi, h⟩)]
    rfl
  have all (C : List Nat) (hc : C.Nodup) (hs : ∀ i ∈ C, i ∈ B)
      (z : Bits) (hd : Shift σ z) (hf : ∀ i ∈ B, i ∉ C → z i = false) :
      l z = parityOver L z := by
    induction C generalizing z with
    | nil =>
      rw [hz z hd (fun i hi => hf i hi (by simp)), hl'.zero, parityOver_zero]
    | cons i C ih =>
      obtain ⟨hi, hc⟩ := List.nodup_cons.mp hc
      have ht (j) (hj : j ∈ C) := hs j (List.mem_cons_of_mem _ hj)
      have hi' := hs i List.mem_cons_self
      cases eq : z i
      · apply ih hc ht z hd
        intro j hj he
        by_cases e : j = i
        · exact e.symm ▸ eq
        exact hf j hj (by simp [e, he])
      have hh := ih hc ht _ (hd.add (hv i).1) (by
        intro j hj he
        by_cases e : j = i
        · simp [e, xorDir, eq, (hv i).2 i hi', unitDir_self]
        simp [xorDir, hf j hj (by simp [e, he]), (hv i).2 j hj, unitDir, e])
      rw [hl'.map_xor] at hh
      unfold xorDir at hh
      rw [parityOver_xor, key i hi'] at hh
      simpa using congrArg (fun t => xor t (parityOver L (v i))) hh
  exact ⟨L,hl,sub,fun z hd => all B hn (fun _ hm => hm) z hd (fun _ hm he => (he hm).elim)⟩

theorem FreeOn.expansion (h : FreeOn σ B) (hn : B.Nodup)
    (hs : ∀ i ∈ B, i ∈ σ.Re)
    (hz : ∀ z, Shift σ z → (∀ j ∈ B, z j = false) → z = fun _ => false)
    (hu : u ∈ σ.Re) (he : u ∉ B) :
    ∃ L, Relates σ (u :: L) ∧ ∀ i ∈ L, i ∈ B := by
  obtain ⟨L,hl,sub,all⟩ := h.linear hn hz (coordinateEvaluation_boolLinear u)
  refine ⟨L, ⟨List.nodup_cons.mpr ⟨fun h => he (sub _ h), hl⟩, ?_, ?_⟩, sub⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hu
    exact hs j (sub _ hj)
  intro p hp
  change xor (σ.dir p u) (parityOver L (σ.dir p)) = false
  rw [show σ.dir p u = parityOver L (σ.dir p) from all _ (generator σ hp), Bool.xor_self]

#print axioms FreeOn.expansion

end KnuthChart
