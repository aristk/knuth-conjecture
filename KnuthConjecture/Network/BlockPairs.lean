import KnuthConjecture.Network.TwoGroups

set_option autoImplicit false

/-! # Choosing a data position or a pair without changing the controls -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

variable {α β : Type} {D : Domain} {s : Sig} {v : Values} {U T : List Nat}
    {L R : List (α → Bool)} {u w a b f : α → Bool} {i j : Nat}

theorem TwoGroups.single (h : TwoGroups f u w (a :: L))
    (m : Model D s v U f (u :: w :: a :: L)) (hi : m.label i ∈ a :: L) :
    ∃ r : Model D s v U f (u :: w :: a :: L), r.label i = a ∧
      ∀ j, m.label j = u → r.label j = u := by
  classical
  have pm := List.perm_cons_erase hi
  obtain ⟨t,e,k,p,same⟩ := h u w .rfl _ pm
  have pp := pm.map (fun x => x ∘ t)
  rw [show List.map _ _ = _ from p] at pp
  exact ⟨m.recode t (by
    rw [pull,List.map_cons,List.map_cons,e,k]
    exact (pp.symm.cons w).cons u) same,(List.cons.inj p).1,
    fun j hj => show m.label j ∘ t = _ by rw [hj,e]⟩

theorem Model.injective (m : Model D s v U f L) (nd : L.Nodup)
    (hi : i ∈ U) (hj : j ∈ U) (e : m.label i = m.label j) : i = j := by
  apply Classical.byContradiction
  intro ne
  have p := m.perm.trans ((pair_perm hi hj ne).map _)
  have no := (List.nodup_cons.mp (p.nodup_iff.mp nd)).1
  exact no (List.mem_cons.mpr (.inl e))

theorem TwoGroups.choose (h : TwoGroups f u w (a :: b :: L))
    (m : Model D s v U f (u :: w :: a :: b :: L))
    (hi : m.label i ∈ a :: b :: L) (hj : m.label j ∈ a :: b :: L)
    (ne : m.label i ≠ m.label j) :
    ∃ r : Model D s v U f (u :: w :: a :: b :: L), r.label i = a ∧ r.label j = b := by
  classical
  have pm := (List.perm_cons_erase hi).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr hj)).cons _)
  obtain ⟨t,e,k,p,same⟩ := h u w .rfl _ pm
  have pp := pm.map (fun x => x ∘ t)
  rw [show List.map _ _ = _ from p] at pp
  exact ⟨m.recode t (by
    rw [pull,List.map_cons,List.map_cons,e,k]
    exact (pp.symm.cons w).cons u) same,(List.cons.inj p).1,(List.cons.inj (List.cons.inj p).2).1⟩

theorem TwoGroups.one_control (h : TwoGroups f u w L)
    (m : Model D s v U f (u :: w :: L)) (hi : m.label i = u ∨ m.label i = w) :
    ∃ r : Model D s v U f (u :: w :: L), r.label i = u := by
  rcases hi with e|e
  · exact ⟨m,e⟩
  obtain ⟨t,x,y,p,same⟩ := h w u (.swap _ _ _) L .rfl
  have perm : (u :: w :: L).Perm (pull t (u :: w :: L)) := by
    change (u :: w :: L).Perm (u ∘ t :: w ∘ t :: pull t L)
    rw [x,y,p]
    exact .swap _ _ _
  exact ⟨m.recode t perm same,show m.label i ∘ t = u by rw [e,x]⟩

end KnuthNet.Restriction
