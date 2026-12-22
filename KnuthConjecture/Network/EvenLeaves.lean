import KnuthConjecture.Network.EvenAnchors

set_option autoImplicit false

/-! # A single blocking constraint also costs too much -/

namespace KnuthNet.Agreement

open KnuthMatrix

variable {C T : List Rule} {r s : Rule} {U V : List Nat} {f : Sig}
    {i j a b c : Nat} {p q : Bool} {z : Bits}

/-- Each unused result can be deleted together with three positions,
    and fixing the specified constraint still forces all variables.
    Each remaining variable must occur at least once. -/
theorem Pin.capacity (pin : Pin C U r p) (m : r ∈ C) (w : Web C U)
    (L : List Nat) (nd : L.Nodup)
    (leaf : ∀ i ∈ L, uses C i = 1 ∧ ∃ t ∈ C, t ≠ r ∧ out t = i) :
    U.length + 2 * L.length ≤ 3 * C.length := by
  induction L generalizing C U with
  | nil =>
    have := nodup_length_le145 _ _ w.nd (pin.live m)
    simpa [w.length] using this
  | cons i L ih =>
    obtain ⟨k,s,n,ne,rfl⟩ := leaf i List.mem_cons_self
    have d := w.drop (unique k n (w.output n)).2
    have a := (List.nodup_cons.mp nd).1
    have rem := pin.drop m w n k (Ne.symm ne)
    have l := ih rem ((List.mem_erase_of_ne (Ne.symm ne)).mpr m) d
      (List.nodup_cons.mp nd).2 (by
        intro j hj
        obtain ⟨u,t,mt,nt,rfl⟩ := leaf _ (List.mem_cons_of_mem _ hj)
        have ts : t ≠ s := fun e => a (e ▸ hj)
        have mem := (List.mem_erase_of_ne ts).mpr mt
        have pos : 0 < uses (C.erase s) (out t) :=
          List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨_,mem,d.output mem⟩)
        rw [visits n] at u
        exact ⟨by omega,t,mem,nt,rfl⟩)
    rw [List.length_erase_of_mem (w.args n (w.output n)),List.length_erase_of_mem n] at l
    have := List.length_pos_of_mem n
    rw [List.length_cons]
    omega

theorem Mark.impossible (t : Mark C r p) (h : Core C U f) : False := by
  have bound := t.branch h
  have mark := t
  have pin := t.pin h
  obtain ⟨m,a,b,c,d,low⟩ := t
  let L := (leaves C U).erase a |>.erase b
  have nd : L.Nodup := (h.degree.2.erase a).erase b
  have len : 3 ≤ L.length := by
    have := h.degree.1
    have step (M : List Nat) (i) : M.length ≤ (M.erase i).length + 1 := by
      by_cases e : i ∈ M
      · rw [List.length_erase_of_mem e]; omega
      simp [List.erase_of_not_mem e]
    have := step (leaves C U) a
    have := step ((leaves C U).erase a) b
    unfold L
    omega
  have cap := pin.capacity m h.web L nd (by
    intro i hi
    have mi := List.erase_subset (List.erase_subset hi)
    obtain ⟨hm,e⟩ := List.mem_filter.mp (show i ∈ leaves C U from mi)
    have u : uses C i = 1 := eq_of_beq e
    obtain ⟨s,n,hit⟩ := List.mem_flatMap.mp (h.live hm)
    have ne : s ≠ r := by
      rintro rfl
      rcases d.mem.mp hit with rfl|rfl|rfl
      · exact h.degree.2.not_mem_erase (List.erase_subset hi)
      · exact (h.degree.2.erase _).not_mem_erase hi
      rw [d.out] at bound
      omega
    refine ⟨u,s,n,ne,?_⟩
    apply Classical.byContradiction
    intro v
    obtain ⟨x,y,q,w⟩ := h.web.role n hit (Ne.symm v)
    exact ne (mark.alone h n u w))
  have small := h.short
  rw [h.web.length] at small
  have := h.five
  omega

theorem Core.results (h : Core C U f) (hi : i ∈ leaves C U) :
    ∃ r ∈ C, out r = i := by
  obtain ⟨m,k⟩ := List.mem_filter.mp hi
  obtain ⟨r,mr,hit⟩ := List.mem_flatMap.mp (h.live m)
  refine ⟨r,mr,?_⟩
  apply Classical.byContradiction
  intro ne
  obtain ⟨x,y,p,d⟩ := h.web.role mr hit (Ne.symm ne)
  exact Mark.impossible (p := p) (r := r) ⟨mr,i,x,y,d,eq_of_beq k⟩ h

theorem Core.all (h : Core C U f) : (leaves C U).Perm (C.map out) := by
  have sub : leaves C U ⊆ C.map out := fun _ hi => List.mem_map.mpr (h.results hi)
  apply perm_of_nodup_subset145 _ _ h.degree.2 sub
  rw [List.length_map]
  have := h.five
  have := h.degree.1
  omega

end KnuthNet.Agreement
