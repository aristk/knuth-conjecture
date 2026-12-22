import KnuthConjecture.Network.SharedInput

set_option autoImplicit false

/-! # Bypassing a gate also removes its private partner -/

namespace KnuthNet

open KnuthMatrix

variable {U : List Nat} {G : Program} {o i j : Nat} {g : Box} {D : Domain} {v : Values}

theorem Chain.cut_gate (h : Chain U G o) (hg : g ∈ G) :
    Chain (g.dst :: U) (G.erase g) o := by
  induction G generalizing U with
  | nil => contradiction
  | cons t G ih =>
    by_cases e : t = g
    · subst t
      rw [List.erase_cons_head]
      exact h.2.2.2
    have mem := (List.mem_cons.mp hg).resolve_left (Ne.symm e)
    have ne : t.dst ≠ g.dst := fun eq => h.2.2.2.sep List.mem_cons_self (mem_ids.mpr ⟨_,mem,eq.symm⟩)
    have hh := ih h.2.2.2 mem
    rw [List.erase_cons_tail (by simpa using e)]
    have ep : (g.dst :: t.dst :: U).Perm (t.dst :: g.dst :: U) := .swap _ _ _
    exact ⟨List.mem_cons_of_mem _ h.1,List.mem_cons_of_mem _ h.2.1,by simp [ne,h.2.2.1],
      hh.change (fun _ _ => ep.mem_iff.mp) (fun _ e => hh.sep (ep.mem_iff.mpr e))⟩

theorem Chain.pass_lone (h : Chain U G o) (hs : Sound D v G) (hg : g ∈ G)
    (hi : i ∈ U) (same : Same D (wire v g.dst) (wire v i))
    (hj : j ∈ ids G) (rj : g.reads j) (one : (refs G o).count j ≤ 1) :
    ∃ H r, Chain U H r ∧ Sound D v H ∧ Same D (wire v o) (wire v r) ∧
      H.length + 2 ≤ G.length := by
  have pm := List.perm_cons_erase hg
  have cut := h.cut_gate hg
  obtain ⟨J,sub,l,ch⟩ := cut.dead (by
    intro live
    have mem : j ∈ ids (G.erase g) := by
      have mj := (pm.map Box.dst).mem_iff.mp hj
      exact (List.mem_cons.mp mj).resolve_left (fun e => h.no_self hg (e ▸ rj))
    obtain ⟨t,mt,eq⟩ := mem_ids.mp mem
    have used := List.count_pos_iff.mpr (eq ▸ live _ mt : j ∈ refs (G.erase g) o)
    rw [(refs_perm pm o).count_eq,refs,List.count_cons,List.count_cons] at one
    rcases rj with rfl|rfl <;> simp at one <;> omega)
  have old : Sound D v J := fun _ h => hs _ (List.erase_subset (sub.subset h))
  obtain ⟨H,r,c,s,ans,len⟩ := ch.redirect_input old List.mem_cons_self (V := U)
    (by intro t; simp; constructor
        · intro ht; exact ⟨.inr ht,fun e => h.sep ht (mem_ids.mpr ⟨_,hg,e.symm⟩)⟩
        rintro ⟨hn,ne⟩;exact hn.resolve_left ne) hi same
  have := pm.length_eq
  rw [List.length_cons] at this
  exact ⟨H,r,c,s,ans,by omega⟩

#print axioms Chain.pass_lone

end KnuthNet
