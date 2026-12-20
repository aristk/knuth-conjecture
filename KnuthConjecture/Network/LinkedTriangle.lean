import KnuthConjecture.Network.HiddenPorts

set_option autoImplicit false

/-! # The exterior signs of a linked triangle

On either light face all the surviving signs can be flipped together.
Lifting the two flips gives a shift fixing just one read and another
shift supported on the two reads. -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ η : State145} {W : List Nat} {u i j t k r : Nat}

theorem Merged.isolated_outside (h : Merged σ τ W u i j) (hf : TriangleFree τ)
    (ht : t ∈ W) : Isolated σ t := by
  apply Classical.byContradiction
  intro hn
  have hm := h.old ht
  obtain ⟨k,r,hr⟩ := triangle_of_linked h.inst hm hn
  obtain ⟨nu,ni,nj⟩ := h.disjoint ht
  have outside {v w} (hp : PairAt σ (input11 t) v w) : v ∈ W := by
    have hu := hp.turn hm
    have e := h.perm.mem_iff.mp hp.left
    rcases List.mem_cons.mp e with rfl | e
    · exact ((h.sep.third _ _ hu).elim ni nj).elim
    rcases List.mem_cons.mp e with rfl | e
    · exact ((h.sep.first _ _ hu).elim nj nu).elim
    rcases List.mem_cons.mp e with rfl | e
    · exact ((h.sep.second _ _ hu).elim ni nu).elim
    exact e
  have he : Relates τ [t,k,r] := by
    refine ⟨hr.nd,?_,fun _ hp => hr.direction ((h.cut.shift.mp (generator τ hp)).1)⟩
    intro l hl
    apply h.new
    simp at hl
    rcases hl with rfl | rfl | rfl
    · exact ht
    · exact outside hr.pair
    exact outside hr.pair.swap
  exact he.not_free hf

/-- All the exterior signs are isolated. One shift complements just
    the two reads, another complements every sign except the second. -/
structure Linked (σ : State145) (W : List Nat) (u i j : Nat) : Prop where
  inst : Inst37 σ
  rel : Relates σ [u,i,j]
  perm : σ.Re.Perm (u::i::j::W)
  bias_ne : bias σ % 3 ≠ 0
  isolated : ∀ t ∈ W, Isolated σ t
  pair : FlipPair σ i j
  flip : ∃ z, Shift σ z ∧ z j = false ∧ ∀ l ∈ σ.Re, l ≠ j → z l = true

theorem Merged.linked (h : Merged σ τ W u i j) (g : Merged σ η W u j i)
    (ha : Balanced τ) (hb : Balanced η) : Linked σ W u i j := by
  refine ⟨h.inst,h.rel,h.perm,?_,fun _ ht => h.isolated_outside
    (balanced_free (inst11_of_inst37 h.clean) ha) ht,h.pair g ha hb,?_⟩
  · have := h.constant
    have eq : bias τ % 3 = 0 := ha.1
    rcases signZ_pm (triple σ u i j) with hh | hh <;> omega
  obtain ⟨z,hz,hf⟩ := balanced_flip (inst11_of_inst37 g.clean) hb
  obtain ⟨hz,ej⟩ := g.cut.shift.mp hz
  have ei := hf i (by rw [g.real]; simp)
  have eu := h.rel.pair.dir (coordinateEvaluation_boolLinear _) hz
  rw [ei,ej,Bool.true_xor] at eu
  refine ⟨z,hz,ej,?_⟩
  intro l hl ne
  rcases List.mem_cons.mp (g.perm.mem_iff.mp hl) with rfl | hl
  · exact eu.symm
  exact hf _ (by rw [g.real]; exact (List.mem_cons.mp hl).resolve_left ne)

namespace Linked

variable (h : Linked σ W u i j)
include h

theorem disjoint (ht : t ∈ W) : t ≠ u ∧ t ≠ i ∧ t ≠ j := by
  have nd := (List.nodup_append.mp
    (show ([u,i,j] ++ W).Nodup from h.perm.nodup_iff.mp h.inst.normal.Renodup)).2.2
  simpa using show t ∉ [u,i,j] from fun e => nd _ e _ ht rfl

theorem old : W ⊆ σ.Re := fun _ hm => h.perm.mem_iff.mpr (by simp [hm])

end Linked

#print axioms Merged.linked

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart

theorem ReadTriangle.linked {σ : State145} {n : Net} {a : Nat → Nat} {W : List Nat}
    {u q s : Nat} (h : ReadTriangle σ n a W u q s) (hn : ¬HasDirect σ)
    (ib : Below BalanceStep σ) (ip : Below PortStep σ) : Linked σ W u (a q) (a s) := by
  obtain ⟨τ,hs⟩ := h.merge
  obtain ⟨η,ht⟩ := h.swap.merge
  exact hs.linked ht (h.balanced_after hs ib ip hn) (h.swap.balanced_after ht ib ip hn)

end KnuthNet
