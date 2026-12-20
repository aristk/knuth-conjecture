import KnuthConjecture.Network.DirectNetwork

set_option autoImplicit false

/-! # The value of a linear port at a direct triangle -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {W : List Nat}
  {i j u : Nat} {b : Bool}

def Strict (σ : State145) : Prop := ∀ n, Fit σ n → phi11 σ ≤ (n.price : Int) + 5

namespace DirectRead

variable (h : DirectRead σ n a W u i j)
include h

theorem outside (t) (ht : t ∈ n.X) (hti : t ≠ i) (htj : t ≠ j) : a t ∈ W :=
  (List.mem_cons.mp (h.rest t ht hti)).resolve_left fun e =>
    htj (h.reads.injective h.opt (nonconstant h.inst (by have := h.big; omega)) ht h.right e)

theorem index_slice (hs : Slice σ τ W u (a i) (a j) b) :
    τ.Re.length + 4 ≤ 2 * τ.Fp.length := by
  have hh := h.index
  rw [h.perm.length_eq] at hh
  rw [hs.real]
  have := hs.rank
  simp only [List.length_cons] at *
  omega

theorem primary_free (hs : Slice σ η W u (a i) (a j) (!triple σ u (a i) (a j)))
    (hx : m.X = omitNames [i] n.X) (hv : m.v = n.v) :
    FreeAt η.Dom (target σ) m.v (m.X.erase j) j := by
  obtain ⟨z,hz⟩ := hs.solo
  have hr := h.reads_after hs hx hv
  have hj : j ∈ m.X := by
    rw [hx]; exact mem_omit.mpr ⟨h.right,by simp [Ne.symm h.ne]⟩
  intro x hm
  refine ⟨_,dom_translate hm hz.shift,hs.fictitious h.inst h.direct.rel h.perm hz hm,?_,?_⟩
  · intro t ht
    have nd : m.X.Nodup := by rw [hx]; exact h.fit.run.lin.inputs.filter _
    obtain ⟨ne,ht⟩ := nd.mem_erase_iff.mp ht
    have mem : t ∈ n.X := (mem_omit.mp (hx ▸ ht)).1
    have hn (he : a t = a j) := ne
      (h.reads.injective h.opt (nonconstant h.inst (by have := h.big; omega)) mem h.right he)
    exact bxor_false145 ((hr.delta hz.shift hm _ ht).trans (hz.rest _
      (real_of_mem hs.clean (hr _ ht).1) hn))
  intro e
  have := (hr.delta hz.shift hm _ hj).trans hz.flip
  rw [e,Bool.xor_self] at this
  contradiction

theorem exterior_fit (hs : Slice σ η W u (a i) (a j) (!triple σ u (a i) (a j)))
    (he : Exterior σ ρ W u (a i) (a j) (!triple σ u (a i) (a j))) (hx : m.X = omitNames [i] n.X) (hv : m.v = n.v)
    (hr : Runs η.Dom (target σ) k) (hk : k.X = m.X.erase j)
    (hw : ∀ t ∈ k.X, ∀ x, η.Dom x → k.v x t = m.v x t) : Fit ρ k := by
  have sub (x) (hx : ρ.Dom x) := he.inside hs hx
  refine Reads.fit (a := a) ?_ (inst11_of_inst37 he.clean)
    ((hr.restrict sub).target (Same.of_eq (fun _ hx => he.answer _ hx)))
  intro t ht
  have nd : m.X.Nodup := by rw [hx]; exact h.fit.run.lin.inputs.filter _
  obtain ⟨ne,hm⟩ := nd.mem_erase_iff.mp (hk ▸ ht)
  obtain ⟨ht',hn⟩ := mem_omit.mp (hx ▸ hm)
  refine ⟨he.clean.normal.realSub _ (by rw [he.real]; exact h.outside t ht' (by simpa using hn) ne),?_⟩
  have eq : Same ρ.Dom (k.port t) (m.port t) := Same.of_eq (fun x hx => hw _ ht _ (sub x hx))
  rw [show m.port t = n.port t by rw [Net.port,Net.port,hv]] at eq
  exact eq.trans ((h.reads _ ht').2.restrict he.view.sub)

/-- Otherwise the exterior task would have price at most its potential minus six. -/
theorem and_of_strict (hs : Slice σ τ W u (a i) (a j) (triple σ u (a i) (a j)))
    (ht : Slice σ η W u (a i) (a j) (!triple σ u (a i) (a j)))
    (he : Exterior σ ρ W u (a i) (a j) (!triple σ u (a i) (a j))) (hc : Strict ρ) : AndInput n i := by
  apply Classical.byContradiction
  intro hn
  have hp := h.big
  obtain ⟨m,ho,hb,ha,hr,hx,hv,price,hj,hd⟩ := h.twin hs ht hn
  obtain ⟨_,hz⟩ := hs.solo
  obtain ⟨k,run,hk,hw,hl⟩ := ho.solo_deletion hs.clean hb ha (by have := hs.price; omega)
    (h.index_slice hs) hz hj hd hr (he.varies ht (by omega)) (h.primary_free ht hx hv)
  have := hc _ (h.exterior_fit ht he hx hv run hk hw)
  have len : k.X.length + 1 = m.X.length := by
    rw [hk,List.length_erase_of_mem hj]
    have := List.length_pos_of_mem hj
    omega
  have := he.price
  have := h.price
  unfold Net.price at *
  omega

#print axioms and_of_strict

end DirectRead
end KnuthNet
