import KnuthConjecture.Network.HiddenSection
import KnuthConjecture.Network.PrimarySaving

set_option autoImplicit false

/-! # Unread triangles require only the symmetry alternative for simple AND ports

The original network and the projected one have the very same graph. A
projected common AND would allow an exact restriction of an isolated sign
upstairs. A projected symmetry is already a symmetry upstairs.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {W : List Nat} {u i j : Nat}

theorem AndPorts.free (h : AndPorts n) (hp : Ports σ n a) (hi : Inst37 σ) :
    TriangleFree σ := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,_,_,hr⟩ := exists_triple hi hn
  obtain ⟨_,_,_,hm,_⟩ := hp _ (hr.real _ List.mem_cons_self) hr.not_isolated
  obtain ⟨g,hg,hc,hl,hr⟩ := hm.shared
  have he := (h _ hg hc _ hm.left hl).2 _ hm.right hr
  have ne := (List.nodup_cons.mp (List.nodup_cons.mp hm.direct.rel.nd).2).1
  exact ne (List.mem_singleton.mpr (congrArg _ he.symm))

theorem Symmetry.lift (h : Symmetry τ n a) (hs : ∀ x, τ.Dom x → σ.Dom x) :
    Symmetry σ n a := by
  obtain ⟨z,hz,hne,hw⟩ := h
  exact ⟨z,hz.lift hs,hne,hw⟩

theorem IsolatedReads.and_ports (h : IsolatedReads σ n a) (hp : 20 ≤ phi11 σ)
    (ip : Below PortStep σ) (ht : ¬TriangleFree σ) (hn : ¬HasDirect σ) :
    AndPorts n := by
  intro g hg hc q hq he
  have hi := h.isolated _ (List.mem_map_of_mem hq)
  have once (q) (hq : q ∈ n.X) (he : g.reads q) :=
    (h.outside_degree hp ip ht hn hq (h.isolated _ (List.mem_map_of_mem hq))).2 ⟨_,hg,hc,he⟩
  exact ⟨once _ hq he,fun r hr he' =>
    h.outside_partner hp ip ht hn hq hi hg hc he hr (once r hr he') he'⟩

theorem Hidden.direct (h : Hidden σ n a W u i j) (ip : Below PortStep σ)
    (is : Below SymmetryStep σ) : HasDirect σ := by
  apply Classical.byContradiction
  intro hn
  have hp := h.big
  have ht := h.rel.not_free
  have ha := h.and_ports hp ip ht hn
  obtain ⟨τ,hs⟩ := h.section_exists
  have hr : τ.Fp.length < σ.Fp.length := Nat.le_of_eq hs.rank
  have he := h.project hs
  have hf := ha.free (ip _ hs.clean hr _ _ he) hs.clean
  have high : 22 ≤ phi11 σ := by
    have := h.length ht
    have := h.index4
    rw [phi11,h.inst.noAux]; omega
  have hy := is _ hs.clean hr (by rw [hs.price]; exact high) hf _ _ he ha
  exact ht (balanced_free h.fit.inst (h.balanced_of_symmetry (by omega)
    (by have := h.index4; omega) (hy.lift hs.cut.sub)))

theorem IsolatedReads.direct (h : IsolatedReads σ n a) (hp : 20 ≤ phi11 σ)
    (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length) (ht : ¬TriangleFree σ)
    (ip : Below PortStep σ) (is : Below SymmetryStep σ) : HasDirect σ := by
  obtain ⟨u,i,j,hr⟩ := exists_triple h.inst ht
  obtain ⟨W,hw⟩ := hr.remainder
  exact (show Hidden σ n a W u i j from ⟨h,hp,hk,hr,hw⟩).direct ip is

#print axioms IsolatedReads.direct

end KnuthNet
