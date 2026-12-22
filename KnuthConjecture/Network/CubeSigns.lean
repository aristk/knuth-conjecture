import KnuthConjecture.Network.CycleInputs

set_option autoImplicit false

/-! # The critical cube of dimension five -/

namespace KnuthNet.Equality

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {q : Nat} {z : Bits}
  (h : Equality σ n a)

include h

theorem solo_degree (ip : Below Sharp σ) (hp : 18 ≤ phi11 σ)
    (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length) (hb : Balanced σ)
    (hq : q ∈ n.X) (hs : Solo σ (a q) z) : n.d q ≤ 2 := by
  obtain ⟨p,pr⟩ := h.reads.primary h.inst h.opt h.basic hq
  have he := (isolated_of_free (balanced_free h.fit.inst hb) pr.real).primary
    h.inst pr.real hp pr.pivot pr.odd false
  have := he.price
  obtain ⟨m,_,hm,_,_,hl⟩ := pr.restrict false (by omega)
  have := h.solo_strict ip hp hk hb false pr hs m hm
  have := h.price
  omega

theorem independent_solo (hd : σ.Re.length = σ.Fp.length) (hq : q ∈ n.X) :
    ∃ z, Solo σ (a q) z := by
  have perm := h.all_signs hd
  have free := h.free (by have := h.read_count; have := h.span.length; omega)
  obtain ⟨z,hz,he⟩ := free.unit (a q)
  have hm : a q ∈ n.X.map a := List.mem_map_of_mem hq
  refine ⟨z,perm.mem_iff.mp hm,hz,by rw [he _ hm]; simp [unitDir],?_⟩
  intro i hi ne
  simp [he _ (perm.mem_iff.mpr hi),unitDir,ne]

#print axioms solo_degree

end KnuthNet.Equality
