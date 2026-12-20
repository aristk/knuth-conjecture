import KnuthConjecture.Network.CycleInputs
import KnuthConjecture.Network.SmallSymmetry

set_option autoImplicit false

/-! # The critical cube of dimension five -/

namespace KnuthNet.Equality

open KnuthMatrix KnuthChart TableSearch TableSearch.Variation KnuthEquality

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

theorem cube_searched (ip : Below Sharp σ) (hd : σ.Fp.length = 5)
    (hm : σ.Re.length = 5) (hb : Balanced σ) (hy : n.Y = []) (hn : ¬Symmetry σ n a) :
    scan true (goal false Seven.five) 9 true Seven.five false (Seven.five.map (pack 1)) = true := by
  have hp : phi11 σ = 20 := by rw [phi11,h.inst.noAux,hd,hm]; decide
  have same := hm.trans hd.symm
  have len : n.X.length = σ.Fp.length := by have := h.read_count; have := h.span.length; omega
  obtain ⟨active,empty,hg⟩ := h.ordinary hy
  have no (g) (hg : g ∈ n.G) (hc : g.conj = true) : g.a ∉ n.X ∧ g.b ∉ n.X := by
    have ne (i) (hi : i ∈ n.X) : ¬AndInput n i := by
      obtain ⟨_,hs⟩ := h.independent_solo same hi
      exact h.solo_no_and ip (by omega) (by omega) hb hi hs
    exact ⟨fun e => ne _ e ⟨_,hg,hc,.inl rfl⟩,fun e => ne _ e ⟨_,hg,hc,.inr rfl⟩⟩
  obtain ⟨G,perm,act,ord⟩ := ordered_program h.span len active empty hn
    (fun g hg h => Bool.eq_false_iff.mpr fun hc => (no _ hg hc).1 (bottom_iff.mp h).1)
  have degree (i) (hi : i ∈ n.X) : (refs G n.o).count i ≤ 2 := by
    obtain ⟨_,hs⟩ := h.independent_solo same hi
    have hu := h.solo_degree ip (by omega) (by omega) hb hi hs
    rwa [n.degree (List.mem_append_left _ hi),empty,List.flatten_nil,List.count_nil,
      Nat.zero_add,(refs_perm perm _).count_eq] at hu
  obtain ⟨e,f,hf,hl,err⟩ := h.independent_table hn hb same (perm_order act).symm
    (L := Seven.five) (by rw [hm]; rfl) (by simp [Seven.five])
  have sch := cube_schedule (f := f) act ord degree
    (fun _ hg => no _ (perm.mem_iff.mpr hg))
  rw [hl] at sch
  have bad : Failed e n.v G := by
    obtain ⟨g,hg,hc,hr⟩ := err
    exact ⟨_,perm.mem_iff.mp hg,hc,hr⟩
  have len' : G.length ≤ 9 := by
    have := h.price
    have := perm.length_eq
    unfold Net.price at *
    omega
  refine scan_ok act hf len' ?_ ?_ sch (.inl bad)
  · have eq (i) (hi : i ∈ n.X) : painted (initialMarks n.X) f i = (pack 1 ∘ f) i :=
      by simp [painted,initialMarks,hi]
    rw [List.map_congr_left eq,← List.map_map,← hl]
    exact ((perm_order act).map f).symm.map _
  intro i
  unfold initialMarks
  cases n.X.contains i <;> decide

#print axioms cube_searched

end KnuthNet.Equality
