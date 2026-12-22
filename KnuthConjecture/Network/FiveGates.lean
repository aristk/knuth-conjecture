import KnuthConjecture.Network.CubeParity
import KnuthConjecture.Network.CubeSigns
import KnuthConjecture.Network.OneDefect

set_option autoImplicit false

/-! # The only possible gate counts on the critical five-cube

Without a symmetry, the four ANDs leave room for exactly five XORs.
Their masks are independent. In particular every XOR feeds an AND,
and for each XOR a shift changes just its mask.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {b : Nat → Sig}
  {p q g : Box} {i j : Nat}

structure FiveGates (σ : State145) (n : Net) (a : Nat → Nat) (b : Nat → Sig) : Prop
    extends Equality σ n a where
  dim : σ.Fp.length = 5
  signs : σ.Re.length = σ.Fp.length
  balanced : Balanced σ
  rigid : ¬Symmetry σ n a
  masks : Masks n a b
  no : ∀ i ∈ n.X, ¬AndInput n i
  twice : ∀ i ∈ n.X, n.d i ≤ 2
  xors : (n.G.filter (fun g => !g.conj)).length = 5
  ands : (n.G.filter Box.conj).length = 4

theorem Equality.five_gates (h : Equality σ n a) (ip : Below Sharp σ)
    (hd : σ.Fp.length = 5) (hm : σ.Re.length = 5) (hb : Balanced σ)
    (hy : n.Y = []) (hn : ¬Symmetry σ n a) : ∃ b, FiveGates σ n a b := by
  obtain ⟨b,m⟩ := h.fit.run.masks hy a
  have hp : phi11 σ = 20 := by rw [phi11,h.inst.noAux,hd,hm]; rfl
  have same := hm.trans hd.symm
  have no (i) (hi : i ∈ n.X) : ¬AndInput n i := by
    obtain ⟨_,hs⟩ := h.independent_solo same hi
    exact h.solo_no_and ip (by omega) (by omega) hb hi hs
  have deg (i) (hi : i ∈ n.X) : n.d i ≤ 2 := by
    obtain ⟨_,hs⟩ := h.independent_solo same hi
    exact h.solo_degree ip (by omega) (by omega) hb hi hs
  have len := (List.filter_append_perm Box.conj n.G).length_eq
  rw [List.length_append] at len
  have ands := Degree.cube_ands h.inst hd hm hb h.reads h.fit.run m.chain hn
  have xors := m.xor_bound h.inst hn no (List.Subset.refl n.G)
    (fun _ hg _ _ hr => m.chain.cover _ (hr.ref hg n.o))
  have fee := h.price
  rw [Net.price,Net.gates,m.rows,List.flatten_nil,List.length_nil] at fee
  have := h.span.length
  exact ⟨b,h,hd,same,hb,hn,m,no,deg,by omega,by omega⟩

namespace FiveGates

variable (h : FiveGates σ n a b)
include h

theorem diff (hg : g ∈ n.G) : g.a ≠ g.b :=
  h.opt.different (nonconstant h.inst (by have := h.large;omega)) _ hg

theorem source (hg : g ∈ n.G) (hc : g.conj = true) (hr : g.reads i) :
    ∃ p ∈ n.G, p.dst = i := by
  rcases List.mem_append.mp (h.masks.chain.cover i (hr.ref hg n.o)) with hm | hm
  · exact (h.no i hm ⟨g,hg,hc,hr⟩).elim
  exact mem_ids.mp hm

theorem isolate (hp : p ∈ n.G) (hx : p.conj = false) :
    ∃ z, Shift σ z ∧ z ≠ (fun _ => false) ∧ b p.dst z = true ∧ ∀ g ∈ n.G, g ≠ p → b g.dst z = false := by
  let X := n.G.filter (fun g => !g.conj)
  have mem : p ∈ X := List.mem_filter.mpr ⟨hp,by simp [hx]⟩
  let L := (X.erase p).map (fun g => b g.dst)
  obtain ⟨z,hz,ne,zero⟩ := short_kernel h.inst (L := L) (by
    intro l hl
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hl
    exact h.masks.linear _) (by
      rw [List.length_map,List.length_erase_of_mem mem,h.dim]
      have : X.length = 5 := h.xors
      omega)
  have fix (g) (hg : g ∈ n.G) (hn : g ≠ p) : b g.dst z = false := by
    by_cases hc : g.conj = true
    · rw [h.masks.rule _ hg,ite_eq_left hc]
    exact zero _ (List.mem_map.mpr ⟨_,(List.mem_erase_of_ne hn).mpr
      (List.mem_filter.mpr ⟨hg,by simp [hc]⟩),rfl⟩)
  refine ⟨z,hz,ne,?_,fix⟩
  cases e : b p.dst z with
  | true => rfl
  | false =>
    apply False.elim
    apply h.rigid
    apply h.masks.symmetry hz ne
    intro g hg hc
    have same (i) (hr : g.reads i) : b i z = false := by
      obtain ⟨r,hm,rfl⟩ := h.source hg hc hr
      by_cases eq : r = p
      · rw [eq,e]
      exact fix _ hm eq
    exact ⟨same _ (.inl rfl),same _ (.inr rfl)⟩

theorem reader (hp : p ∈ n.G) (hx : p.conj = false) : AndInput n p.dst := by
  obtain ⟨z,hz,ne,_,fix⟩ := h.isolate hp hx
  apply Classical.byContradiction
  intro hn
  apply h.rigid
  apply h.masks.symmetry hz ne
  intro g hg hc
  have same (i) (hr : g.reads i) : b i z = false := by
    obtain ⟨r,hm,rfl⟩ := h.source hg hc hr
    exact fix _ hm (fun e => hn ⟨g,hg,hc,e ▸ hr⟩)
  exact ⟨same _ (.inl rfl),same _ (.inr rfl)⟩

#print axioms reader

end FiveGates

end KnuthNet
