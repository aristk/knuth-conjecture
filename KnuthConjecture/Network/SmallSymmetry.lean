import KnuthConjecture.Network.AsymTest
import KnuthConjecture.Network.QuartetSymmetry

set_option autoImplicit false

/-! # Critical equality on four independent or six dependent signs -/

namespace KnuthChart

open KnuthMatrix KnuthNet

theorem Solo.excluded {σ : State145} {i : Nat} {z : Bits} {L : List Nat}
    (h : Solo σ i z) (hr : Relates σ L) : i ∉ L := by
  intro hi
  have eq (k) (hk : k ∈ L) : z k = unitDir i k := by
    by_cases ne : k = i
    · simp [ne,h.flip,unitDir]
    simp [h.rest _ (hr.real _ hk) ne,unitDir,ne]
  have := hr.direction h.shift
  rw [par_congr eq,count_unit,count_once hr.nd hi] at this
  contradiction

end KnuthChart

namespace KnuthNet.Equality

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {i : Nat} {z : Bits} (h : Equality σ n a)
include h

theorem four_inputs (hd : σ.Fp.length = 4) (hm : σ.Re.length = 4) (hb : Balanced σ) :
    Symmetry σ n a := by
  have hp : phi11 σ = 16 := by rw [phi11,h.inst.noAux,hd,hm]; decide
  have la := h.opt.cube_labels h.inst h.reads (hm.trans hd.symm) hb
    (by omega) (by omega) (by have := h.price; omega)
  exact la.symmetry h.inst h.reads hb (by omega)

private theorem check_six (hd : σ.Fp.length = 5) (hm : σ.Re.length = 6)
    (hb : Balanced σ) (hs : Solo σ i z) (ha : AndPorts n) (hy : n.Y = []) :
    Symmetry σ n a := by
  have w : Six.Ordinary σ n a := ⟨h.inst,hd,hm,h.opt,h.basic,h.reads,hy⟩
  have hp := w.phi
  obtain ⟨q,A,V,frame⟩ := Six.frame h.inst hd hm h.reads h.span
    (h.reads.nd h.opt (nonconstant h.inst (by omega)))
  have hr := frame.rel
  have lo := hr.three_le h.inst (by simp)
  have up := nodup_length_le145 _ (σ.Re.erase i) hr.nd (fun t ht =>
    h.inst.normal.Renodup.mem_erase_iff.mpr ⟨fun e => hs.excluded hr (e ▸ ht),hr.real _ ht⟩)
  rw [List.length_erase_of_mem hs.real] at up
  obtain ⟨v,hv,flip⟩ := balanced_flip h.fit.inst hb
  have even := hr.direction hv
  rw [parityOver_filter145,List.filter_eq_self.mpr (fun k hk => flip k (hr.real _ hk)),
    decide_eq_false_iff_not] at even
  rw [List.length_cons] at lo up even
  exact w.quartet_symmetry ha frame (by omega) hb (by have := h.price;omega)

theorem six_inputs (hd : σ.Fp.length = 5) (hm : σ.Re.length = 6)
    (hb : Balanced σ) (hs : Solo σ i z) (ha : AndPorts n) : Symmetry σ n a := by
  have hp : phi11 σ = 18 := by rw [phi11,h.inst.noAux,hd,hm]; decide
  obtain ⟨m,he,hy,hand,ap⟩ := h.expose_small (by
    have := h.span.length; have := h.price; unfold Net.price at *; unfold Net.surplus; omega)
  exact (he.check_six hd hm hb hs (ap ha) hy).transfer h.fit.run he.fit.run h.reads he.reads hand

#print axioms four_inputs
#print axioms six_inputs

end KnuthNet.Equality
