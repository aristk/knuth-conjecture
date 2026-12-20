import KnuthConjecture.Network.OppositeTest

set_option autoImplicit false

/-! # Comparing translations seen from the two read signs -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ τ η : State145} {W : List Nat} {u i j : Nat} {x z w : Bits}

structure Reverses (σ : State145) (z : Bits) : Prop where
  shift : Shift σ z
  answer : ∀ x, σ.Dom x → xor (target σ x) (target σ (xorDir x z)) = true

theorem Reverses.unique (h : Reverses σ z) (g : Reverses σ w)
    (hi : Inst37 σ) (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length)
    (hm : i ∈ σ.Re) (he : z i = w i) : z = w := by
  by_cases hn : xorDir z w = fun _ => false
  · exact funext fun l => bxor_false145 (congrFun hn l)
  have eq (x) (hx : σ.Dom x) : target σ x = target σ (xorDir x (xorDir z w)) := by
    have e := h.answer x hx
    have e' := g.answer _ (dom_translate hx h.shift)
    rw [show xorDir x (xorDir z w) = xorDir (xorDir x z) w by
      funext t; simp [xorDir]]
    exact Bool.xor_left_inj.mp ((e.trans e'.symm).trans (Bool.xor_comm _ _))
  have ee := (period_all hi hk (h.shift.add g.shift) hn eq).2 _ (hi.normal.realSub _ hm)
  simp [xorDir,he] at ee

namespace Merged

variable (h : Merged σ τ W u i j) (g : Merged σ η W u j i)
include h g

theorem common : ∃ x, τ.Dom x ∧ η.Dom x := by
  have ne := h.sep.pair.primary_ne h.inst
  obtain ⟨v,hv,he⟩ := h.cut.nz h.inst h.sep.real h.sep.pair.left ne
  by_cases eq : signBit σ τ.x0 j = triple σ u j i
  · exact ⟨_,base τ,(g.cut _).mpr ⟨h.cut.sub _ (base τ),eq⟩⟩
  have hh := dom_translate (base τ) hv
  refine ⟨_,hh,(g.cut _).mpr ⟨h.cut.sub _ hh,?_⟩⟩
  simp [signBit,xorDir,he] at eq ⊢
  exact Bool.eq_not_of_ne eq

private theorem exchange (hx : τ.Dom x) (hy : η.Dom (xorDir x w))
    (hw : Shift σ w) (hi : w i = true) (hj : w j = true)
    (hr : ∀ t ∈ W, w t = false) : target τ x = target η (xorDir x w) := by
  obtain ⟨hx',ex⟩ := (h.cut _).mp hx
  obtain ⟨hy',ey⟩ := (g.cut _).mp hy
  rw [triple_swap] at ey
  have ea : term σ (xorDir x w) j = term σ x i := congrArg signZ (ey.trans ex.symm)
  have eb : term σ (xorDir x w) i = term σ x j := by
    rw [term,term,← show (!signBit σ (xorDir x w) j) = signBit σ x j by
      simp [signBit,xorDir,hj],ey,← ex]
    simp [signBit,xorDir,hi]
  have ec : w u = false := by
    rw [← show xor (w i) (w j) = w u from h.rel.pair.dir (coordinateEvaluation_boolLinear _) hw,
      hi,hj,Bool.xor_self]
  have eq (l) (hl : l ∈ W) : term σ (xorDir x w) l = term σ x l := by
    simp [term,signBit,xorDir,hr l hl]
  rw [h.answer hx,g.answer hy]
  apply Bool.eq_iff_iff.mpr
  rw [target_iff (inst11_of_inst37 h.inst),target_iff (inst11_of_inst37 h.inst),
    sum_map_perm_int145 _ h.perm,sum_map_perm_int145 _ g.perm]
  simp only [List.map_cons,List.sum_cons,ea,eb,List.map_congr_left eq]
  simp [term,signBit,xorDir,ec]

theorem reverse (hf : FlipPair σ i j) (ha : Reverses η z) (hz : z i = false) :
    Reverses τ z := by
  obtain ⟨hz',hj⟩ := g.cut.shift.mp ha.shift
  have ht := h.cut.shift.mpr ⟨hz',hz⟩
  refine ⟨ht,?_⟩
  intro x hx
  have hy := dom_translate hx ht
  by_cases e : signBit σ x j = triple σ u j i
  · have hx' := (g.cut _).mpr ⟨h.cut.sub _ hx,e⟩
    have hy' := dom_translate hx' ha.shift
    rw [h.answer hx,h.answer hy,← g.answer hx',← g.answer hy']
    exact ha.answer _ hx'
  obtain ⟨w,hw,hwi,hwj,hr⟩ := hf
  have hh (t) (ht : t ∈ W) := hr _ (h.old ht) (h.disjoint ht).2.1 (h.disjoint ht).2.2
  have hx' : η.Dom (xorDir x w) := by
    refine (g.cut _).mpr ⟨dom_translate (h.cut.sub _ hx) hw,?_⟩
    simp [signBit,xorDir,hwj] at e ⊢
    exact Bool.eq_not_of_ne e
  have eq : xorDir (xorDir x w) z = xorDir (xorDir x z) w := by
    funext l; simp [xorDir,Bool.xor_comm (w l) (z l)]
  have hy' := dom_translate hx' ha.shift
  rw [eq] at hy'
  rw [h.exchange g hx hx' hw hwi hwj hh,h.exchange g hy hy' hw hwi hwj hh,← eq]
  exact ha.answer _ hx'

end Merged

#print axioms Merged.reverse

end KnuthChart
