import KnuthConjecture.Network.Labels

set_option autoImplicit false

/-! # An antiperiod at potential greater than sixteen forces balance -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

theorem Anti.balanced {σ : State145} (h : Anti σ) (hi : Inst37 σ) (hp : 16 < phi11 σ) :
    Balanced σ := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨v,hv,_,hm⟩ := chart_shift hz
  have hc := inst11_of_inst37 hi
  apply KnuthSpectrum.anti_critical (full hc hi.noAux) hv _ (by rwa [Q_eq hc hi.noAux])
  intro y hy
  rw [← point_spec, Ne, ← point_spec, hm _ hy]
  have := he (σ.point y) ⟨y,rfl⟩
  cases h1 : target σ (σ.point y) <;> cases h2 : target σ (xorDir (σ.point y) z) <;>
    simp_all only [Bool.false_xor,Bool.xor_self,Bool.false_eq_true,not_false_eq_true,
      not_true_eq_false, iff_self]

end KnuthNet
