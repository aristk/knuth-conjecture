import KnuthConjecture.Network.SixReduction
import KnuthConjecture.Network.SixChecks

set_option autoImplicit false

/-! # Price bounds for six signs with one relation -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145}

/-- The two assertions hold in rank five with six signs, independently
    of the induction hypotheses on smaller ranks. -/
theorem six_signs (hi : Inst37 σ) (hd : σ.Fp.length = 5) (hm : σ.Re.length = 6) :
    Lower σ ∧ Sharp σ := by
  have hp : phi11 σ = 18 := by rw [phi11, hi.noAux, hd, hm]; rfl
  have bound (t : Net) (ht : Fit σ t)
      (bad : t.price ≤ 11 ∨ t.price ≤ 12 ∧ TriangleFree σ ∧ ¬Balanced σ) : False := by
    obtain ⟨n, ho, hb, hv⟩ := ht.best (nonconstant hi (by omega))
    obtain ⟨k, d, p, c, read, hk, hd', hl, he⟩ := Six.reduction hi hd hm ho.toOpt hb
      (bad.imp (Nat.le_trans hv) (fun h => ⟨Nat.le_trans hv h.1, h.2⟩))
    exact Bool.false_ne_true ((Six.checked k d p c read hk hd' hl).symm.trans he)
  constructor
  · intro n hn
    have hh : ¬n.price ≤ 11 := fun h => bound n hn (.inl h)
    exact .inl (by omega)
  intro _ ht hu n hn
  have hh : ¬n.price ≤ 12 := fun h => bound n hn (.inr ⟨h, ht, hu⟩)
  omega

#print axioms six_signs

end KnuthNet
