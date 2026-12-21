import KnuthConjecture.Network.MixedSigns

set_option autoImplicit false

/-! # One arbitrary affine input at a surcharge of two -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

theorem paid_of_lower {σ : State145} (hi : Inst37 σ) (hl : Lower σ) (ih : Below Lower σ) : Paid σ := by
  have ib : Below Paid σ := by
    intro τ ht hd
    exact paid_of_lower ht (ih τ ht hd)
      (fun ρ hh he => ih ρ hh (Nat.lt_trans he hd))
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,_,_,_,_,front,gate⟩ := paid_front_of_bad hi hl ih ib hn
  obtain ⟨_,_,_,ends⟩ := front.duo gate
  obtain ⟨_,_,_,three⟩ := (PaidDuo.mk front ends).triad
  obtain ⟨_,_,_,cmp⟩ := three.contract
  obtain ⟨_,red⟩ := cmp.drop
  exact red.impossible
termination_by σ.Fp.length

theorem Below.extra_input (h : Below Lower σ) : Below Paid σ :=
  fun τ ht hd => paid_of_lower ht (h τ ht hd)
    (fun ρ hh he => h ρ hh (Nat.lt_trans he hd))

theorem MainCase.paid (h : MainCase σ n a) : Paid σ :=
  paid_of_lower h.inst h.lower h.below.lower

#print axioms paid_of_lower
#print axioms MainCase.paid

end KnuthNet
