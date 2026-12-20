import KnuthConjecture.Network.Deficiency
import KnuthConjecture.Network.OneExtra

set_option autoImplicit false

/-! # Full rank of the reads at equality (Chapter 8) -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat}

theorem Equality.separates (h : Equality σ n a) : Separates σ.Dom n := by
  apply h.reads.invisible_iff.mpr
  intro z hz
  apply Classical.byContradiction
  intro hn
  have hd := h.deficiency hz hn
  have hp := h.large
  have := hd.enough
  obtain ⟨_, hw, _, hi, _, hj, hu, hv⟩ :=
    h.opt.partialPeriod h.basic h.reads h.inst (nonconstant h.inst (by omega))
      (by omega) hd.excess hd.balanced
  exact hd.rigid hw hi hj hu hv

/-- The lower bound through the current rank suffices. No sharpness
    hypothesis or triangle exclusion is needed here. -/
theorem fullRank_of_lower (hi : Inst37 σ) (hl : Lower σ) (ih : Below Lower σ) : FullRank σ := by
  induction d : σ.Fp.length using Nat.strongRecOn generalizing σ with
  | ind d step =>
    apply fullRank_of_basic hi hl ih _ (fun _ _ h => h.separates)
    intro τ ht hd
    exact step _ (by omega) ht (ih τ ht hd) (fun ρ hr he => ih ρ hr (Nat.lt_trans he hd)) rfl

theorem Below.fullRank (ih : Below Lower σ) : Below FullRank σ :=
  fun τ ht hd => fullRank_of_lower ht (ih τ ht hd) (fun ρ hr he => ih ρ hr (Nat.lt_trans he hd))

theorem Reads.equality_rank (ha : Reads σ n a) (hi : Inst37 σ) (h : Fit σ n)
    (hl : Lower σ) (ih : Below Lower σ) (hp : 16 ≤ phi11 σ) (he : phi11 σ = (n.price : Int) + 6) :
    Spans σ n a :=
  (ha.separates_iff h.inst).mp (fullRank_of_lower hi hl ih n h hp he)

#print axioms fullRank_of_lower
#print axioms Reads.equality_rank

end KnuthNet
