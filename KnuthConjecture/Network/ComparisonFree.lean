import KnuthConjecture.Network.ComparisonBalance

set_option autoImplicit false

/-! # The cancelled pair is free when an AND reads its sum -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

theorem _root_.KnuthChart.Comparison.solo (h : KnuthChart.Comparison σ τ i j p b)
    (hf : FlipPair σ i j) : ∃ v, Solo τ i v := by
  obtain ⟨v,hv,vi,vj,rest⟩ := hf
  exact ⟨_,h.kept,h.on_plane hv (by simp [xor11,vi,vj]),vi,
    fun t ht ne => rest t (h.old _ ht) ne ((h.real _).mp ht).2⟩

namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem opposite :
    phi11 σ - 8 ≤ phi11 (side σ a i j p (!b)) := by
  have hc : cost11 σ (xor11 (a i) (a j)) p b = 4 := by
    have := h.cmp.price
    rw [h.cmp.chart] at this
    unfold cost11
    omega
  have := cost_avg11 h.fit.inst (xor11 (a i) (a j)) h.pivot b
  unfold cost11 at hc this
  unfold side
  omega

theorem flip (ha : AndInput n q) : FlipPair σ (a i) (a j) := by
  obtain ⟨g,hg,hc,hr⟩ := ha
  have dom := cut_dom11 h.fit.inst (boolLinear_pair114 (a i) (a j)) h.pivot h.odd (!b)
  let η := side σ a i j p (!b)
  have he (v) (hv : η.Dom v) := (dom v).mp hv
  obtain ⟨hm,hn⟩ := (mem_cancel_iff h.inst h.pivot).mp
    ((h.pair.cancels h.inst h.pivot h.odd (base η)).mpr (h.cmp.opp (he _ (base η)).2))
  have := h.big
  have := h.price
  have := h.branch
  have := h.opposite
  have := h.rank (!b)
  obtain ⟨_,t,d,pr,_,fit,_,_,_,fee,_⟩ := h.project (!b) (by omega)
  have bonus' : 0 < bonus d n.G n.o := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact pr.no_fix h.run.chain h.apart hz
      (h.turn.names.mem_iff.mp (List.mem_append_right _ h.turn.aux)) hg hr List.mem_cons_self
      ((h.blocks hg hc hr).restrict he)
  exact h.pair.free h.inst (boolLinear_pair114 _ _) h.pivot h.odd rfl
    (h.lowerIH.free_zero (τ := side σ a i j p (!b)) fit (by omega) (by omega) (by omega) hm hn)

theorem solo (ha : AndInput n q) : ∃ v, Solo τ (a i) v :=
  h.cmp.solo (h.flip ha)

theorem no_merged_and (ha : AndInput n q) : ¬AndInput k i := by
  obtain ⟨v,hv⟩ := h.solo ha
  have hp := h.big
  have rank := h.cmp.rank
  apply h.eq.solo_no_and (h.below.earlier (by omega)).sharp (by have := h.cmp.price;omega)
    h.later (h.cmp.balanced.mpr h.balanced) _ hv
  rw [h.names]
  exact (List.mem_erase_of_ne h.ne).mpr h.left

end PairTrace

#print axioms PairTrace.no_merged_and
end KnuthNet
