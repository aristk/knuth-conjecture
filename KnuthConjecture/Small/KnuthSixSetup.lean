import KnuthConjecture.Small.KnuthAnchor
import KnuthConjecture.Small.KnuthF2Six
import KnuthConjecture.Small.KnuthHyperplane
import KnuthConjecture.Small.KnuthPortChart

set_option autoImplicit false
namespace KnuthSix
open KnuthMenu KnuthMenuLemmas KnuthGeneral KnuthCritGeneral
open L4GraphReducedMinimal L4ActualGraphCounts

/-- Private input XORs, with arbitrary named primary inputs rather than the last pair. -/
theorem input_xor_private {n r : Nat} (hn : 4 ≤ n) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r n) C) (hno : ¬ MenuWitness n r C)
    {g x y : Nat} (hg : g < C.length) (hx : x < n) (hy : y < n) (hxy : x ≠ y)
    {s : Bool} (hf : (C.getD g GATE_DEFAULT).fn = .xorLike s)
    (hp : KnuthMixedReaders.ReadsPair (C.getD g GATE_DEFAULT) x y) :
    gateOutDeg C g ≤ 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨sigma, D, hD, hlen, hback, hsx, hsy, hget⟩ :=
    KnuthMixedReaders.exists_pair_last hmin hx hy hxy
  have hgd : g < D.length := by omega
  have hp' : KnuthMixedReaders.ReadsPair (D.get ⟨g, hgd⟩) k (k + 1) := by
    rw [hget g hg]
    have hi := hp.relabel sigma
    rw [getD_eq_get_of_lt C g hg GATE_DEFAULT] at hi
    simpa [hsx, hsy] using hi
  have hf' : (D.get ⟨g, hgd⟩).fn = .xorLike s := by
    rw [hget g hg]
    rw [getD_eq_get_of_lt C g hg GATE_DEFAULT] at hf
    exact hf
  have hprivate := xor_pair_private (by omega) hD.wf hD.computes
    (fun hw => hno (hback hw)) g hgd s hf' hp'
  have hD_eq : D = relabel sigma C := by
    apply List.ext_get
    · simpa using hlen
    · intro i hi hri
      rw [hget i (by omega) hi]
      simp [relabel]
  have hdeg : gateOutDeg D g = gateOutDeg C g := by
    rw [hD_eq]
    exact KnuthDeadOperand.gateOutDeg_relabel sigma C g
  omega

end KnuthSix
