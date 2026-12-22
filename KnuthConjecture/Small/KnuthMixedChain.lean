import KnuthConjecture.Foundations.BooleanRing
import KnuthConjecture.Small.KnuthMixedBranch

set_option autoImplicit false
namespace KnuthMixedChain
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma KnuthInputAndBranch KnuthMixedBranch KnuthDoubleBlocked
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- **The merged chain.** If the leaves of a chain `q → p` are `2, 3, 4`, then
under any assignment with `x₃ = x₄` the root `p` equals `x₂ ⊕ k`. -/
theorem chain_merged_value {D : Circuit} (hwf : WFFrom 0 D) {q p a b c : Nat}
    (hch : ChainAt D q p a b c) (ha : a = 2 ∨ a = 3 ∨ a = 4) (hb : b = 2 ∨ b = 3 ∨ b = 4)
    (hc : c = 2 ∨ c = 3 ∨ c = 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ k, ∀ w : Nat → Bool, w 3 = w 4 →
      (runCircuitAux w [] D).getD p false = xor (w 2) k := by
  obtain ⟨hq, hp, ⟨sq, hfq⟩, hlq, hrq, ⟨sp, hfp⟩, hpq, _⟩ := hch
  have hval : ∀ w : Nat → Bool, (runCircuitAux w [] D).getD p false =
      xor (xor (xor (xor (w a) (w b)) sq) (w c)) sp := by
    intro w
    have hqv := xor_value hwf hq hfq (Or.inl ⟨hlq, hrq⟩) w
    rw [gate_value hwf hp w, hfp]
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [getWire] <;> rw [hqv]
    · rfl
    · show xor (xor (w c) _) sp = _
      rw [Bool.xor_comm (w c)]
  refine ⟨xor sq sp, fun w h34 => ?_⟩
  rw [hval w]
  have perm : [a,b,c].Perm [2,3,4] := by
    apply (List.perm_ext_iff_of_nodup (by simp [hab,hac,hbc]) (by decide)).mpr
    intro i
    simp
    omega
  have E := perm.foldr_eq' (f := fun i z => xor (w i) z)
    (fun _ _ _ _ _ => Bool.xor_left_comm ..) false
  simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false, h34, Bool.xor_self] at E
  rw [← Bool.xor_false (w 2), ← E]
  bool_ring

end KnuthMixedChain
