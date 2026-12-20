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
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | (rw [h34]; cases w 2 <;> cases w 4 <;> cases sq <;> cases sp <;> rfl)

end KnuthMixedChain
