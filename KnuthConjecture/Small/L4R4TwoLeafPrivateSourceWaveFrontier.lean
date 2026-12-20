import KnuthConjecture.Small.L4R4TwoLeafFirstRootEscape

set_option autoImplicit false
namespace L4R4TwoLeafFirstRootEscape
open L4R3CascadeLength
open L4R3RestrictionBridge
open L4R3Antichain
open L4R3ReplaceGateAt
open L4Canonical
open L4Parity
open R1Star

/-- The exact private-source branch reaches a four-piece deletion frontier.
After fixing the *same* escaping input `u` to the actual blocking polarity of
its *same* second reader `s`, the retained root, `s`, and the unique consumer
`q` of `s` are all `DegenAllX`.  The *same* private source `g` has `s` as its
unique actual consumer.  No fresh extraction witnesses are introduced.

The only remaining step to obtain `False` is the arbitrary-root version of
the existing private-predecessor deletion wave: eliminate/bypass the three
degenerate gates while preserving that `g` becomes dead once `s` is removed.
-/
theorem and_second_reader_private_source_wave_frontier
    (c : Circuit) (hcan : Canonical40 c)
    {root i j u s g : Nat} {a b cc : Bool}
    (hroot : root + 1 < c.length)
    (hrootDeg : gateOutDeg c root = 2)
    (hleft :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp i)
    (hright :
      (c.getD root GATE_DEFAULT).rhs = Wire.inp j)
    (hu : u < 4) (huLeaf : u = i ∨ u = j)
    (hs : s < c.length) (hsNeRoot : s ≠ root)
    (hsFn :
      (c.getD s GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hsource :
      ((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∧
       (c.getD s GATE_DEFAULT).rhs = Wire.gate g) ∨
      ((c.getD s GATE_DEFAULT).rhs = Wire.inp u ∧
       (c.getD s GATE_DEFAULT).lhs = Wire.gate g))
    (hg : g < s)
    (hgPrivate : gateOutDeg c g = 1) :
    ∃ block out : Bool, ∃ q : Nat,
      BlockedDirectAndAt c u s block ∧
      s < q ∧ q < c.length ∧
      ReadsGateAt c q s ∧
      (∀ t : Nat, t < c.length → ReadsGateAt c t s → t = q) ∧
      ReadsGateAt c s g ∧
      (∀ t : Nat, t < c.length → ReadsGateAt c t g → t = s) ∧
      root ≠ g ∧ root ≠ s ∧ root ≠ q ∧
      g ≠ s ∧ g ≠ q ∧ s ≠ q ∧
      let fixed := fixInput u block c
      WFFrom 0 fixed ∧
      fixed.length = c.length ∧
      root + 1 < fixed.length ∧
      s + 1 < fixed.length ∧
      g + 1 < fixed.length ∧
      DegenAllX fixed root ∧
      DegenAllX fixed s ∧
      DegenAllX fixed q ∧
      ReadsGateAt fixed q s ∧
      (∀ x : Nat → Bool,
        (runCircuitAux x [] fixed).getD s false = out) := by
  have hrootReadsU :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp u := by
    rcases huLeaf with hiu | hju
    · exact Or.inl (by simpa [hiu] using hleft)
    · exact Or.inr (by simpa [hju] using hright)
  have hsReadsU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u := by
    rcases hsource with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hsDirect : IsDirectAndConsumerAt c u s :=
    ⟨hs, a, b, cc, hsFn, hsReadsU⟩
  have hsInternal : s + 1 < c.length :=
    canonical40_direct_and_not_output c hcan hu hsDirect
  obtain ⟨q, hq, hqRead, hqUnique⟩ :=
    L4SixGateActualSlack.canonical40_internal_and_has_unique_consumer
      c hcan hsInternal hsFn
  have hsq : s < q := by
    have hlocal := WFFrom_getD_local 0 c hcan.1.1 q hq
    rcases hqRead with hL | hR
    · have h := hlocal.1
      rw [hL] at h
      simpa [wireRefOk] using h
    · have h := hlocal.2
      rw [hR] at h
      simpa [wireRefOk] using h
  have hsReadG : ReadsGateAt c s g := by
    rcases hsource with hsrc | hsrc
    · exact Or.inr hsrc.2
    · exact Or.inl hsrc.2
  have hgUnique :
      ∀ t : Nat, t < c.length → ReadsGateAt c t g → t = s := by
    intro t ht hread
    exact R1Star.gate_reader_unique_of_outDeg_one
      c g t s hgPrivate ht hs hread hsReadG
  have hrootNeG : root ≠ g := by
    intro h
    subst g
    omega
  have hrootNeQ : root ≠ q := by
    intro h
    subst q
    rcases hqRead with hL | hR
    · rw [hleft] at hL
      cases hL
    · rw [hright] at hR
      cases hR
  have hgNeS : g ≠ s := by omega
  have hgNeQ : g ≠ q := by omega
  have hsNeQ : s ≠ q := by omega
  obtain ⟨block, hblock⟩ :
      ∃ block : Bool, BlockedDirectAndAt c u s block := by
    rcases hsource with hsrc | hsrc
    · exact ⟨a, hs, a, b, cc, hsFn, Or.inl ⟨hsrc.1, rfl⟩⟩
    · exact ⟨b, hs, a, b, cc, hsFn, Or.inr ⟨hsrc.1, rfl⟩⟩
  let fixed := fixInput u block c
  have hwfFixed : WFFrom 0 fixed :=
    WFFrom_fixInput 0 u block c hcan.1.1
  have hlenFixed : fixed.length = c.length :=
    fixInput_length u block c
  obtain ⟨out, hout⟩ :=
    blockedDirectAnd_constant_after_fix c hcan.1.1 hblock
  have hrootC : root < c.length := by omega
  have hrootReadsU' := hrootReadsU
  rw [L4R3EliminationAdapter.getD_eq_get_of_lt
    c root hrootC GATE_DEFAULT] at hrootReadsU'
  have hdegRoot : DegenAllX fixed root :=
    fixInput_degenAllX u block c hcan.1.1 root hrootC hrootReadsU'
  have hdegS : DegenAllX fixed s :=
    Or.inl ⟨out, hout⟩
  have hqFixed : q < fixed.length := by
    simpa [fixed, hlenFixed] using hq
  have hqReadFixed : ReadsGateAt fixed q s :=
    fixInput_preserves_gate_read c u block hq hqRead
  have hqReadFixed' := hqReadFixed
  unfold ReadsGateAt at hqReadFixed'
  rw [L4R3EliminationAdapter.getD_eq_get_of_lt
    fixed q hqFixed GATE_DEFAULT] at hqReadFixed'
  have hdegQ : DegenAllX fixed q :=
    cascade_degenAllX fixed hwfFixed s out hout
      q hqFixed hqReadFixed'
  refine ⟨block, out, q, hblock, hsq, hq, hqRead, hqUnique,
    hsReadG, hgUnique, hrootNeG, (fun h => hsNeRoot h.symm), hrootNeQ,
    hgNeS, hgNeQ, hsNeQ, ?_⟩
  dsimp only [fixed]
  refine ⟨hwfFixed, hlenFixed, ?_, ?_, ?_, hdegRoot,
    hdegS, hdegQ, hqReadFixed, hout⟩
  · simpa [hlenFixed] using hroot
  · simpa [hlenFixed] using hsInternal
  · simpa [hlenFixed] using (show g + 1 < c.length by omega)

end L4R4TwoLeafFirstRootEscape
