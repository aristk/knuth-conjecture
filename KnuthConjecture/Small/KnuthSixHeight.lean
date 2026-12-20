import KnuthConjecture.Small.KnuthSixFork
import KnuthConjecture.Small.KnuthSixSetup

set_option autoImplicit false
namespace KnuthSix
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- A twelve-gate counterexample has exactly twelve gates. -/
theorem six_length_eq (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) : C.length = 12 := by
  have hK : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  have h := KnuthGeneral.counterexample_structure_ih (n := 6) (r := r) (by omega) (by omega)
    KnuthGeneral.kBelow_six hmin (by omega)
  exact h.1

/-- Operands of a gate reading no gate: two distinct inputs below 6. -/
theorem input_operands (r : Nat) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C)
    {g : Nat} (hg : g < C.length)
    (hng : ∀ k, ¬ ((C.get ⟨g, hg⟩).lhs = .gate k ∨ (C.get ⟨g, hg⟩).rhs = .gate k)) :
    ∃ i j, i < 6 ∧ j < 6 ∧ i ≠ j ∧ (C.getD g GATE_DEFAULT).lhs = .inp i ∧
      (C.getD g GATE_DEFAULT).rhs = .inp j := by
  have hprof := MOD3_profile r 6 (by omega)
  have hnc := no_const_operand_of_lengthMinimal hmin hprof hg
  have hops := no_extra_input_operand_of_lengthMinimal hmin hprof hg
  have hnd := no_duplicate_operand_of_lengthMinimal hmin hprof hg
  rw [getD_ops hg]
  obtain ⟨wl, hl⟩ : ∃ w, (C.get ⟨g, hg⟩).lhs = w := ⟨_, rfl⟩
  obtain ⟨wr, hr⟩ : ∃ w, (C.get ⟨g, hg⟩).rhs = w := ⟨_, rfl⟩
  cases wl with
  | const b0 => exact (hnc (Or.inl ⟨b0, hl⟩)).elim
  | gate k => exact (hng k (Or.inl hl)).elim
  | inp i =>
      cases wr with
      | const b0 => exact (hnc (Or.inr ⟨b0, hr⟩)).elim
      | gate k => exact (hng k (Or.inr hr)).elim
      | inp j =>
          exact ⟨i, j, hops.1 i hl, hops.2 j hr, fun h => hnd (by rw [hl, hr, h]), hl, hr⟩

/-- **Lemma §3, reduced.** A twelve-gate counterexample without private
chains and private pairs of input XORs is impossible, provided an input AND
gate is neither the farthest gate (`hAND_far`) nor the second operand of the
reader of the farthest input XOR (`hAND_sib`); both hold vacuously without
input AND gates. -/
theorem height_lemma_of (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    (hAND_far : ∀ g, g < C.length → ∀ (a b cc : Bool) (i j : Nat),
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      (C.getD g GATE_DEFAULT).lhs = .inp i → (C.getD g GATE_DEFAULT).rhs = .inp j →
      (∀ q, q < C.length → KnuthHeight.height C q ≤ KnuthHeight.height C g) →
      (∀ q, q < C.length → KnuthHeight.height C q = KnuthHeight.height C g →
        KnuthHeight.IsXorAt C q → KnuthHeight.IsXorAt C g) → False)
    (hAND_sib : ∀ Q R H : Nat, ∀ (s a' b' cc : Bool) (a b i j : Nat),
      Q < C.length → R < C.length → H < C.length →
      (C.getD Q GATE_DEFAULT).fn = .xorLike s →
      KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b → a < 6 → b < 6 → a ≠ b →
      (∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = H) →
      (C.getD R GATE_DEFAULT).fn = .andLike a' b' cc →
      (C.getD R GATE_DEFAULT).lhs = .inp i → (C.getD R GATE_DEFAULT).rhs = .inp j →
      (((C.getD H GATE_DEFAULT).lhs = .gate Q ∧ (C.getD H GATE_DEFAULT).rhs = .gate R) ∨
        ((C.getD H GATE_DEFAULT).lhs = .gate R ∧ (C.getD H GATE_DEFAULT).rhs = .gate Q)) →
      False)
    (hnoChain : ∀ q p a b c, ¬ ChainAt C q p a b c)
    (hnoPair : ∀ p q q' a b c d, PairAt C p q q' →
      KnuthMixedReaders.ReadsPair (C.getD q GATE_DEFAULT) a b →
      KnuthMixedReaders.ReadsPair (C.getD q' GATE_DEFAULT) c d → False) : False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
  have hC12 := six_length_eq r hδ hmin hlen
  have hno := six_no_menu r hδ hlen
  -- An input gate that is not AND is an XOR, private.
  have input_xor : ∀ g (hg : g < C.length) (i j : Nat), i < 6 → j < 6 → i ≠ j →
      (C.getD g GATE_DEFAULT).lhs = .inp i → (C.getD g GATE_DEFAULT).rhs = .inp j →
      (∀ a b cc : Bool, (C.getD g GATE_DEFAULT).fn = .andLike a b cc → False) →
      ∃ s, (C.getD g GATE_DEFAULT).fn = .xorLike s ∧ gateOutDeg C g ≤ 1 := by
    intro g hg i j hi hj hij hl hr hnand
    obtain ⟨fg, hfg⟩ : ∃ f, (C.getD g GATE_DEFAULT).fn = f := ⟨_, rfl⟩
    cases fg with
    | andLike a b cc => exact (hnand a b cc hfg).elim
    | xorLike s =>
        exact ⟨s, hfg, input_xor_private (by omega) hmin hno hg hi hj hij hfg (Or.inl ⟨hl, hr⟩)⟩
  -- The farthest gate `Q`.
  obtain ⟨Q, hQ, hmax, hpref⟩ := KnuthHeight.exists_farthest (c := C) (by omega)
  obtain ⟨a, b, ha, hb, hab, hlQ, hrQ⟩ :=
    input_operands r hmin hQ (fun k hk => KnuthHeight.max_height_reads_no_gate hwf hQ hmax k hk)
  obtain ⟨sQ, hfQ, hQdeg⟩ := input_xor Q hQ a b ha hb hab hlQ hrQ
    (fun a' b' cc hf => hAND_far Q hQ a' b' cc a b hf hlQ hrQ hmax hpref)
  have hQint := farthest_not_last hmin (by omega) hmax
  have hQ1 : gateOutDeg C Q = 1 := by
    have := gates_live_of_lengthMinimal hmin Q hQint
    omega
  obtain ⟨H, hH, hHQ⟩ := exists_reader_of_pos (by omega : 0 < gateOutDeg C Q)
  have honlyQ := only_reader (Nat.le_of_eq hQ1) hH hHQ
  have hHmem : H ∈ gateReaders C Q := List.mem_filter.mpr ⟨List.mem_range.mpr hH, hHQ⟩
  have hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b := Or.inl ⟨hlQ, hrQ⟩
  -- The other operand `W` of `H`.
  have hHprof := no_const_operand_of_lengthMinimal hmin hprof hH
  have hHops := no_extra_input_operand_of_lengthMinimal hmin hprof hH
  have hHnd := no_duplicate_operand_of_lengthMinimal hmin hprof hH
  rw [← getD_ops hH] at hHprof hHops hHnd
  obtain ⟨W, hW⟩ : ∃ W, ((C.getD H GATE_DEFAULT).lhs = .gate Q ∧
      (C.getD H GATE_DEFAULT).rhs = W) ∨
      ((C.getD H GATE_DEFAULT).lhs = W ∧ (C.getD H GATE_DEFAULT).rhs = .gate Q) := by
    rcases reads_of_refsGateB hHQ with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨rfl, h⟩⟩
  -- A gate operand `R` of `H` is a private input XOR.
  have gate_W : ∀ R, W = .gate R → ∃ c d sR, R < C.length ∧ c < 6 ∧ d < 6 ∧ c ≠ d ∧
      (C.getD R GATE_DEFAULT).fn = .xorLike sR ∧
      KnuthMixedReaders.ReadsPair (C.getD R GATE_DEFAULT) c d ∧
      ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) R = true → t = H := by
    intro R hR
    have hRH : refsGateB (C.getD H GATE_DEFAULT) R = true := by
      rcases hW with ⟨_, h⟩ | ⟨h, _⟩
      · exact KnuthCritical.refsGateB_of_rhs (h.trans hR)
      · exact KnuthCritical.refsGateB_of_lhs (h.trans hR)
    have hRlt : R < H := gate_operand_lt hwf hH (reads_of_refsGateB hRH)
    have hRl : R < C.length := by omega
    obtain ⟨_, hnog, _⟩ := KnuthHeight.farthest_sibling hwf hmax hpref hQ1 hHmem
      (List.mem_filter.mpr ⟨List.mem_range.mpr hH, hRH⟩) hRl
    obtain ⟨c, d, hc, hd, hcd, hlR, hrR⟩ := input_operands r hmin hRl hnog
    have hops : ((C.getD H GATE_DEFAULT).lhs = .gate Q ∧
        (C.getD H GATE_DEFAULT).rhs = .gate R) ∨
        ((C.getD H GATE_DEFAULT).lhs = .gate R ∧ (C.getD H GATE_DEFAULT).rhs = .gate Q) := by
      rcases hW with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2.trans hR⟩
      · exact Or.inr ⟨h1.trans hR, h2⟩
    obtain ⟨sR, hfR, hRdeg⟩ := input_xor R hRl c d hc hd hcd hlR hrR
      (fun a' b' cc hf => hAND_sib Q R H sQ a' b' cc a b c d hQ hRl hH hfQ hQr ha hb hab
        honlyQ hf hlR hrR hops)
    exact ⟨c, d, sR, hRl, hc, hd, hcd, hfR, Or.inl ⟨hlR, hrR⟩,
      only_reader hRdeg hH hRH⟩
  obtain ⟨fH, hfH⟩ : ∃ f, (C.getD H GATE_DEFAULT).fn = f := ⟨_, rfl⟩
  cases fH with
  | xorLike sH =>
      -- `H` is XOR: a private chain or a private pair.
      cases W with
      | const b0 =>
          rcases hW with ⟨_, h⟩ | ⟨h, _⟩
          · exact hHprof (Or.inr ⟨b0, h⟩)
          · exact hHprof (Or.inl ⟨b0, h⟩)
      | inp z =>
          exact hnoChain Q H a b z ⟨hQ, hH, ⟨sQ, hfQ⟩, hlQ, hrQ, ⟨sH, hfH⟩,
            hW.imp (fun h => h) (fun h => h), honlyQ⟩
      | gate R =>
          obtain ⟨c, d, sR, hRl, _, _, _, hfR, hRr, honlyR⟩ := gate_W R rfl
          rcases hW with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · exact hnoPair H Q R a b c d
              ⟨hH, ⟨sH, hfH⟩, hl, hr, ⟨sQ, hfQ⟩, ⟨sR, hfR⟩, honlyQ, honlyR⟩ hQr hRr
          · exact hnoPair H R Q c d a b
              ⟨hH, ⟨sH, hfH⟩, hl, hr, ⟨sR, hfR⟩, ⟨sQ, hfQ⟩, honlyR, honlyQ⟩ hRr hQr
  | andLike α β γ =>
      cases W with
      | const b0 =>
          rcases hW with ⟨_, h⟩ | ⟨h, _⟩
          · exact hHprof (Or.inr ⟨b0, h⟩)
          · exact hHprof (Or.inl ⟨b0, h⟩)
      | inp z =>
          have hzH : (C.getD H GATE_DEFAULT).lhs = .inp z ∨
              (C.getD H GATE_DEFAULT).rhs = .inp z := by
            rcases hW with ⟨_, h⟩ | ⟨h, _⟩
            · exact Or.inr h
            · exact Or.inl h
          have hz : z < 6 := by
            rcases hzH with h | h
            · exact hHops.1 z h
            · exact hHops.2 z h
          have hQH : Q < H := gate_operand_lt hwf hH (reads_of_refsGateB hHQ)
          -- `z` is a leaf of `Q`: a triangle.
          by_cases hza : z = a
          · subst hza
            exact triangle_impossible hmin hH hQH honlyQ hW (Or.inl ⟨hlQ, hrQ⟩)
          by_cases hzb : z = b
          · subst hzb
            exact triangle_impossible hmin hH hQH honlyQ hW (Or.inr ⟨hlQ, hrQ⟩)
          -- `z` read twice: an AND reader of it has no private operand.
          by_cases hz2 : 2 ≤ inpOutDeg C z
          · exact KnuthDeadOperand.and_reader_operand_shared (m := 5) (by omega) hmin hno z hz hz2
              H hH α β γ (by rw [← getD_ops hH]; exact hfH) (by rw [← getD_ops hH]; exact hzH)
              Q hQ (by rw [← getD_ops hH]; exact reads_of_refsGateB hHQ) hQ1
          -- `z` read once: blocked by the parity `Q`.
          have hz1 : inpOutDeg C z = 1 := by
            have := inputs_live_of_lengthMinimal hmin hprof z hz
            omega
          obtain ⟨bb, hbb⟩ : ∃ bb, ((C.getD H GATE_DEFAULT).lhs = .gate Q ∧ bb = α) ∨
              ((C.getD H GATE_DEFAULT).rhs = .gate Q ∧ bb = β) := by
            rcases hW with ⟨h, _⟩ | ⟨_, h⟩
            · exact ⟨α, Or.inl ⟨h, rfl⟩⟩
            · exact ⟨β, Or.inr ⟨h, rfl⟩⟩
          exact KnuthSix.parity_blocker_false r hwf hmin.computes z hz (fun _ => False) H hH
            α β γ bb hfH Q hbb (fun q hq hread => by
              right
              apply Classical.byContradiction
              intro hqH
              have := KnuthInputAND.only_reader_getD hz1 hH hzH q hq hqH
              rw [refsInpB_of_reads hread] at this
              cases this)
            (fun _ _ _ hs _ => hs.elim) id id hQ hfQ ha hb hab hQr
      | gate R =>
          obtain ⟨c, d, sR, hRl, hc, hd, hcd, hfR, hRr, honlyR⟩ := gate_W R rfl
          have hcfg : XorPairUnderAnd C Q R H := ⟨hQ, hRl, hH, ⟨sQ, hfQ⟩, ⟨sR, hfR⟩,
            ⟨α, β, γ, hfH⟩, hW, honlyQ, honlyR⟩
          have hQR : Q ≠ R := fun h => hHnd (by
            rcases hW with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, h])
          have same_pair : KnuthMixedReaders.ReadsPair (C.getD R GATE_DEFAULT) a b → False :=
            fun hR' => six_pair_readers_false r hδ C hmin hlen ha hb hab hQ hRl
              hQR (by rw [← getD_ops hQ]; exact hQr) (by rw [← getD_ops hRl]; exact hR')
          have h52 : ∀ z a b : Nat, KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) z a →
              KnuthMixedReaders.ReadsPair (C.getD R GATE_DEFAULT) z b →
              z < 6 → a < 6 → b < 6 → z ≠ a → z ≠ b → a ≠ b → False :=
            fun z a b hQr' hRr' hz ha' hb' hza hzb hab' =>
              KnuthSix.no_intersecting_pair r hδ hmin hlen hcfg hQr' hRr' hz ha' hb' hza hzb hab'
          by_cases hac : a = c
          · subst hac
            by_cases hbd : b = d
            · subst hbd
              exact same_pair hRr
            · exact h52 a b d hQr hRr ha hb hd hab hcd hbd
          by_cases had : a = d
          · subst had
            by_cases hbc : b = c
            · subst hbc
              exact same_pair hRr.symm
            · exact h52 a b c hQr hRr.symm ha hb hc hab hac hbc
          by_cases hbc : b = c
          · subst hbc
            exact h52 b a d hQr.symm hRr hb ha hd (Ne.symm hab) hcd had
          by_cases hbd : b = d
          · subst hbd
            exact h52 b a c hQr.symm hRr.symm hb ha hc (Ne.symm hab) (Ne.symm hcd) hac
          exact KnuthSix.no_disjoint_pair r hδ hmin hlen hcfg hQr hRr ha hb hc hd hab hcd
            hac had hbc hbd

/-- **Lemma §3.** A twelve-gate counterexample has an input AND gate, a
private chain or a private pair of input XORs. -/
theorem height_lemma (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    (hnoAND : ∀ g, g < C.length → ∀ (a b cc : Bool) (i j : Nat),
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      (C.getD g GATE_DEFAULT).lhs = .inp i → (C.getD g GATE_DEFAULT).rhs = .inp j → False)
    (hnoChain : ∀ q p a b c, ¬ ChainAt C q p a b c)
    (hnoPair : ∀ p q q' a b c d, PairAt C p q q' →
      KnuthMixedReaders.ReadsPair (C.getD q GATE_DEFAULT) a b →
      KnuthMixedReaders.ReadsPair (C.getD q' GATE_DEFAULT) c d → False) : False :=
  height_lemma_of r hδ hmin hlen
    (fun g hg a b cc i j hfg hl hr _ _ => hnoAND g hg a b cc i j hfg hl hr)
    (fun _ R _ _ a' b' cc _ _ i j _ hR _ _ _ _ _ _ _ hfR hlR hrR _ =>
      hnoAND R hR a' b' cc i j hfR hlR hrR) hnoChain hnoPair

end KnuthSix
