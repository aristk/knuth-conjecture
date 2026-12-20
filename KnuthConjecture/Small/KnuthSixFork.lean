import KnuthConjecture.Small.KnuthSixLocal

set_option autoImplicit false
namespace KnuthSix
open KnuthMenu KnuthMenuLemmas KnuthCritTransfer KnuthHeightLemma
open L4GraphReducedMinimal L4ActualGraphCounts
open KnuthMixedReaders KnuthCritical KnuthShortenTrack

theorem six_no_menu (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {c : Circuit} (hlen : c.length ≤ 12) :
    ¬ MenuWitness 6 r c := by
  have hK : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  exact KnuthGeneral.no_menu_ih KnuthGeneral.kBelow_six (by omega)

theorem six_pair_readers_false (r : Nat) (hδ : (6 + r) % 3 ≠ 0)
    (c : Circuit) (hmin : LengthMinimalFor (MOD 3 r 6) c) (hlen : c.length ≤ 12)
    {i j : Nat} (hi : i < 6) (hj : j < 6) (hij : i ≠ j)
    {g h : Nat} (hg : g < c.length) (hh : h < c.length) (hgh : g ≠ h)
    (hpg : ReadsPair (c.get ⟨g, hg⟩) i j) (hph : ReadsPair (c.get ⟨h, hh⟩) i j) : False :=
  pair_readers_false (k := 4) (by omega) hmin (six_no_menu r hδ hlen) hi hj hij
    hg hh hgh hpg hph

theorem fix2_getD {C : Circuit} (b1 b2 : Bool) {q : Nat} (hq : q < C.length) :
    (KnuthPairRestrict.fix2 4 b1 b2 C).getD q GATE_DEFAULT =
      fixInputGate 4 b2 (fixInputGate 5 b1 (C.getD q GATE_DEFAULT)) := by
  show ((C.map (fixInputGate 5 b1)).map (fixInputGate 4 b2)).getD q GATE_DEFAULT = _
  rw [getD_map_gate _ _ (by simpa using hq), getD_map_gate _ C hq]

theorem fix2_refsGateB {C : Circuit} (b1 b2 : Bool) {q : Nat} (hq : q < C.length) (k : Nat) :
    refsGateB ((KnuthPairRestrict.fix2 4 b1 b2 C).getD q GATE_DEFAULT) k =
      refsGateB (C.getD q GATE_DEFAULT) k := by
  rw [fix2_getD b1 b2 hq, KnuthMenuLemmas.refsGateB_fixInputGate,
    KnuthMenuLemmas.refsGateB_fixInputGate]

theorem fix2_inp_const (b1 b2 : Bool) {i : Nat} (hi : i = 4 ∨ i = 5) :
    ∃ b, fixInputWire 4 b2 (fixInputWire 5 b1 (.inp i)) = .const b := by
  rcases hi with rfl | rfl
  · exact ⟨b2, by simp [fixInputWire]⟩
  · exact ⟨b1, by simp [fixInputWire]⟩

theorem fix2_const_operand {C : Circuit} (b1 b2 : Bool) {q i : Nat} (hq : q < C.length)
    (hi : i = 4 ∨ i = 5)
    (hr : (C.getD q GATE_DEFAULT).lhs = .inp i ∨ (C.getD q GATE_DEFAULT).rhs = .inp i) :
    (∃ b, ((KnuthPairRestrict.fix2 4 b1 b2 C).get ⟨q, by simpa using hq⟩).lhs = .const b) ∨
      (∃ b, ((KnuthPairRestrict.fix2 4 b1 b2 C).get ⟨q, by simpa using hq⟩).rhs = .const b) := by
  rw [← getD_eq_get_of_lt (KnuthPairRestrict.fix2 4 b1 b2 C) q (by simpa using hq) GATE_DEFAULT,
    fix2_getD b1 b2 hq]
  obtain ⟨b, hb⟩ := fix2_inp_const b1 b2 hi
  rcases hr with h | h
  · exact Or.inl ⟨b, by show fixInputWire 4 b2 (fixInputWire 5 b1 _) = _; rw [h]; exact hb⟩
  · exact Or.inr ⟨b, by show fixInputWire 4 b2 (fixInputWire 5 b1 _) = _; rw [h]; exact hb⟩

theorem fix2_reader_const {C : Circuit} (hwf : WFFrom 0 C) (b1 b2 : Bool) {k t i : Nat}
    (ht : t < C.length) (hi : i = 4 ∨ i = 5)
    (htk : refsGateB (C.getD t GATE_DEFAULT) k = true)
    (hti : refsInpB (C.getD t GATE_DEFAULT) i = true) {v : Bool}
    (hv : ∀ x, (runCircuitAux x [] (KnuthPairRestrict.fix2 4 b1 b2 C)).getD k false = v) :
    ∃ v', ∀ x, (runCircuitAux x [] (KnuthPairRestrict.fix2 4 b1 b2 C)).getD t false = v' := by
  have hwf1 := KnuthPairRestrict.WFFrom_fix2 4 b1 b2 C hwf
  have ht1 : t < (KnuthPairRestrict.fix2 4 b1 b2 C).length := by simpa using ht
  obtain ⟨b, hb⟩ := fix2_inp_const b1 b2 hi
  have hgw : ∀ w, w = Wire.gate k → ∀ x,
      getWire x (runCircuitAux x [] (KnuthPairRestrict.fix2 4 b1 b2 C))
        (fixInputWire 4 b2 (fixInputWire 5 b1 w)) = v := by
    intro w hw x
    rw [hw]
    exact hv x
  have hiw : ∀ w, w = Wire.inp i → ∀ x,
      getWire x (runCircuitAux x [] (KnuthPairRestrict.fix2 4 b1 b2 C))
        (fixInputWire 4 b2 (fixInputWire 5 b1 w)) = b := by
    intro w hw x
    rw [hw, hb]
    rfl
  rcases reads_of_refsGateB htk with hk | hk <;> rcases reads_of_refsInpB hti with hj | hj
  · rw [hk] at hj
    cases hj
  · exact ⟨_, const_of_operands hwf1 ht1 (by rw [fix2_getD b1 b2 ht]; exact hgw _ hk)
      (by rw [fix2_getD b1 b2 ht]; exact hiw _ hj)⟩
  · exact ⟨_, const_of_operands hwf1 ht1 (by rw [fix2_getD b1 b2 ht]; exact hiw _ hj)
      (by rw [fix2_getD b1 b2 ht]; exact hgw _ hk)⟩
  · rw [hk] at hj
    cases hj

theorem fix2_const_not_last {r : Nat} {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (b1 b2 : Bool) {k : Nat} (hk : k < C.length) {v : Bool}
    (hv : ∀ x, (runCircuitAux x [] (KnuthPairRestrict.fix2 4 b1 b2 C)).getD k false = v) :
    k + 1 < C.length := by
  apply Nat.lt_of_le_of_ne (by omega)
  intro he
  obtain ⟨x, hx⟩ := MOD3_not_const (r + 2 * bn b1 + 2 * bn b2) 4 (by omega) v
  apply hx
  rw [← KnuthPairRestrict.fix2_computes (k := 4) hmin.computes b1 b2 x,
    output_eq_getD_last _ x (by simp; omega), KnuthPairRestrict.fix2_length,
    show C.length - 1 = k by omega]
  exact hv x

theorem exit_of_const2 {r : Nat} {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (b1 b2 : Bool) :
    ∀ fuel k, C.length - k ≤ fuel → k < C.length →
      (∃ v, ∀ x, (runCircuitAux x [] (KnuthPairRestrict.fix2 4 b1 b2 C)).getD k false = v) →
      ∃ t k', k ≤ k' ∧ k' < t ∧ t < C.length ∧
        refsGateB (C.getD t GATE_DEFAULT) k' = true ∧
        (∃ v, ∀ x, (runCircuitAux x [] (KnuthPairRestrict.fix2 4 b1 b2 C)).getD k' false = v) ∧
        refsInpB (C.getD t GATE_DEFAULT) 4 = false ∧ refsInpB (C.getD t GATE_DEFAULT) 5 = false
  | 0, k, hf, hk, _ => by omega
  | fuel + 1, k, hf, hk, ⟨v, hv⟩ => by
      have hwf := hmin.wf
      have hint := fix2_const_not_last hmin b1 b2 hk hv
      obtain ⟨t, ht, htk⟩ :=
        L4R4ConeANDResidualClosed.exists_reader_of_pos (gates_live_of_lengthMinimal hmin k hint)
      have hkt : k < t := gate_operand_lt hwf ht (reads_of_refsGateB htk)
      have step : ∀ i, i = 4 ∨ i = 5 → refsInpB (C.getD t GATE_DEFAULT) i = true →
          ∃ t k', k ≤ k' ∧ k' < t ∧ t < C.length ∧
            refsGateB (C.getD t GATE_DEFAULT) k' = true ∧
            (∃ v, ∀ x, (runCircuitAux x [] (KnuthPairRestrict.fix2 4 b1 b2 C)).getD k' false = v) ∧
            refsInpB (C.getD t GATE_DEFAULT) 4 = false ∧
            refsInpB (C.getD t GATE_DEFAULT) 5 = false := by
        intro i hi hti
        obtain ⟨t', k', hk', ht'k', ht', hr', hc', h3', h4'⟩ := exit_of_const2 hmin b1 b2 fuel t
          (by omega) ht (fix2_reader_const hwf b1 b2 ht hi htk hti hv)
        exact ⟨t', k', by omega, ht'k', ht', hr', hc', h3', h4'⟩
      by_cases h3 : refsInpB (C.getD t GATE_DEFAULT) 4 = true
      · exact step 4 (Or.inl rfl) h3
      by_cases h4 : refsInpB (C.getD t GATE_DEFAULT) 5 = true
      · exact step 5 (Or.inr rfl) h4
      exact ⟨t, k, Nat.le_refl k, hkt, ht, htk, ⟨v, hv⟩, by simpa using h3, by simpa using h4⟩

theorem disjoint_fix_last (r : Nat) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hno : ¬ MenuWitness 6 r C) {Q R H S3 S4 : Nat}
    (hcfg : AndOverPair C Q R H)
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) 4 5) (hQR : Q ≠ R)
    (hS3 : S3 < C.length)
    (hS3r : (C.getD S3 GATE_DEFAULT).lhs = .inp 4 ∨ (C.getD S3 GATE_DEFAULT).rhs = .inp 4)
    (hS4 : S4 < C.length)
    (hS4r : (C.getD S4 GATE_DEFAULT).lhs = .inp 5 ∨ (C.getD S4 GATE_DEFAULT).rhs = .inp 5)
    (hS3Q : S3 ≠ Q) (hS4Q : S4 ≠ Q) (hS34 : S3 ≠ S4) (hS3R : S3 ≠ R) (hS4R : S4 ≠ R) :
    False := by
  have hwf := hmin.wf
  obtain ⟨sQ, hfQ⟩ := hcfg.xorQ
  obtain ⟨α, β, γ, hfH⟩ := hcfg.andH
  have hQ := hcfg.hQ
  have hH := hcfg.hH
  obtain ⟨hQH, hRH⟩ := hcfg.lt_H hwf
  obtain ⟨bb, hbb⟩ : ∃ bb, ((C.getD H GATE_DEFAULT).lhs = .gate Q ∧ bb = α) ∨
      ((C.getD H GATE_DEFAULT).rhs = .gate Q ∧ bb = β) := by
    rcases hcfg.ops with ⟨h, _⟩ | ⟨_, h⟩
    · exact ⟨α, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨β, Or.inr ⟨h, rfl⟩⟩
  have hsb : sQ ≠ bb := by
    intro he
    refine KnuthMixedReaders.input_xor_reader_not_blocked (k := 4) (by omega) hmin hno
      (i := 4) (j := 5) (by omega) (by omega) (by omega) hQ sQ
      (by rw [← getD_ops hQ]; exact hfQ) (by rw [← getD_ops hQ]; exact hQr) H hH α β γ
      (by rw [← getD_ops hH]; exact hfH) ?_
    rw [← getD_ops hH]
    rcases hbb with ⟨h, hb⟩ | ⟨h, hb⟩
    · exact Or.inl ⟨h, he.trans hb⟩
    · exact Or.inr ⟨h, he.trans hb⟩
  -- Fix `x₄ := 1`, `x₃ := 0`.
  let c1 := KnuthPairRestrict.fix2 4 true false C
  have hwf1 : WFFrom 0 c1 := KnuthPairRestrict.WFFrom_fix2 4 true false C hwf
  have hlen1 : c1.length = C.length := KnuthPairRestrict.fix2_length 4 true false C
  have e3 : fixInputWire 4 false (fixInputWire 5 true (.inp 4)) = .const false := by
    simp [fixInputWire]
  have e4 : fixInputWire 4 false (fixInputWire 5 true (.inp 5)) = .const true := by
    simp [fixInputWire]
  have hvQ : ∀ x, (runCircuitAux x [] c1).getD Q false = bb := by
    intro x
    rw [gate_value hwf1 (by omega) x, fix2_getD true false hQ]
    show evalGate (C.getD Q GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 4 false (fixInputWire 5 true (C.getD Q GATE_DEFAULT).lhs)))
      (getWire x _ (fixInputWire 4 false (fixInputWire 5 true (C.getD Q GATE_DEFAULT).rhs))) = _
    rw [hfQ]
    revert hsb
    rcases hQr with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr, e3, e4] <;>
      cases sQ <;> cases bb <;> intro hsb <;> first | rfl | exact absurd rfl hsb
  have hvH : ∀ x, (runCircuitAux x [] c1).getD H false = γ := by
    intro x
    rw [gate_value hwf1 (by omega) x, fix2_getD true false hH]
    show evalGate (C.getD H GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 4 false (fixInputWire 5 true (C.getD H GATE_DEFAULT).lhs)))
      (getWire x _ (fixInputWire 4 false (fixInputWire 5 true (C.getD H GATE_DEFAULT).rhs))) = _
    rw [hfH]
    rcases hbb with ⟨h, hb⟩ | ⟨h, hb⟩
    · rw [h]
      show evalGate _ ((runCircuitAux x [] c1).getD Q false) _ = _
      rw [hvQ x, hb]
      simp [evalGate]
    · rw [h]
      show evalGate _ _ ((runCircuitAux x [] c1).getD Q false) = _
      rw [hvQ x, hb]
      simp [evalGate]
  have hHlast : H + 1 < C.length := fix2_const_not_last hmin true false hH hvH
  obtain ⟨E, k', hHk', hk'E, hE, hEk', ⟨v', hv'⟩, hE3, hE4⟩ :=
    exit_of_const2 hmin true false C.length H (by omega) hH ⟨γ, hvH⟩
  -- Constify `H` and the dead `R`.
  let val : Nat → Bool := fun _ => γ
  have hP : KnuthConstify.Admissible [H, R] val c1 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · rw [hp]
      exact Or.inl hvH
    · refine Or.inr (fun q hq hread => ?_)
      have hqC : q < C.length := by omega
      have hq' : refsGateB (c1.getD q GATE_DEFAULT) p = true := by
        rw [getD_eq_get_of_lt c1 q hq]
        rcases hread with h | h
        · exact KnuthCritical.refsGateB_of_lhs h
        · exact KnuthCritical.refsGateB_of_rhs h
      rw [fix2_refsGateB true false hqC, hp] at hq'
      rw [hcfg.onlyR q hqC hq']
      simp
  have hkeep : KnuthConstify.Keep [H, R] val c1 k' := by
    by_cases hk'H : k' = H
    · right
      intro x
      rw [hk'H]
      exact hvH x
    · left
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hk'H, by omega⟩
  -- Distinct positions.
  have hQ3 : refsInpB (C.getD Q GATE_DEFAULT) 4 = true := refsInpB_of_reads hQr.reads_left
  have hS33 : refsInpB (C.getD S3 GATE_DEFAULT) 4 = true := refsInpB_of_reads hS3r
  have hS44 : refsInpB (C.getD S4 GATE_DEFAULT) 5 = true := refsInpB_of_reads hS4r
  have hHinp : ∀ i, ¬ ((C.getD H GATE_DEFAULT).lhs = .inp i ∨
      (C.getD H GATE_DEFAULT).rhs = .inp i) := by
    intro i hi
    rcases hcfg.ops with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hi with h | h
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
  have hHS3 : H ≠ S3 := fun he => hHinp 4 (by rw [he]; exact hS3r)
  have hHS4 : H ≠ S4 := fun he => hHinp 5 (by rw [he]; exact hS4r)
  have hQE : Q ≠ E := fun he => by rw [he, hE3] at hQ3; cases hQ3
  have hS3E : S3 ≠ E := fun he => by rw [he, hE3] at hS33; cases hS33
  have hS4E : S4 ≠ E := fun he => by rw [he, hE4] at hS44; cases hS44
  have hK : knuthK (4 + 2) r ≤ 2 + 4 + knuthK 4 (r + 2 * bn true + 2 * bn false) := by
    have e1 : bn true = 1 := rfl
    have e0 : bn false = 0 := rfl
    rw [e1, e0]
    unfold knuthK knuthDelta
    split <;> split <;> omega
  refine hno (KnuthPairRestrict.fix2_constify_witness (k := 4) (by omega) hwf hmin.computes
    true false [H, R] val hP (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      omega) (by omega)
    (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
    [Q, S3, S4, E] (by simp; omega) (fun q hq => ?_)
    (by simp only [List.length_cons, List.length_nil]; omega))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  have hnP : ∀ q, q ≠ H → q ≠ R → q ∉ [H, R] := by
    intro q h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h1, h2⟩
  rcases hq with rfl | rfl | rfl | rfl
  · refine ⟨hQ, KnuthConstify.constify_degen_const val hwf1 (by omega)
      (hnP _ (by omega) hQR) ?_⟩
    exact fix2_const_operand true false hQ (Or.inl rfl) hQr.reads_left
  · refine ⟨hS3, KnuthConstify.constify_degen_const val hwf1 (by omega)
      (hnP _ (Ne.symm hHS3) hS3R) ?_⟩
    exact fix2_const_operand true false hS3 (Or.inl rfl) hS3r
  · refine ⟨hS4, KnuthConstify.constify_degen_const val hwf1 (by omega)
      (hnP _ (Ne.symm hHS4) hS4R) ?_⟩
    exact fix2_const_operand true false hS4 (Or.inr rfl) hS4r
  · refine ⟨hE, constify_degen_reads_const hwf1 hP (by omega) hkeep hv' (by omega)
      (hnP _ (by omega) (by omega)) ?_⟩
    have := fix2_refsGateB true false hE k'
    rw [hEk'] at this
    rw [← getD_eq_get_of_lt c1 q (by omega)]
    exact reads_of_refsGateB this

theorem no_disjoint_pair (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) {Q R H a b c d : Nat}
    (hcfg : XorPairUnderAnd C Q R H)
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b)
    (hRr : KnuthMixedReaders.ReadsPair (C.getD R GATE_DEFAULT) c d)
    (ha : a < 6) (hb : b < 6) (hc : c < 6) (hd : d < 6) (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : False := by
  have hprof := MOD3_profile r 6 (by omega)
  have hRnot : ∀ i, (i = a ∨ i = b) → ¬ ((C.getD R GATE_DEFAULT).lhs = .inp i ∨
      (C.getD R GATE_DEFAULT).rhs = .inp i) := by
    intro i hi hread
    rcases hRr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hread with h | h
    · rw [h1] at h; cases h; omega
    · rw [h2] at h; cases h; omega
    · rw [h1] at h; cases h; omega
    · rw [h2] at h; cases h; omega
  have hRQ : R ≠ Q := by
    intro he
    apply hRnot a (Or.inl rfl)
    rw [he]
    exact hQr.reads_left
  have deg2 : ∀ i e, KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) i e → i < 6 →
      2 ≤ inpOutDeg C i := by
    intro i e hQi hi
    apply Classical.byContradiction
    intro h2
    have := inputs_live_of_lengthMinimal hmin hprof i hi
    exact leaf_once_false r hmin hcfg hQi hRr hi hc hd hcd hRQ (by omega)
  obtain ⟨Sa, hSa, hSaQ, hSar⟩ := KnuthInputAND.other_input_reader (p := Q) (deg2 a b hQr ha)
  obtain ⟨Sb, hSb, hSbQ, hSbr⟩ :=
    KnuthInputAND.other_input_reader (p := Q) (deg2 b a hQr.symm hb)
  rw [← getD_ops hSa] at hSar
  rw [← getD_ops hSb] at hSbr
  have hSab : Sa ≠ Sb := by
    intro he
    rw [← he] at hSbr
    have hpair : KnuthMixedReaders.ReadsPair (C.getD Sa GATE_DEFAULT) a b := by
      rcases hSar with h1 | h1 <;> rcases hSbr with h2 | h2
      · rw [h1] at h2; cases h2; exact absurd rfl hab
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · rw [h1] at h2; cases h2; exact absurd rfl hab
    exact six_pair_readers_false r hδ C hmin hlen ha hb hab hcfg.hQ hSa
      (Ne.symm hSaQ) (by rw [← getD_ops hcfg.hQ]; exact hQr) (by rw [← getD_ops hSa]; exact hpair)
  have hSaR : Sa ≠ R := fun he => hRnot a (Or.inl rfl) (by rw [← he]; exact hSar)
  have hSbR : Sb ≠ R := fun he => hRnot b (Or.inr rfl) (by rw [← he]; exact hSbr)
  obtain ⟨σ, D, dmin, dlen, dback, hσa, hσb, dget⟩ :=
    KnuthMixedReaders.exists_pair_last (k := 4) hmin (by omega : a < 4 + 2)
      (by omega : b < 4 + 2) hab
  have hσb4 : σ b = 5 := hσb
  have hgetD : ∀ p, p < C.length →
      D.getD p GATE_DEFAULT = relabelGate σ (C.getD p GATE_DEFAULT) := by
    intro p hp
    rw [getD_eq_get_of_lt D p (by omega), getD_eq_get_of_lt C p hp, dget p hp (by omega)]
  have hQD : KnuthMixedReaders.ReadsPair (D.getD Q GATE_DEFAULT) 4 5 := by
    rw [hgetD Q hcfg.hQ]
    have := hQr.relabel σ
    rwa [hσa, hσb4] at this
  exact disjoint_fix_last r dmin (fun hw => six_no_menu r hδ hlen (dback hw))
    (hcfg.toAndOverPair.transport σ dlen hgetD) hQD (Ne.symm hRQ) (by omega)
    (by rw [hgetD Sa hSa]; exact KnuthMixedReaders.relabel_reads_inp hσa hSar) (by omega)
    (by rw [hgetD Sb hSb]; exact KnuthMixedReaders.relabel_reads_inp hσb4 hSbr)
    hSaQ hSbQ hSab hSaR hSbR

end KnuthSix
