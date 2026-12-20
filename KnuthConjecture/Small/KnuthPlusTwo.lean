import KnuthConjecture.Small.KnuthMixedReaders

set_option autoImplicit false
namespace KnuthPlusTwo
open KnuthMenu KnuthMenuLemmas KnuthBlockedReaders KnuthDoubleBlocked KnuthMixedReaders
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- Constant after fixing input `m` to `bb`. -/
def ConstAt (m : Nat) (bb : Bool) (c : Circuit) (k : Nat) : Prop :=
  ∃ v, ∀ x, (runCircuitAux x [] (fixInput m bb c)).getD k false = v

theorem mem_inpReaders_iff {c : Circuit} {m q : Nat} :
    q ∈ inpReaders c m ↔ q < c.length ∧ refsInpB (c.getD q GATE_DEFAULT) m = true := by
  unfold inpReaders
  rw [List.mem_filter, List.mem_range]

/-- A reader of a constant gate degenerates after the fixation. -/
theorem degen_of_reads_const {m : Nat} {c : Circuit} (hwf : WFFrom 0 c) (bb : Bool)
    {k t : Nat} (ht : t < c.length) (hk : ConstAt m bb c k)
    (hread : refsGateB (c.getD t GATE_DEFAULT) k = true) :
    DegenAllX (fixInput m bb c) t := by
  obtain ⟨v, hv⟩ := hk
  exact cascade_degenAllX _ (WFFrom_fixInput 0 m bb c hwf) k v hv t (by simpa using ht)
    (fix_reads_gate bb ht (reads_gate_of_refs ht hread))

/-- A reader of the fixed input and of a constant gate is constant. -/
theorem const_of_reads_input_const {m : Nat} {c : Circuit} (hwf : WFFrom 0 c) (bb : Bool)
    {k t : Nat} (ht : t < c.length) (hk : ConstAt m bb c k)
    (hkt : refsGateB (c.getD t GATE_DEFAULT) k = true)
    (htm : refsInpB (c.getD t GATE_DEFAULT) m = true) : ConstAt m bb c t := by
  obtain ⟨v, hv⟩ := hk
  have hg := reads_gate_of_refs ht hkt
  have hi : (c.get ⟨t, ht⟩).lhs = .inp m ∨ (c.get ⟨t, ht⟩).rhs = .inp m := by
    rw [getD_eq_get_of_lt c t ht] at htm
    simpa only [refsInpB, Bool.or_eq_true, beq_iff_eq] using htm
  have hpair : ((c.get ⟨t, ht⟩).lhs = .inp m ∧ (c.get ⟨t, ht⟩).rhs = .gate k) ∨
      ((c.get ⟨t, ht⟩).lhs = .gate k ∧ (c.get ⟨t, ht⟩).rhs = .inp m) := by
    rcases hi with hl | hr <;> rcases hg with hl' | hr'
    · rw [hl] at hl'; cases hl'
    · exact Or.inl ⟨hl, hr'⟩
    · exact Or.inr ⟨hl', hr⟩
    · rw [hr] at hr'; cases hr'
  exact fixed_reader_const hwf bb ht hpair v hv

/-- **Exit.** From a constant gate, constant propagation inside `N` reaches
a later gate outside `N` that degenerates. -/
theorem exit_of_const {r m : Nat} {c : Circuit} (hm : 2 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c) (bb : Bool) :
    ∀ fuel k, c.length - k ≤ fuel → k < c.length → ConstAt m bb c k →
      ∃ t, k < t ∧ t < c.length ∧ t ∉ inpReaders c m ∧ DegenAllX (fixInput m bb c) t
  | 0, k, hf, hk, _ => by omega
  | fuel + 1, k, hf, hk, hc => by
      have hwf := hmin.wf
      obtain ⟨v, hv⟩ := hc
      have hint := constant_not_last hm hmin.computes bb hk v hv
      obtain ⟨t, ht, htk⟩ := exists_reader_of_pos (gates_live_of_lengthMinimal hmin k hint)
      have hkt : k < t := lt_of_reads_gate hwf ht (reads_gate_of_refs ht htk)
      by_cases hN : t ∈ inpReaders c m
      · have htm := (mem_inpReaders_iff.mp hN).2
        have hct := const_of_reads_input_const hwf bb ht ⟨v, hv⟩ htk htm
        obtain ⟨t', htt', ht', hN', hd'⟩ := exit_of_const hm hmin bb fuel t (by omega) ht hct
        exact ⟨t', by omega, ht', hN', hd'⟩
      · exact ⟨t, hkt, ht, hN, degen_of_reads_const hwf bb ht ⟨v, hv⟩ htk⟩

/-- **Two exits** from two constant readers of the fixed input. -/
theorem two_exits {r m : Nat} {c : Circuit} (hm : 2 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c) (bb : Bool) :
    ∀ fuel k1 k2, (c.length - k1) * (c.length + 1) + (c.length - k2) ≤ fuel →
      k1 < k2 → k2 < c.length → k1 ∈ inpReaders c m → k2 ∈ inpReaders c m →
      ConstAt m bb c k1 → ConstAt m bb c k2 →
      ∃ t1 t2, t1 ≠ t2 ∧ t1 < c.length ∧ t2 < c.length ∧
        t1 ∉ inpReaders c m ∧ t2 ∉ inpReaders c m ∧
        DegenAllX (fixInput m bb c) t1 ∧ DegenAllX (fixInput m bb c) t2
  | 0, k1, k2, hf, h12, hk2, _, _, _, _ => by
      have : 0 < (c.length - k1) * (c.length + 1) := Nat.mul_pos (by omega) (by omega)
      omega
  | fuel + 1, k1, k2, hf, h12, hk2, hN1, hN2, hc1, hc2 => by
      have hwf := hmin.wf
      have hk1 : k1 < c.length := by omega
      have hm1 := (mem_inpReaders_iff.mp hN1).2
      have hm2 := (mem_inpReaders_iff.mp hN2).2
      by_cases hA : ∃ t, t < c.length ∧ refsGateB (c.getD t GATE_DEFAULT) k1 = true ∧
          t ∉ inpReaders c m
      · obtain ⟨t, ht, htk1, htN⟩ := hA
        have hd1 := degen_of_reads_const hwf bb ht hc1 htk1
        by_cases hA1 : ∃ t2, t2 < c.length ∧ refsGateB (c.getD t2 GATE_DEFAULT) k2 = true ∧
            t2 ∉ inpReaders c m ∧ t2 ≠ t
        · obtain ⟨t2, ht2, htk2, ht2N, hne⟩ := hA1
          exact ⟨t, t2, Ne.symm hne, ht, ht2, htN, ht2N, hd1,
            degen_of_reads_const hwf bb ht2 hc2 htk2⟩
        · by_cases hA2 : ∃ t2, t2 < c.length ∧ refsGateB (c.getD t2 GATE_DEFAULT) k2 = true ∧
              t2 ∈ inpReaders c m
          · obtain ⟨t2, ht2, htk2, ht2N⟩ := hA2
            have hk2t2 : k2 < t2 := lt_of_reads_gate hwf ht2 (reads_gate_of_refs ht2 htk2)
            have hct2 := const_of_reads_input_const hwf bb ht2 hc2 htk2
              (mem_inpReaders_iff.mp ht2N).2
            have hmeas : (c.length - k1) * (c.length + 1) + (c.length - t2) ≤ fuel := by omega
            exact two_exits hm hmin bb fuel k1 t2 hmeas (by omega) ht2 hN1 ht2N hc1 hct2
          · -- `t` is the only reader of `k2`; it reads two constants.
            obtain ⟨v2, hv2⟩ := hc2
            have hint2 := constant_not_last hm hmin.computes bb hk2 v2 hv2
            obtain ⟨u, hu, huk2⟩ := exists_reader_of_pos (gates_live_of_lengthMinimal hmin k2 hint2)
            have hut : u = t := by
              apply Classical.byContradiction
              intro hne
              by_cases huN : u ∈ inpReaders c m
              · exact hA2 ⟨u, hu, huk2, huN⟩
              · exact hA1 ⟨u, hu, huk2, huN, hne⟩
            subst hut
            obtain ⟨v1, hv1⟩ := hc1
            obtain ⟨vt, hvt⟩ := two_const_reader_const (WFFrom_fixInput 0 m bb c hwf)
              (by simpa using hu) (show k1 ≠ k2 by omega) (fix_reader bb hu htk1)
              (fix_reader bb hu huk2) v1 v2 hv1 hv2
            obtain ⟨t', htt', ht', ht'N, hd'⟩ :=
              exit_of_const hm hmin bb c.length u (by omega) hu ⟨vt, hvt⟩
            exact ⟨u, t', by omega, hu, ht', htN, ht'N, Or.inl ⟨vt, hvt⟩, hd'⟩
      · -- Every reader of `k1` reads the input as well.
        have hall : ∀ t, t < c.length → refsGateB (c.getD t GATE_DEFAULT) k1 = true →
            t ∈ inpReaders c m := by
          intro t ht htk
          apply Classical.byContradiction
          intro hN
          exact hA ⟨t, ht, htk, hN⟩
        obtain ⟨v1, hv1⟩ := hc1
        have hint1 := constant_not_last hm hmin.computes bb hk1 v1 hv1
        have hpos := gates_live_of_lengthMinimal hmin k1 hint1
        by_cases hone : gateOutDeg c k1 = 1
        · obtain ⟨t, ht, htk⟩ := exists_reader_of_pos hpos
          have hti := private_reader_no_shared_input hmin ht hone htk hm1
          rw [(mem_inpReaders_iff.mp (hall t ht htk)).2] at hti
          contradiction
        · obtain ⟨t1, ht1, ht1k, t2, ht2, ht2k, hne⟩ :
              ∃ t1, t1 < c.length ∧ refsGateB (c.getD t1 GATE_DEFAULT) k1 = true ∧
                ∃ t2, t2 < c.length ∧ refsGateB (c.getD t2 GATE_DEFAULT) k1 = true ∧ t1 ≠ t2 := by
            obtain ⟨t1, ht1, ht1k⟩ := exists_reader_of_pos hpos
            obtain ⟨t2, ht2, ht2k, hne⟩ := other_reader_of_branch (h := t1) (show 2 ≤ gateOutDeg c k1 by omega)
            exact ⟨t1, ht1, ht1k, t2, ht2, ht2k, Ne.symm hne⟩
          have hN1' := hall t1 ht1 ht1k
          have hN2' := hall t2 ht2 ht2k
          have hc1' := const_of_reads_input_const hwf bb ht1 ⟨v1, hv1⟩ ht1k
            (mem_inpReaders_iff.mp hN1').2
          have hc2' := const_of_reads_input_const hwf bb ht2 ⟨v1, hv1⟩ ht2k
            (mem_inpReaders_iff.mp hN2').2
          have hlt1 : k1 < t1 := lt_of_reads_gate hwf ht1 (reads_gate_of_refs ht1 ht1k)
          have hlt2 : k1 < t2 := lt_of_reads_gate hwf ht2 (reads_gate_of_refs ht2 ht2k)
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · have hmeas : (c.length - t1) * (c.length + 1) + (c.length - t2) ≤ fuel := by
              have : (c.length - t1) * (c.length + 1) + (c.length + 1) ≤
                  (c.length - k1) * (c.length + 1) := by
                rw [← Nat.succ_mul]
                exact Nat.mul_le_mul_right _ (by omega)
              omega
            exact two_exits hm hmin bb fuel t1 t2 hmeas h ht2 hN1' hN2' hc1' hc2'
          · have hmeas : (c.length - t2) * (c.length + 1) + (c.length - t1) ≤ fuel := by
              have : (c.length - t2) * (c.length + 1) + (c.length + 1) ≤
                  (c.length - k1) * (c.length + 1) := by
                rw [← Nat.succ_mul]
                exact Nat.mul_le_mul_right _ (by omega)
              omega
            exact two_exits hm hmin bb fuel t2 t1 hmeas h ht1 hN2' hN1' hc2' hc1'

/-- **`d + 2`.** Two readers of input `m` made constant by one fixation give
all `d` readers plus two further degenerate gates. -/
theorem readers_plus_two {r m : Nat} {c : Circuit} (hm : 2 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c) (bb : Bool)
    {g h : Nat} (hg : g < c.length) (hh : h < c.length) (hgh : g ≠ h)
    (hgm : refsInpB (c.getD g GATE_DEFAULT) m = true)
    (hhm : refsInpB (c.getD h GATE_DEFAULT) m = true)
    (hcg : ConstAt m bb c g) (hch : ConstAt m bb c h) :
    ∃ S : List Nat, S.Nodup ∧ S.length = inpOutDeg c m + 2 ∧
      ∀ q ∈ S, q < c.length ∧ DegenAllX (fixInput m bb c) q := by
  have hwf := hmin.wf
  have hgN : g ∈ inpReaders c m := mem_inpReaders_iff.mpr ⟨hg, hgm⟩
  have hhN : h ∈ inpReaders c m := mem_inpReaders_iff.mpr ⟨hh, hhm⟩
  obtain ⟨t1, t2, hne, ht1, ht2, ht1N, ht2N, hd1, hd2⟩ : ∃ t1 t2, t1 ≠ t2 ∧ t1 < c.length ∧
      t2 < c.length ∧ t1 ∉ inpReaders c m ∧ t2 ∉ inpReaders c m ∧
      DegenAllX (fixInput m bb c) t1 ∧ DegenAllX (fixInput m bb c) t2 := by
    rcases Nat.lt_or_gt_of_ne hgh with hlt | hlt
    · exact two_exits hm hmin bb _ g h (Nat.le_refl _) hlt hh hgN hhN hcg hch
    · exact two_exits hm hmin bb _ h g (Nat.le_refl _) hlt hg hhN hgN hch hcg
  refine ⟨inpReaders c m ++ [t1, t2], ?_, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨inpReaders_nodup c m, by simp [hne], ?_⟩
    intro a ha b hb hab
    subst hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ht1N ha
    · exact ht2N ha
  · simp [inpReaders_length]
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨hql, href⟩ := mem_inpReaders hq
      exact ⟨hql, fixInput_degenAllX m bb c hwf q hql href⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨ht1, hd1⟩
      · exact ⟨ht2, hd2⟩

end KnuthPlusTwo
