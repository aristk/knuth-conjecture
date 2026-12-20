import KnuthConjecture.Small.KnuthSixCases

set_option autoImplicit false
namespace KnuthSixProfile
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma KnuthInputAndBranch KnuthSixInputAnd
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- A side `S = x ⊕ R` reads no input but `x`. -/
theorem side_reads {C : Circuit} {S x R j : Nat}
    (hSo : ((C.getD S GATE_DEFAULT).lhs = .inp x ∧ (C.getD S GATE_DEFAULT).rhs = .gate R) ∨
      ((C.getD S GATE_DEFAULT).lhs = .gate R ∧ (C.getD S GATE_DEFAULT).rhs = .inp x))
    (hj : (C.getD S GATE_DEFAULT).lhs = .inp j ∨ (C.getD S GATE_DEFAULT).rhs = .inp j) :
    j = x := by
  rcases hSo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj with h | h
  · rw [h1] at h; cases h; rfl
  · rw [h2] at h; cases h
  · rw [h1] at h; cases h
  · rw [h2] at h; cases h; rfl

/-- A side `S = x ⊕ R` reads no gate but `R`. -/
theorem side_gate {C : Circuit} {S x R k : Nat}
    (hSo : ((C.getD S GATE_DEFAULT).lhs = .inp x ∧ (C.getD S GATE_DEFAULT).rhs = .gate R) ∨
      ((C.getD S GATE_DEFAULT).lhs = .gate R ∧ (C.getD S GATE_DEFAULT).rhs = .inp x))
    (hk : (C.getD S GATE_DEFAULT).lhs = .gate k ∨ (C.getD S GATE_DEFAULT).rhs = .gate k) :
    k = R := by
  rcases hSo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hk with h | h
  · rw [h1] at h; cases h
  · rw [h2] at h; cases h; rfl
  · rw [h1] at h; cases h; rfl
  · rw [h2] at h; cases h

/-- A gate reading two inputs is not a gate with a gate operand. -/
theorem pair_ne_gate {C : Circuit} {p q i j U : Nat}
    (hp : KnuthMixedReaders.ReadsPair (C.getD p GATE_DEFAULT) i j)
    (hq : (C.getD q GATE_DEFAULT).lhs = .gate U ∨ (C.getD q GATE_DEFAULT).rhs = .gate U) :
    p ≠ q := by
  intro he
  rw [he] at hp
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq with h3 | h3
  · rw [h1] at h3; cases h3
  · rw [h2] at h3; cases h3
  · rw [h1] at h3; cases h3
  · rw [h2] at h3; cases h3

theorem exists_inp_reader {C : Circuit} {i : Nat} (hd : 0 < inpOutDeg C i) :
    ∃ q, q < C.length ∧
      ((C.getD q GATE_DEFAULT).lhs = .inp i ∨ (C.getD q GATE_DEFAULT).rhs = .inp i) := by
  unfold inpOutDeg at hd
  obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos hd
  obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq
  exact ⟨q, List.mem_range.mp hq1, KnuthCritTransfer.reads_of_refsInpB hq2⟩

theorem exists_min_of (p : Nat → Prop) : ∀ n, p n → ∃ m, p m ∧ ∀ k, k < m → ¬ p k := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro hn
      by_cases h : ∃ k, k < n ∧ p k
      · obtain ⟨k, hk, hpk⟩ := h
        exact ih k hk hpk
      · exact ⟨n, hn, fun k hk hpk => h ⟨k, hk, hpk⟩⟩

/-- Below the first gate outside `[G, Q, T, P]`, a gate operand is `T` or `P`. -/
theorem gate_TP {C : Circuit} (hwf : WFFrom 0 C) {G Q T P F U : Nat} (hF : F < C.length)
    (hFmin : ∀ k, k < F → k ∈ [G, Q, T, P]) (hFT : F ≠ T)
    (honlyG : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) G = true → q = T)
    (honlyQ : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) Q = true → q = T)
    (hread : (C.getD F GATE_DEFAULT).lhs = .gate U ∨ (C.getD F GATE_DEFAULT).rhs = .gate U) :
    U = T ∨ U = P := by
  have hUF : U < F := gate_operand_lt hwf hF hread
  have hmem := hFmin U hUF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have href : refsGateB (C.getD F GATE_DEFAULT) U = true := by
    rcases hread with h1 | h1
    · exact KnuthCritical.refsGateB_of_lhs h1
    · exact KnuthCritical.refsGateB_of_rhs h1
  rcases hmem with h1 | h1 | h1 | h1
  · rw [h1] at href; exact absurd (honlyG F hF href) hFT
  · rw [h1] at href; exact absurd (honlyQ F hF href) hFT
  · exact Or.inl h1
  · exact Or.inr h1

/-- An XOR `F = j ⊕ P` over a private input XOR `P` is a private chain. -/
theorem chain_close (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {G x y Sx Sy T : Nat} (hbase : InputAnd6 C G x y Sx Sy T)
    {P F i1 i2 j : Nat} (hP : P < C.length) {sP : Bool}
    (hfP : (C.getD P GATE_DEFAULT).fn = .xorLike sP)
    (hPr : KnuthMixedReaders.ReadsPair (C.getD P GATE_DEFAULT) i1 i2)
    (honlyP : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) P = true → q = F)
    (hF : F < C.length) {sF : Bool} (hfF : (C.getD F GATE_DEFAULT).fn = .xorLike sF)
    (hFo : ((C.getD F GATE_DEFAULT).lhs = .inp j ∧ (C.getD F GATE_DEFAULT).rhs = .gate P) ∨
      ((C.getD F GATE_DEFAULT).lhs = .gate P ∧ (C.getD F GATE_DEFAULT).rhs = .inp j)) :
    False := by
  have hch := hbase.no_chain6 r hδ hmin hlen
  have hFo' : ((C.getD F GATE_DEFAULT).lhs = .gate P ∧ (C.getD F GATE_DEFAULT).rhs = .inp j) ∨
      ((C.getD F GATE_DEFAULT).lhs = .inp j ∧ (C.getD F GATE_DEFAULT).rhs = .gate P) := by
    rcases hFo with h1 | h1
    · exact Or.inr h1
    · exact Or.inl h1
  rcases hPr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hch P F i1 i2 j ⟨hP, hF, ⟨sP, hfP⟩, h1, h2, ⟨sF, hfF⟩, hFo', honlyP⟩
  · exact hch P F i2 i1 j ⟨hP, hF, ⟨sP, hfP⟩, h1, h2, ⟨sF, hfF⟩, hFo', honlyP⟩

/-- Assignments that differ only at two inputs read only by `k` agree wherever `k` agrees. -/
theorem values_eq_two {C : Circuit} (hwf : WFFrom 0 C) {i j k : Nat}
    (hin : ∀ q, q < C.length → ∀ t, (t = i ∨ t = j) →
      ((C.getD q GATE_DEFAULT).lhs = .inp t ∨ (C.getD q GATE_DEFAULT).rhs = .inp t) → q = k)
    (v w : Nat → Bool) (hvw : ∀ t, t ≠ i → t ≠ j → v t = w t)
    (hk : (runCircuitAux v [] C).getD k false = (runCircuitAux w [] C).getD k false) :
    ∀ q, q < C.length →
      (runCircuitAux v [] C).getD q false = (runCircuitAux w [] C).getD q false := by
  intro q
  induction q using Nat.strongRecOn with
  | _ q ih =>
      intro hq
      by_cases hqk : q = k
      · rw [hqk]
        exact hk
      · rw [gate_value hwf hq v, gate_value hwf hq w]
        have hw : ∀ wr : Wire,
            ((C.getD q GATE_DEFAULT).lhs = wr ∨ (C.getD q GATE_DEFAULT).rhs = wr) →
            getWire v (runCircuitAux v [] C) wr = getWire w (runCircuitAux w [] C) wr := by
          intro wr hwr
          cases wr with
          | inp t =>
              by_cases hti : t = i
              · exact absurd (hin q hq t (Or.inl hti) hwr) hqk
              · by_cases htj : t = j
                · exact absurd (hin q hq t (Or.inr htj) hwr) hqk
                · exact hvw t hti htj
          | const b => rfl
          | gate s =>
              have hs : s < q := gate_operand_lt hwf hq hwr
              exact ih s hs (by omega)
        rw [hw _ (Or.inl rfl), hw _ (Or.inr rfl)]

/-- **`q = c ⊕ d` with `c, d` read only by `q`.** Flipping both changes no gate, but moves the
weight by two. -/
theorem pair_once_false (r : Nat) {C : Circuit} (hwf : WFFrom 0 C)
    (hcomp : ∀ v, circuitOutput C v = MOD 3 r 6 v) {k c d : Nat} (hk : k < C.length)
    (hc : c < 6) (hd : d < 6) (hcd : c ≠ d) {s : Bool}
    (hf : (C.getD k GATE_DEFAULT).fn = .xorLike s)
    (hp : KnuthMixedReaders.ReadsPair (C.getD k GATE_DEFAULT) c d)
    (honly : ∀ q, q < C.length → ∀ t, (t = c ∨ t = d) →
      ((C.getD q GATE_DEFAULT).lhs = .inp t ∨ (C.getD q GATE_DEFAULT).rhs = .inp t) → q = k) :
    False := by
  obtain ⟨v, hvc, hvd, hv⟩ := KnuthSix.MOD6_true_two_fixed r hc hd hcd false false
  obtain ⟨w, hw⟩ : ∃ w : Nat → Bool, w = upd (upd v c true) d true := ⟨_, rfl⟩
  have hwc : w c = true := by rw [hw]; simp [upd, hcd]
  have hwd : w d = true := by rw [hw]; simp [upd]
  have hvw : ∀ t, t ≠ c → t ≠ d → v t = w t := by
    intro t htc htd
    rw [hw]
    simp [upd, htc, htd]
  have hkv : (runCircuitAux v [] C).getD k false = (runCircuitAux w [] C).getD k false := by
    rw [xor_val_ops hwf hk hf hp v, xor_val_ops hwf hk hf hp w]
    show xor (xor (v c) (v d)) s = xor (xor (w c) (w d)) s
    rw [hvc, hvd, hwc, hwd]
    rfl
  have hpos : 0 < C.length := by omega
  have hout : circuitOutput C v = circuitOutput C w := by
    rw [output_eq_getD_last C v hpos, output_eq_getD_last C w hpos]
    exact values_eq_two hwf honly v w hvw hkv (C.length - 1) (by omega)
  have hpc : popcountBelow 6 w = popcountBelow 6 v + 2 := by
    have h1 := popcount_upd_true 6 c hc v hvc
    have h2 := popcount_upd_true 6 d hd (upd v c true) (by simp [upd, Ne.symm hcd, hvd])
    rw [hw]
    omega
  have hw' : MOD 3 r 6 w = true := by rw [← hcomp w, ← hout, hcomp v]; exact hv
  simp only [MOD, decide_eq_true_eq] at hv hw'
  omega

/-- A gate of `mergeFix k b D`. -/
theorem mf_getD (k : Nat) (b : Bool) (D : Circuit) {q : Nat} (hq : q < D.length) :
    (KnuthPairRestrict.mergeFix k b D).getD q GATE_DEFAULT =
      fixInputGate (k + 1) b (relabelGate (swapIdx k (k + 1)) (negGate (k + 1)
        (relabelGate (mergeMap (k + 2)) (D.getD q GATE_DEFAULT)))) := by
  have hq' : q < (KnuthPairRestrict.mergeFix k b D).length := by simpa using hq
  rw [getD_ops hq', KnuthPairRestrict.mergeFix_get k b D hq, ← getD_ops hq]

/-- `mergeFix` keeps the kind of every gate. -/
theorem isAndFn_mf (k : Nat) (b : Bool) (g : GateDef) :
    isAndFn (fixInputGate (k + 1) b (relabelGate (swapIdx k (k + 1)) (negGate (k + 1)
      (relabelGate (mergeMap (k + 2)) g)))).fn = isAndFn g.fn := by
  obtain ⟨fn, l, rr⟩ := g
  cases fn <;> rfl

end KnuthSixProfile
