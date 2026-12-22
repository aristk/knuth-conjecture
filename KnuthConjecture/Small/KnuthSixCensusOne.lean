import KnuthConjecture.Small.KnuthSixProfileOne

set_option autoImplicit false
namespace KnuthSixProfile
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma KnuthInputAndBranch KnuthSixInputAnd
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- An operand after fixing input 5 at `bb`, reading the input `z` for `T` and `V` for `S5`. -/
def sub1 (bb : Bool) (T z S5 : Nat) (V w : Wire) : Wire :=
  rewireWire S5 V (rewireWire T (.inp z) (fixInputWire 5 bb w))

theorem sub1_inp {bb : Bool} {T z S5 : Nat} {V : Wire} {j : Nat} (hj : j ≠ 5) :
    sub1 bb T z S5 V (.inp j) = .inp j := by
  simp [sub1, fixInputWire, hj, rewireWire]

theorem sub1_T {bb : Bool} {T z S5 : Nat} {V : Wire} : sub1 bb T z S5 V (.gate T) = .inp z := by
  simp [sub1, fixInputWire, rewireWire]

theorem sub1_gate {bb : Bool} {T z S5 : Nat} {V : Wire} {k : Nat} (hkT : k ≠ T) (hkS : k ≠ S5) :
    sub1 bb T z S5 V (.gate k) = .gate k := by
  simp [sub1, fixInputWire, rewireWire, hkT, hkS]

theorem sub1_gate_iff {bb : Bool} {T z S5 : Nat} {V : Wire} {k : Nat} (hkT : k ≠ T)
    (hkS : k ≠ S5) (hV : V ≠ .gate k) (w : Wire) :
    sub1 bb T z S5 V w = .gate k ↔ w = .gate k := by
  cases w with
  | inp j =>
      by_cases hj : j = 5
      · subst hj
        simp [sub1, fixInputWire, rewireWire]
      · simp [sub1, fixInputWire, rewireWire, hj]
  | const b => simp [sub1, fixInputWire, rewireWire]
  | gate m =>
      by_cases hmT : m = T
      · subst hmT
        simp [sub1, fixInputWire, rewireWire, Ne.symm hkT]
      · by_cases hmS : m = S5
        · subst hmS
          simp [sub1, fixInputWire, rewireWire, hmT, Ne.symm hkS, hV]
        · simp [sub1, fixInputWire, rewireWire, hmT, hmS]

theorem beq_sub1 {bb : Bool} {T z S5 : Nat} {V : Wire} {k : Nat} (hkT : k ≠ T) (hkS : k ≠ S5)
    (hV : V ≠ .gate k) (w : Wire) : (sub1 bb T z S5 V w == Wire.gate k) = (w == Wire.gate k) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact sub1_gate_iff hkT hkS hV w

theorem RemAt.inj {c0 : Circuit} {S : List Nat} {d : Circuit} {π : Nat → Nat}
    (h : RemAt c0 S d π) {a b : Nat} (ha : a < c0.length) (hb : b < c0.length) (haS : a ∉ S)
    (hbS : b ∉ S) (he : π a = π b) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · have := h.graph.2.1 a b haS hbS hlt hb
    omega
  · exact heq
  · have := h.graph.2.1 b a hbS haS hgt ha
    omega

/-- Input `i` of `D` in profile (i): the AND gate `G` reads it with blocking bit `bb` and reads
no gate, the other reader `Si = i ⊕ V` is an XOR gate, and the XOR gate `T = G ⊕ z` alone reads
`G`. -/
structure SideI (D : Circuit) (i G Si T z : Nat) (V : Wire) (bb : Bool) : Prop where
  hi : i < 6
  hz : z < 6
  hzi : z ≠ i
  hG : G < D.length
  hS : Si < D.length
  hT : T < D.length
  andG : ∃ α β γ, (D.getD G GATE_DEFAULT).fn = .andLike α β γ ∧
    (((D.getD G GATE_DEFAULT).lhs = .inp i ∧ bb = α) ∨
      ((D.getD G GATE_DEFAULT).rhs = .inp i ∧ bb = β))
  gG : ∀ k, refsGateB (D.getD G GATE_DEFAULT) k = false
  xorS : ∃ s, (D.getD Si GATE_DEFAULT).fn = .xorLike s
  opsS : ((D.getD Si GATE_DEFAULT).lhs = .inp i ∧ (D.getD Si GATE_DEFAULT).rhs = V) ∨
    ((D.getD Si GATE_DEFAULT).lhs = V ∧ (D.getD Si GATE_DEFAULT).rhs = .inp i)
  xorT : ∃ s, (D.getD T GATE_DEFAULT).fn = .xorLike s
  opsT : ((D.getD T GATE_DEFAULT).lhs = .gate G ∧ (D.getD T GATE_DEFAULT).rhs = .inp z) ∨
    ((D.getD T GATE_DEFAULT).lhs = .inp z ∧ (D.getD T GATE_DEFAULT).rhs = .gate G)
  readers : ∀ q, q < D.length → refsInpB (D.getD q GATE_DEFAULT) i = true → q = G ∨ q = Si
  onlyT : ∀ q, q < D.length → refsGateB (D.getD q GATE_DEFAULT) G = true → q = T
  VT : V ≠ .gate T

/-- **Census of profile (i) at input 5.** The expensive fixation of input 5 deletes exactly
`S5, G, T`, and `T` becomes the input `z`. The remainder is critical, so `A = 5`; no AND gate
reads `T` (K1); at most two survivors read `z` or `T`; and no private input XOR `k` feeds the
reader `k ⊕ T` (the chain `k ⊕ z` of the remainder). -/
theorem censusI5 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {D : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) D) (hlen : D.length ≤ 12)
    {G S5 T z : Nat} {V : Wire} {bb : Bool} (h : SideI D 5 G S5 T z V bb)
    (hthr : fixThr 6 r bb = 4) :
    Acount D = 5 ∧
    (∀ q, q < D.length → isAndFn (D.getD q GATE_DEFAULT).fn = true →
      refsGateB (D.getD q GATE_DEFAULT) T = true → False) ∧
    (∀ q1 q2 q3, [q1, q2, q3].Nodup → (∀ q ∈ [q1, q2, q3], q < D.length ∧ q ∉ [S5, G, T] ∧
      (refsInpB (D.getD q GATE_DEFAULT) z = true ∨ refsGateB (D.getD q GATE_DEFAULT) T = true)) →
      False) ∧
    (∀ k R u u', k < D.length → R < D.length → isAndFn (D.getD k GATE_DEFAULT).fn = false →
      (D.getD k GATE_DEFAULT).lhs = .inp u → (D.getD k GATE_DEFAULT).rhs = .inp u' → u ≠ 5 →
      u' ≠ 5 → isAndFn (D.getD R GATE_DEFAULT).fn = false →
      (((D.getD R GATE_DEFAULT).lhs = .gate k ∧ (D.getD R GATE_DEFAULT).rhs = .gate T) ∨
        ((D.getD R GATE_DEFAULT).lhs = .gate T ∧ (D.getD R GATE_DEFAULT).rhs = .gate k)) →
      gateOutDeg D k ≤ 1 → V ≠ .gate k → False) := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
  have hD12 := KnuthSix.six_length_eq r hδ hmin hlen
  obtain ⟨α, β, γ, hfG, hGr⟩ := h.andG
  obtain ⟨sS0, hfS⟩ := h.xorS
  obtain ⟨sT0, hfT⟩ := h.xorT
  have hz5 : z ≠ 5 := h.hzi
  have hGT : G < T := gate_operand_lt hwf h.hT (by
    rcases h.opsT with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2)
  have hSG : S5 ≠ G := fun he => by rw [he, hfG] at hfS; cases hfS
  have hST : S5 ≠ T := by
    intro he
    rcases h.opsS with ⟨h1, _⟩ | ⟨_, h2⟩ <;> rcases h.opsT with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [← he] at h3 h4
    · rw [h1] at h3; cases h3
    · rw [h1] at h3; exact hz5 (Wire.inp.inj h3).symm
    · rw [h2] at h4; exact hz5 (Wire.inp.inj h4).symm
    · rw [h2] at h4; cases h4
  have hSnd := no_duplicate_operand_of_lengthMinimal hmin hprof h.hS
  rw [← getD_ops h.hS] at hSnd
  have hV5 : V ≠ .inp 5 := by
    intro hv
    apply hSnd
    rcases h.opsS with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, hv]
  have hVlt : ∀ k, V = .gate k → k < S5 := by
    intro k hk
    apply gate_operand_lt hwf h.hS
    rcases h.opsS with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr (h2.trans hk)
    · exact Or.inl (h1.trans hk)
  -- the intermediate circuits
  have hwf1 : WFFrom 0 (fixInput 5 bb D) := WFFrom_fixInput 0 5 bb D hwf
  have hc1 : ∀ q, q < D.length →
      (fixInput 5 bb D).getD q GATE_DEFAULT = fixInputGate 5 bb (D.getD q GATE_DEFAULT) :=
    fun q hq => KnuthSix.fix5_getD bb hq
  have hG1 : G < (fixInput 5 bb D).length := by rw [fixInput_length]; exact h.hG
  have hT1 : T < (fixInput 5 bb D).length := by rw [fixInput_length]; exact h.hT
  have hS1 : S5 < (fixInput 5 bb D).length := by rw [fixInput_length]; exact h.hS
  have hGc : ∀ x, (runCircuitAux x [] (fixInput 5 bb D)).getD G false = γ := by
    intro x
    rw [gate_value hwf1 hG1 x, hc1 G h.hG]
    show evalGate (D.getD G GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 5 bb (D.getD G GATE_DEFAULT).lhs))
      (getWire x _ (fixInputWire 5 bb (D.getD G GATE_DEFAULT).rhs)) = γ
    rcases hGr with ⟨hl, hb⟩ | ⟨hr, hb⟩
    · rw [hfG, hl]
      subst hb
      simp [evalGate, fixInputWire, getWire]
    · rw [hfG, hr]
      subst hb
      simp [evalGate, fixInputWire, getWire]
  have hTc : ∀ x, (runCircuitAux x [] (fixInput 5 bb D)).getD T false =
      xor (getWire x (runCircuitAux x [] (fixInput 5 bb D)) (.inp z)) (xor γ sT0) := by
    intro x
    rw [gate_value hwf1 hT1 x, hc1 T h.hT]
    show evalGate (D.getD T GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 5 bb (D.getD T GATE_DEFAULT).lhs))
      (getWire x _ (fixInputWire 5 bb (D.getD T GATE_DEFAULT).rhs)) = _
    have hg := hGc x
    rcases h.opsT with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hfT, h1, h2]
      simp only [evalGate, fixInputWire, getWire, ite_eq_right hz5] at hg ⊢
      rw [hg]
      cases x z <;> cases γ <;> cases sT0 <;> rfl
    · rw [hfT, h1, h2]
      simp only [evalGate, fixInputWire, getWire, ite_eq_right hz5] at hg ⊢
      rw [hg]
      cases x z <;> cases γ <;> cases sT0 <;> rfl
  have hfixV : fixInputWire 5 bb V = V := by
    cases V with
    | inp j =>
        have hj : j ≠ 5 := fun e => hV5 (by rw [e])
        simp [fixInputWire, hj]
    | gate k => rfl
    | const b => rfl
  have hSv : ∀ x, (runCircuitAux x [] (fixInput 5 bb D)).getD S5 false =
      xor (getWire x (runCircuitAux x [] (fixInput 5 bb D)) V) (xor bb sS0) := by
    intro x
    rw [gate_value hwf1 hS1 x, hc1 S5 h.hS]
    show evalGate (D.getD S5 GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 5 bb (D.getD S5 GATE_DEFAULT).lhs))
      (getWire x _ (fixInputWire 5 bb (D.getD S5 GATE_DEFAULT).rhs)) = _
    rcases h.opsS with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hfS, h1, h2, hfixV]
      show xor (xor bb (getWire x (runCircuitAux x [] (fixInput 5 bb D)) V)) sS0 = _
      rw [Bool.xor_comm bb, Bool.xor_assoc]
    · rw [hfS, h1, h2, hfixV]
      show xor (xor (getWire x (runCircuitAux x [] (fixInput 5 bb D)) V) bb) sS0 = _
      rw [Bool.xor_assoc]
  have hVle : ∀ k, V = .gate k → k ≤ S5 := fun k hk => Nat.le_of_lt (hVlt k hk)
  have hzle : ∀ k, Wire.inp z = .gate k → k ≤ T := fun k hk => by cases hk
  have hwf2 : WFFrom 0 (rewireCircuit T (.inp z) (xor γ sT0) (fixInput 5 bb D)) :=
    WFFrom_rewireCircuit 0 T (.inp z) _ hzle _ hwf1
  have hwf0 : WFFrom 0 (rewireCircuit S5 V (xor bb sS0)
      (rewireCircuit T (.inp z) (xor γ sT0) (fixInput 5 bb D))) :=
    WFFrom_rewireCircuit 0 S5 V _ hVle _ hwf2
  have hrun2 : ∀ x, runCircuitAux x [] (fixInput 5 bb D) =
      runCircuitAux x [] (rewireCircuit T (.inp z) (xor γ sT0) (fixInput 5 bb D)) :=
    fun x => rewireCircuit_correct T (.inp z) _ x _ hwf1 hT1 hzle (hTc x)
  have hrun0 : ∀ x, runCircuitAux x [] (fixInput 5 bb D) =
      runCircuitAux x [] (rewireCircuit S5 V (xor bb sS0)
        (rewireCircuit T (.inp z) (xor γ sT0) (fixInput 5 bb D))) := by
    intro x
    rw [hrun2 x]
    exact rewireCircuit_correct S5 V _ x _ hwf2 (by simpa using h.hS) hVle
      (by rw [← hrun2 x]; exact hSv x)
  generalize hc0 : rewireCircuit S5 V (xor bb sS0)
    (rewireCircuit T (.inp z) (xor γ sT0) (fixInput 5 bb D)) = c0 at hwf0 hrun0
  have hlen0 : c0.length = D.length := by rw [← hc0]; simp
  have hcomp0 : ∀ x, circuitOutput c0 x = MOD 3 (r + 2 * bn bb) 5 x := by
    intro x
    have he : circuitOutput c0 x = circuitOutput (fixInput 5 bb D) x := by
      unfold circuitOutput
      rw [← hrun0 x]
    rw [he, circuitOutput_fixInput, hmin.computes, MOD_fixLast]
  have hget0 : ∀ q, q < D.length → c0.getD q GATE_DEFAULT = rewireGate S5 V (xor bb sS0)
      (rewireGate T (.inp z) (xor γ sT0) (fixInputGate 5 bb (D.getD q GATE_DEFAULT))) := by
    intro q hq
    rw [← hc0, KnuthAnchor.rewire_getD _ _ _ _ (by simpa using hq),
      KnuthAnchor.rewire_getD _ _ _ _ (by simpa using hq), hc1 q hq]
  have hlhs0 : ∀ q, q < D.length →
      (c0.getD q GATE_DEFAULT).lhs = sub1 bb T z S5 V (D.getD q GATE_DEFAULT).lhs := by
    intro q hq
    rw [hget0 q hq]
    rfl
  have hrhs0 : ∀ q, q < D.length →
      (c0.getD q GATE_DEFAULT).rhs = sub1 bb T z S5 V (D.getD q GATE_DEFAULT).rhs := by
    intro q hq
    rw [hget0 q hq]
    rfl
  have hkind0 : ∀ q, q < D.length →
      isAndFn (c0.getD q GATE_DEFAULT).fn = isAndFn (D.getD q GATE_DEFAULT).fn := by
    intro q hq
    rw [hget0 q hq, isAndFn_rewireGate, isAndFn_rewireGate]
    rfl
  have hGv0 : ∀ x, (runCircuitAux x [] c0).getD G false = γ := by
    intro x
    rw [← hrun0 x]
    exact hGc x
  have hTG' : G ≠ T := by omega
  have hGS' : G ≠ S5 := Ne.symm hSG
  have hS0 : ∀ q ∈ [S5, G, T], q < c0.length ∧ LocalDegen c0 q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨by rw [hlen0]; exact h.hS, localDegen_of_const_operand hwf0
        (by rw [hlen0]; exact h.hS) bb ?_⟩
      rcases h.opsS with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl (fun x => by rw [hlhs0 _ h.hS, h1]; rfl)
      · exact Or.inr (fun x => by rw [hrhs0 _ h.hS, h2]; rfl)
    · refine ⟨by rw [hlen0]; exact h.hG, localDegen_of_const_operand hwf0
        (by rw [hlen0]; exact h.hG) bb ?_⟩
      rcases hGr with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl (fun x => by rw [hlhs0 _ h.hG, h1]; rfl)
      · exact Or.inr (fun x => by rw [hrhs0 _ h.hG, h2]; rfl)
    · refine ⟨by rw [hlen0]; exact h.hT, localDegen_of_reads_const hwf0
        (by rw [hlen0]; exact h.hT) γ hGv0 ?_⟩
      rcases h.opsT with ⟨h1, _⟩ | ⟨_, h2⟩
      · left
        rw [hlhs0 _ h.hT, h1, sub1_gate hTG' hGS']
      · right
        rw [hrhs0 _ h.hT, h2, sub1_gate hTG' hGS']
  have hnd : [S5, G, T].Nodup := by simp [hSG, hST, hTG']
  obtain ⟨_, d, π, hR⟩ := remAt_of r hδ bb hthr hwf0 hcomp0 (by rw [hlen0, hD12]) hnd
    (by simp) hS0
  -- counts
  have hkc : ∀ b, kcount b c0 = kcount b D := by
    intro b
    have := kcount_add_kin b (c := D) (c' := c0) hlen0 (S := []) List.nodup_nil
      (fun _ h => by simp at h) (fun q hq _ => hkind0 q hq)
    simpa [kin] using this
  have hA0 : Acount c0 = Acount D := by rw [← kcount_true, ← kcount_true, hkc]
  have hX0 : Xcount c0 = Xcount D := by rw [← kcount_false, ← kcount_false, hkc]
  have hkS : kindB true (c0.getD S5 GATE_DEFAULT) = false := by
    unfold kindB
    rw [hkind0 S5 h.hS, hfS]
    rfl
  have hkG : kindB true (c0.getD G GATE_DEFAULT) = true := by
    unfold kindB
    rw [hkind0 G h.hG, hfG]
    rfl
  have hkT : kindB true (c0.getD T GATE_DEFAULT) = false := by
    unfold kindB
    rw [hkind0 T h.hT, hfT]
    rfl
  have hkinT : kin true c0 [S5, G, T] = 1 := by
    unfold kin
    rw [filter_cons_false (fun q => kindB true (c0.getD q GATE_DEFAULT)) _ hkS,
      filter_cons_true (fun q => kindB true (c0.getD q GATE_DEFAULT)) _ hkG,
      filter_cons_false (fun q => kindB true (c0.getD q GATE_DEFAULT)) _ hkT]
    rfl
  have hkinF : kin false c0 [S5, G, T] = 2 := by
    have := kin_add c0 [S5, G, T]
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hAd := hR.acount
  have hXd := hR.xcount
  rw [hkinT, hA0] at hAd
  rw [hkinF, hX0] at hXd
  have hXd5 := KnuthF1.X_ge_five hR.crit
  have hlend := Xcount_Acount_length d
  have hlenD := Xcount_Acount_length D
  have hAge : 5 ≤ Acount D := by
    have := Acount_ge_of_computes_MOD3 D hwf 6 r (by omega)
      (by rw [KnuthCofactorParity.TR_residue 6 (by omega) r]; simp [hδ]) hmin.computes
    omega
  rw [hR.len] at hlend
  have hA5 : Acount D = 5 := by omega
  have hkd : ∀ q, q < D.length → q ∉ [S5, G, T] →
      isAndFn (d.getD (π q) GATE_DEFAULT).fn = isAndFn (D.getD q GATE_DEFAULT).fn :=
    fun q hq hqS => ((hR.graph.2.2.1 q (by rw [hlen0]; exact hq) hqS).1).trans (hkind0 q hq)
  -- no AND gate reads `T`
  have hK1 : ∀ q, q < D.length → isAndFn (D.getD q GATE_DEFAULT).fn = true →
      refsGateB (D.getD q GATE_DEFAULT) T = true → False := by
    intro q hq hqa hqr
    have hTq : T < q := gate_operand_lt hwf hq (reads_of_refsGateB hqr)
    have hqS5 : q ≠ S5 := by
      intro he
      rw [he, hfS] at hqa
      cases hqa
    have hqS : q ∉ [S5, G, T] := by simp [hqS5, show q ≠ G by omega, show q ≠ T by omega]
    have hq0 : q < c0.length := by rw [hlen0]; exact hq
    obtain ⟨a', b', c', hfd⟩ := and_of_isAndFn ((hkd q hq hqS).trans hqa)
    have hlt := hR.graph.1 q hq0 hqS
    rcases reads_of_refsGateB hqr with hl | hr
    · have h0 : (c0.getD q GATE_DEFAULT).lhs = .inp z := by rw [hlhs0 q hq, hl, sub1_T]
      exact KnuthCritGeneral.CritAt.K1 hR.crit (π q) hlt a' b' c' hfd z
        (Or.inl ((hR.graph.2.2.1 q hq0 hqS).2.1 z h0))
    · have h0 : (c0.getD q GATE_DEFAULT).rhs = .inp z := by rw [hrhs0 q hq, hr, sub1_T]
      exact KnuthCritGeneral.CritAt.K1 hR.crit (π q) hlt a' b' c' hfd z
        (Or.inr ((hR.graph.2.2.1 q hq0 hqS).2.2 z h0))
  -- at most two survivors read `z` or `T`
  have hdeg3 : ∀ q1 q2 q3, [q1, q2, q3].Nodup → (∀ q ∈ [q1, q2, q3], q < D.length ∧
      q ∉ [S5, G, T] ∧ (refsInpB (D.getD q GATE_DEFAULT) z = true ∨
        refsGateB (D.getD q GATE_DEFAULT) T = true)) → False := by
    intro q1 q2 q3 hnd3 hall
    have himg : ∀ q ∈ [q1, q2, q3], π q < d.length ∧
        refsInpB (d.getD (π q) GATE_DEFAULT) z = true := by
      intro q hq
      obtain ⟨hql, hqS, hqr⟩ := hall q hq
      have hq0 : q < c0.length := by rw [hlen0]; exact hql
      refine ⟨hR.graph.1 q hq0 hqS, ?_⟩
      have hz0 : (c0.getD q GATE_DEFAULT).lhs = .inp z ∨
          (c0.getD q GATE_DEFAULT).rhs = .inp z := by
        rw [hlhs0 q hql, hrhs0 q hql]
        rcases hqr with hz | hT
        · rcases reads_of_refsInpB hz with h1 | h1
          · exact Or.inl (by rw [h1, sub1_inp hz5])
          · exact Or.inr (by rw [h1, sub1_inp hz5])
        · rcases reads_of_refsGateB hT with h1 | h1
          · exact Or.inl (by rw [h1, sub1_T])
          · exact Or.inr (by rw [h1, sub1_T])
      apply refsInpB_of_reads
      rcases hz0 with h1 | h1
      · exact Or.inl ((hR.graph.2.2.1 q hq0 hqS).2.1 z h1)
      · exact Or.inr ((hR.graph.2.2.1 q hq0 hqS).2.2 z h1)
    have hnd' : [π q1, π q2, π q3].Nodup :=
      nodup_map_of_inj [q1, q2, q3] hnd3 (fun a ha b hb hab => by
        obtain ⟨hal, haS, _⟩ := hall a ha
        obtain ⟨hbl, hbS, _⟩ := hall b hb
        exact hR.inj (by rw [hlen0]; exact hal) (by rw [hlen0]; exact hbl) haS hbS hab)
    have h3 := three_le_inpOutDeg hnd' (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact himg q1 (by simp)
      · exact himg q2 (by simp)
      · exact himg q3 (by simp))
    have h2 := KnuthCritGeneral.CritAt.deg_le_two hR.crit (show z < 4 + 1 by
      have := h.hz
      omega)
    omega
  -- no private input XOR feeds `k ⊕ T`
  have hchain : ∀ k R u u', k < D.length → R < D.length →
      isAndFn (D.getD k GATE_DEFAULT).fn = false →
      (D.getD k GATE_DEFAULT).lhs = .inp u → (D.getD k GATE_DEFAULT).rhs = .inp u' → u ≠ 5 →
      u' ≠ 5 → isAndFn (D.getD R GATE_DEFAULT).fn = false →
      (((D.getD R GATE_DEFAULT).lhs = .gate k ∧ (D.getD R GATE_DEFAULT).rhs = .gate T) ∨
        ((D.getD R GATE_DEFAULT).lhs = .gate T ∧ (D.getD R GATE_DEFAULT).rhs = .gate k)) →
      gateOutDeg D k ≤ 1 → V ≠ .gate k → False := by
    intro k R u u' hk hRl hka hlk hrk hu hu' hRa hopsR hdegk hVk
    have hkG : k ≠ G := fun he => by rw [he, hfG] at hka; cases hka
    have hkT : k ≠ T := by
      intro he
      rw [he] at hlk hrk
      rcases h.opsT with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [h1] at hlk; cases hlk
      · rw [h2] at hrk; cases hrk
    have hkS : k ≠ S5 := by
      intro he
      rw [he] at hlk hrk
      rcases h.opsS with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [h1] at hlk; exact hu (Wire.inp.inj hlk).symm
      · rw [h2] at hrk; exact hu' (Wire.inp.inj hrk).symm
    have hkS' : k ∉ [S5, G, T] := by simp [hkS, hkG, hkT]
    have hTR : T < R := gate_operand_lt hwf hRl (by
      rcases hopsR with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr h2
      · exact Or.inl h1)
    have hRS : R ≠ S5 := by
      intro he
      rw [he] at hopsR
      rcases h.opsS with ⟨h1, _⟩ | ⟨_, h2⟩ <;> rcases hopsR with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h1] at h3; cases h3
      · rw [h1] at h3; cases h3
      · rw [h2] at h4; cases h4
      · rw [h2] at h4; cases h4
    have hRS' : R ∉ [S5, G, T] := by simp [hRS, show R ≠ G by omega, show R ≠ T by omega]
    have hk0 : k < c0.length := by rw [hlen0]; exact hk
    have hR0 : R < c0.length := by rw [hlen0]; exact hRl
    obtain ⟨sk, hsk⟩ := xor_of_isAndFn ((hkd k hk hkS').trans hka)
    obtain ⟨sR, hsR⟩ := xor_of_isAndFn ((hkd R hRl hRS').trans hRa)
    have hlk' : (d.getD (π k) GATE_DEFAULT).lhs = .inp u :=
      (hR.graph.2.2.1 k hk0 hkS').2.1 u (by rw [hlhs0 k hk, hlk, sub1_inp hu])
    have hrk' : (d.getD (π k) GATE_DEFAULT).rhs = .inp u' :=
      (hR.graph.2.2.1 k hk0 hkS').2.2 u' (by rw [hrhs0 k hk, hrk, sub1_inp hu'])
    have hpq : ((d.getD (π R) GATE_DEFAULT).lhs = .gate (π k) ∧
        (d.getD (π R) GATE_DEFAULT).rhs = .inp z) ∨
        ((d.getD (π R) GATE_DEFAULT).lhs = .inp z ∧
          (d.getD (π R) GATE_DEFAULT).rhs = .gate (π k)) := by
      rcases hopsR with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hR.graph.2.2.2.1 R k hR0 hRS' hkS').1
            (by rw [hlhs0 R hRl, h1, sub1_gate hkT hkS]),
          (hR.graph.2.2.1 R hR0 hRS').2.2 z (by rw [hrhs0 R hRl, h2, sub1_T])⟩
      · exact Or.inr ⟨(hR.graph.2.2.1 R hR0 hRS').2.1 z (by rw [hlhs0 R hRl, h1, sub1_T]),
          (hR.graph.2.2.2.1 R k hR0 hRS' hkS').2
            (by rw [hrhs0 R hRl, h2, sub1_gate hkT hkS])⟩
    have hrefs0 : ∀ q, q < D.length →
        refsGateB (c0.getD q GATE_DEFAULT) k = refsGateB (D.getD q GATE_DEFAULT) k := by
      intro q hq
      unfold refsGateB
      rw [hlhs0 q hq, hrhs0 q hq, beq_sub1 hkT hkS hVk, beq_sub1 hkT hkS hVk]
    have hdeg0 : gateOutDeg c0 k = gateOutDeg D k := by
      unfold gateOutDeg
      rw [hlen0]
      congr 1
      apply List.filter_congr
      intro q hq
      exact hrefs0 q (List.mem_range.mp hq)
    have hnoS : ∀ p ∈ [S5, G, T], refsGateB (c0.getD p GATE_DEFAULT) k = false := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hrefs0 p h.hS]
        unfold refsGateB
        rcases h.opsS with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp [hVk]
      · rw [hrefs0 p h.hG]
        exact h.gG k
      · rw [hrefs0 p h.hT]
        unfold refsGateB
        rcases h.opsT with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp [Ne.symm hkG]
    have hdegd : gateOutDeg d (π k) = gateOutDeg c0 k := hR.graph.2.2.2.2 k hk0 hkS' hnoS
    have hRd := hR.graph.1 R hR0 hRS'
    have hread : refsGateB (d.getD (π R) GATE_DEFAULT) (π k) = true := by
      rcases hpq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact KnuthCritical.refsGateB_of_lhs h1
      · exact KnuthCritical.refsGateB_of_rhs h2
    have honly := KnuthCritical.only_reader (by omega) hRd hread
    exact KnuthF2Six.chain_false_crit hR.crit hRd hsk hlk' hrk' hsR hpq honly
  exact ⟨hA5, hK1, hdeg3, hchain⟩

theorem refsInpB_relabel_swapIdx (a b j : Nat) (gd : GateDef) :
    refsInpB (relabelGate (swapIdx a b) gd) (swapIdx a b j) = refsInpB gd j := by
  have hw : ∀ w : Wire,
      (relabelWire (swapIdx a b) w == Wire.inp (swapIdx a b j)) = (w == Wire.inp j) := by
    intro w
    cases w with
    | inp i =>
        simp only [relabelWire]
        by_cases h : i = j
        · subst h
          simp
        · have : swapIdx a b i ≠ swapIdx a b j := fun he =>
            h (KnuthPairRestrict.swapIdx_inj a b i j he)
          rw [Bool.eq_iff_iff]
          simp [beq_iff_eq, h, this]
    | gate q => rfl
    | const c => rfl
  simp only [refsInpB, relabelGate, hw]

theorem outDeg_relabel (σ : Nat → Nat) (C : Circuit) (k : Nat) :
    gateOutDeg (relabel σ C) k = gateOutDeg C k := by
  unfold gateOutDeg
  rw [relabel_length]
  congr 1
  apply List.filter_congr
  intro q hq
  rw [relabel_getD σ (List.mem_range.mp hq), refsGateB_relabelGate]

theorem swap5_lt {i z : Nat} (hi : i < 6) (hz : z < 6) : swapIdx i 5 z < 6 := by
  unfold swapIdx
  by_cases h1 : z = i
  · rw [ite_eq_left h1]
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : z = 5
    · rw [ite_eq_left h2]
      exact hi
    · rw [ite_eq_right h2]
      exact hz

/-- **Census of profile (i) at any input** (`censusI5` after moving `i` last). -/
theorem censusI_at (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {i G Si T z : Nat} {V : Wire} {bb : Bool} (h : SideI C i G Si T z V bb)
    (hthr : fixThr 6 r bb = 4) :
    Acount C = 5 ∧
    (∀ q, q < C.length → isAndFn (C.getD q GATE_DEFAULT).fn = true →
      refsGateB (C.getD q GATE_DEFAULT) T = true → False) ∧
    (∀ q1 q2 q3, [q1, q2, q3].Nodup → (∀ q ∈ [q1, q2, q3], q < C.length ∧ q ∉ [Si, G, T] ∧
      (refsInpB (C.getD q GATE_DEFAULT) z = true ∨ refsGateB (C.getD q GATE_DEFAULT) T = true)) →
      False) ∧
    (∀ k R u u', k < C.length → R < C.length → isAndFn (C.getD k GATE_DEFAULT).fn = false →
      (C.getD k GATE_DEFAULT).lhs = .inp u → (C.getD k GATE_DEFAULT).rhs = .inp u' → u ≠ i →
      u' ≠ i → isAndFn (C.getD R GATE_DEFAULT).fn = false →
      (((C.getD R GATE_DEFAULT).lhs = .gate k ∧ (C.getD R GATE_DEFAULT).rhs = .gate T) ∨
        ((C.getD R GATE_DEFAULT).lhs = .gate T ∧ (C.getD R GATE_DEFAULT).rhs = .gate k)) →
      gateOutDeg C k ≤ 1 → V ≠ .gate k → False) := by
  have dmin := (KnuthPairRestrict.relabel_step hmin h.hi (by omega : 5 < 6)).1
  have hget : ∀ q, q < C.length →
      (relabel (swapIdx i 5) C).getD q GATE_DEFAULT =
        relabelGate (swapIdx i 5) (C.getD q GATE_DEFAULT) := fun q hq => relabel_getD _ hq
  have hw5 : relabelWire (swapIdx i 5) (.inp i) = .inp 5 := congrArg Wire.inp (swapIdx_self i 5)
  have hσz : swapIdx i 5 z ≠ 5 := fun he => h.hzi ((swapIdx_eq_right i 5 z).mp he)
  have h5 : SideI (relabel (swapIdx i 5) C) 5 G Si T (swapIdx i 5 z)
      (relabelWire (swapIdx i 5) V) bb := by
    obtain ⟨α, β, γ, hfG, hGr⟩ := h.andG
    refine ⟨by omega, swap5_lt h.hi h.hz, hσz, by simpa using h.hG, by simpa using h.hS,
      by simpa using h.hT, ⟨α, β, γ, by rw [hget G h.hG]; exact hfG, ?_⟩,
      fun k => by rw [hget G h.hG, refsGateB_relabelGate]; exact h.gG k,
      by rw [hget Si h.hS]; exact h.xorS, ?_, by rw [hget T h.hT]; exact h.xorT, ?_,
      fun q hq hr => h.readers q (by simpa using hq)
        (by rw [hget q (by simpa using hq), refsInpB_relabel_swapm] at hr; exact hr),
      fun q hq hr => h.onlyT q (by simpa using hq)
        (by rw [hget q (by simpa using hq), refsGateB_relabelGate] at hr; exact hr),
      fun he => h.VT ((relabelWire_gate_iff _ V T).mp he)⟩
    · rw [hget G h.hG]
      rcases hGr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by show relabelWire _ _ = _; rw [h1, hw5], h2⟩
      · exact Or.inr ⟨by show relabelWire _ _ = _; rw [h1, hw5], h2⟩
    · rw [hget Si h.hS]
      rcases h.opsS with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by show relabelWire _ _ = _; rw [h1, hw5],
          by show relabelWire _ _ = _; rw [h2]⟩
      · exact Or.inr ⟨by show relabelWire _ _ = _; rw [h1],
          by show relabelWire _ _ = _; rw [h2, hw5]⟩
    · rw [hget T h.hT]
      rcases h.opsT with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by show relabelWire _ _ = _; rw [h1]; rfl,
          by show relabelWire _ _ = _; rw [h2]; rfl⟩
      · exact Or.inr ⟨by show relabelWire _ _ = _; rw [h1]; rfl,
          by show relabelWire _ _ = _; rw [h2]; rfl⟩
  obtain ⟨hA, hK1, hdeg3, hchain⟩ := censusI5 r hδ dmin (by simpa using hlen) h5 hthr
  have hAC : Acount C = 5 := by rw [← Acount_relabel (swapIdx i 5) C]; exact hA
  refine ⟨hAC, fun q hq hqa hqr => ?_, fun q1 q2 q3 hnd hall => ?_,
    fun k R u u' hk hR hka hlk hrk hu hu' hRa hopsR hdegk hVk => ?_⟩
  · exact hK1 q (by simpa using hq) (by rw [hget q hq]; exact hqa)
      (by rw [hget q hq, refsGateB_relabelGate]; exact hqr)
  · apply hdeg3 q1 q2 q3 hnd
    intro q hq
    obtain ⟨hql, hqS, hqr⟩ := hall q hq
    refine ⟨by simpa using hql, hqS, ?_⟩
    rw [hget q hql, refsGateB_relabelGate, refsInpB_relabel_swapIdx]
    exact hqr
  · apply hchain k R (swapIdx i 5 u) (swapIdx i 5 u') (by simpa using hk) (by simpa using hR)
      (by rw [hget k hk]; exact hka)
      (by rw [hget k hk]; show relabelWire _ _ = _; rw [hlk]; rfl)
      (by rw [hget k hk]; show relabelWire _ _ = _; rw [hrk]; rfl)
      (fun he => hu ((swapIdx_eq_right i 5 u).mp he))
      (fun he => hu' ((swapIdx_eq_right i 5 u').mp he))
      (by rw [hget R hR]; exact hRa) ?_ (by rw [outDeg_relabel]; exact hdegk)
      (fun he => hVk ((relabelWire_gate_iff _ V k).mp he))
    rw [hget R hR]
    rcases hopsR with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by show relabelWire _ _ = _; rw [h1]; rfl,
        by show relabelWire _ _ = _; rw [h2]; rfl⟩
    · exact Or.inr ⟨by show relabelWire _ _ = _; rw [h1]; rfl,
        by show relabelWire _ _ = _; rw [h2]; rfl⟩

end KnuthSixProfile
