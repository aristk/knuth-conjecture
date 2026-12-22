import KnuthConjecture.Small.KnuthSixCaseA

set_option autoImplicit false
namespace KnuthSixProfile
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma KnuthInputAndBranch KnuthSixInputAnd
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

theorem reads_two {g : GateDef} {i j : Nat} (hij : i ≠ j)
    (hi : g.lhs = .inp i ∨ g.rhs = .inp i) (hj : g.lhs = .inp j ∨ g.rhs = .inp j) :
    KnuthMixedReaders.ReadsPair g i j := by
  rcases hi with h1 | h1 <;> rcases hj with h2 | h2
  · rw [h1] at h2; cases h2; exact absurd rfl hij
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · rw [h1] at h2; cases h2; exact absurd rfl hij

theorem reads_three_false {g : GateDef} {i j k : Nat} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : g.lhs = .inp i ∨ g.rhs = .inp i) (hj : g.lhs = .inp j ∨ g.rhs = .inp j)
    (hk : g.lhs = .inp k ∨ g.rhs = .inp k) : False := by
  rcases hi with h1 | h1 <;> rcases hj with h2 | h2 <;> rcases hk with h3 | h3 <;>
    first
    | (rw [h1] at h2; cases h2; exact hij rfl)
    | (rw [h1] at h3; cases h3; exact hik rfl)
    | (rw [h2] at h3; cases h3; exact hjk rfl)

theorem anc_xor {C : Circuit} {S : Nat} {V : Wire} {q : Nat} (h : AncAfter C S V q) :
    ∃ s, (C.getD q GATE_DEFAULT).fn = .xorLike s := by
  obtain ⟨h1, _⟩ := h
  exact h1

/-- An anchor of a gate side reads one input. -/
theorem anc_one {C : Circuit} {S R q i j : Nat} (ha : AncAfter C S (.gate R) q)
    (hi : (C.getD q GATE_DEFAULT).lhs = .inp i ∨ (C.getD q GATE_DEFAULT).rhs = .inp i)
    (hj : (C.getD q GATE_DEFAULT).lhs = .inp j ∨ (C.getD q GATE_DEFAULT).rhs = .inp j) :
    i = j :=
  Classical.byContradiction fun hij => not_anc_pair (reads_two hij hi hj) ha

/-- Two anchors hold no three readers of distinct inputs. -/
theorem three_in_two {C : Circuit} {S R q1 q2 : Nat}
    (h1 : AncAfter C S (.gate R) q1) (h2 : AncAfter C S (.gate R) q2)
    {p1 p2 p3 i1 i2 i3 : Nat} (hi12 : i1 ≠ i2) (hi13 : i1 ≠ i3) (hi23 : i2 ≠ i3)
    (e1 : p1 = q1 ∨ p1 = q2) (e2 : p2 = q1 ∨ p2 = q2) (e3 : p3 = q1 ∨ p3 = q2)
    (r1 : (C.getD p1 GATE_DEFAULT).lhs = .inp i1 ∨ (C.getD p1 GATE_DEFAULT).rhs = .inp i1)
    (r2 : (C.getD p2 GATE_DEFAULT).lhs = .inp i2 ∨ (C.getD p2 GATE_DEFAULT).rhs = .inp i2)
    (r3 : (C.getD p3 GATE_DEFAULT).lhs = .inp i3 ∨ (C.getD p3 GATE_DEFAULT).rhs = .inp i3) :
    False := by
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;>
    rw [e1] at r1 <;> rw [e2] at r2 <;> rw [e3] at r3 <;>
    first
    | exact hi12 (anc_one h1 r1 r2)
    | exact hi12 (anc_one h2 r1 r2)
    | exact hi13 (anc_one h1 r1 r3)
    | exact hi13 (anc_one h2 r1 r3)
    | exact hi23 (anc_one h1 r2 r3)
    | exact hi23 (anc_one h2 r2 r3)

/-- Two anchors holding readers `A` of `i` and `B` of `j`: an input read by an anchor is `i`
(at `A`) or `j` (at `B`). -/
theorem anc_slots {C : Circuit} {S R q1 q2 : Nat}
    (h1 : AncAfter C S (.gate R) q1) (h2 : AncAfter C S (.gate R) q2)
    {A B i j : Nat} (hij : i ≠ j) (eA : A = q1 ∨ A = q2) (eB : B = q1 ∨ B = q2)
    (rA : (C.getD A GATE_DEFAULT).lhs = .inp i ∨ (C.getD A GATE_DEFAULT).rhs = .inp i)
    (rB : (C.getD B GATE_DEFAULT).lhs = .inp j ∨ (C.getD B GATE_DEFAULT).rhs = .inp j)
    {q t : Nat} (hqs : q = q1 ∨ q = q2)
    (rq : (C.getD q GATE_DEFAULT).lhs = .inp t ∨ (C.getD q GATE_DEFAULT).rhs = .inp t) :
    (q = A ∧ t = i) ∨ (q = B ∧ t = j) := by
  rcases eA with eA | eA <;> rcases eB with eB | eB <;> rcases hqs with e | e <;>
    rw [eA] at rA <;> rw [eB] at rB <;> rw [e] at rq <;>
    first
    | exact absurd (anc_one h1 rA rB) hij
    | exact absurd (anc_one h2 rA rB) hij
    | exact Or.inl ⟨e.trans eA.symm, anc_one h1 rq rA⟩
    | exact Or.inl ⟨e.trans eA.symm, anc_one h2 rq rA⟩
    | exact Or.inr ⟨e.trans eB.symm, anc_one h1 rq rB⟩
    | exact Or.inr ⟨e.trans eB.symm, anc_one h2 rq rB⟩

theorem off3 {C : Circuit} {p q1 q2 q3 i : Nat} (hs : p = q1 ∨ p = q2 ∨ p = q3)
    (hr : (C.getD p GATE_DEFAULT).lhs = .inp i ∨ (C.getD p GATE_DEFAULT).rhs = .inp i)
    (hn : ¬ ((C.getD q3 GATE_DEFAULT).lhs = .inp i ∨ (C.getD q3 GATE_DEFAULT).rhs = .inp i)) :
    p = q1 ∨ p = q2 := by
  rcases hs with e | e | e
  · exact Or.inl e
  · exact Or.inr e
  · rw [e] at hr
    exact absurd hr hn

theorem anc_of_slot {C : Circuit} {S R p q1 q2 : Nat} (h1 : AncAfter C S (.gate R) q1)
    (h2 : AncAfter C S (.gate R) q2) (e : p = q1 ∨ p = q2) : AncAfter C S (.gate R) p := by
  rcases e with e | e <;> rw [e]
  · exact h1
  · exact h2

theorem ne_Q {C : Circuit} {G x y Sx Sy T Q a b : Nat} (h : Prof2 C G x y Sx Sy T Q a b)
    {q i : Nat} (hia : i ≠ a) (hib : i ≠ b)
    (hr : (C.getD q GATE_DEFAULT).lhs = .inp i ∨ (C.getD q GATE_DEFAULT).rhs = .inp i) :
    q ≠ Q := by
  intro he
  rw [he] at hr
  rcases reads_mem_pair h.readsQ hr with h1 | h1
  · exact hia h1
  · exact hib h1

/-- With both sides gate sides and the XOR gates `q3, Sx, Sy, T, Q, q1, q2`, a reader of an
input other than `x, y` and other than `Q` is `q1`, `q2` or `q3`. -/
theorem slot {C : Circuit} {G x y Sx Sy T Q a b : Nat} (h : Prof2 C G x y Sx Sy T Q a b)
    {Rx Ry : Nat}
    (hSxo : ((C.getD Sx GATE_DEFAULT).lhs = .inp x ∧ (C.getD Sx GATE_DEFAULT).rhs = .gate Rx) ∨
      ((C.getD Sx GATE_DEFAULT).lhs = .gate Rx ∧ (C.getD Sx GATE_DEFAULT).rhs = .inp x))
    (hSyo : ((C.getD Sy GATE_DEFAULT).lhs = .inp y ∧ (C.getD Sy GATE_DEFAULT).rhs = .gate Ry) ∨
      ((C.getD Sy GATE_DEFAULT).lhs = .gate Ry ∧ (C.getD Sy GATE_DEFAULT).rhs = .inp y))
    {q1 q2 q3 : Nat}
    (hall7 : ∀ q, q < C.length → ∀ s, (C.getD q GATE_DEFAULT).fn = .xorLike s →
      q = q3 ∨ q = Sx ∨ q = Sy ∨ q = T ∨ q = Q ∨ q = q1 ∨ q = q2)
    {q i : Nat} (hq : q < C.length) (hix : i ≠ x) (hiy : i ≠ y) (hqQ : q ≠ Q)
    (hr : (C.getD q GATE_DEFAULT).lhs = .inp i ∨ (C.getD q GATE_DEFAULT).rhs = .inp i) :
    q = q1 ∨ q = q2 ∨ q = q3 := by
  obtain ⟨fq, hfq⟩ : ∃ f, (C.getD q GATE_DEFAULT).fn = f := ⟨_, rfl⟩
  cases fq with
  | andLike a2 b2 c2 =>
      exfalso
      rcases h.base.and_input q hq a2 b2 c2 hfq i hr with he | he
      · rw [he, h.base.lhsG, h.base.rhsG] at hr
        rcases hr with h1 | h1
        · cases h1
          exact hix rfl
        · cases h1
          exact hiy rfl
      · exact h.T_ne_of_inp hr he
  | xorLike s2 =>
      rcases hall7 q hq s2 hfq with he | he | he | he | he | he | he
      · exact Or.inr (Or.inr he)
      · exfalso
        rw [he] at hr
        exact hix (side_reads hSxo hr)
      · exfalso
        rw [he] at hr
        exact hiy (side_reads hSyo hr)
      · exact absurd he (h.T_ne_of_inp hr)
      · exact absurd he hqQ
      · exact Or.inl he
      · exact Or.inr (Or.inl he)

/-- An anchor of a gate side reading `j` is `j ⊕ U` with a gate `U`. -/
theorem anchor_ops (r : Nat) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C)
    {S R q j : Nat} (hq : q < C.length) (ha : AncAfter C S (.gate R) q)
    (hj : (C.getD q GATE_DEFAULT).lhs = .inp j ∨ (C.getD q GATE_DEFAULT).rhs = .inp j) :
    ∃ U, ((C.getD q GATE_DEFAULT).lhs = .inp j ∧ (C.getD q GATE_DEFAULT).rhs = .gate U) ∨
      ((C.getD q GATE_DEFAULT).lhs = .gate U ∧ (C.getD q GATE_DEFAULT).rhs = .inp j) := by
  have hprof := MOD3_profile r 6 (by omega)
  have hc := no_const_operand_of_lengthMinimal hmin hprof hq
  rw [← getD_ops hq] at hc
  obtain ⟨_, hiff⟩ := ha
  rw [inpAfter_gateV, inpAfter_gateV] at hiff
  rcases hj with h1 | h1
  · have hr : ¬ KnuthAnchor.IsInp (C.getD q GATE_DEFAULT).rhs := hiff.mp ⟨j, h1⟩
    obtain ⟨W, hW⟩ : ∃ W, (C.getD q GATE_DEFAULT).rhs = W := ⟨_, rfl⟩
    cases W with
    | inp k => exact (hr ⟨k, hW⟩).elim
    | const b0 => exact (hc (Or.inr ⟨b0, hW⟩)).elim
    | gate U => exact ⟨U, Or.inl ⟨h1, hW⟩⟩
  · have hl : ¬ KnuthAnchor.IsInp (C.getD q GATE_DEFAULT).lhs := fun hl => hiff.mp hl ⟨j, h1⟩
    obtain ⟨W, hW⟩ : ∃ W, (C.getD q GATE_DEFAULT).lhs = W := ⟨_, rfl⟩
    cases W with
    | inp k => exact (hl ⟨k, hW⟩).elim
    | const b0 => exact (hc (Or.inl ⟨b0, hW⟩)).elim
    | gate U => exact ⟨U, Or.inr ⟨hW, h1⟩⟩

theorem refs_of {g : GateDef} {k : Nat} (h : g.lhs = .gate k ∨ g.rhs = .gate k) :
    refsGateB g k = true := by
  rcases h with h1 | h1
  · exact KnuthCritical.refsGateB_of_lhs h1
  · exact KnuthCritical.refsGateB_of_rhs h1

theorem kindB_isAnd {g : GateDef} {c : Bool} (h : isAndFn g.fn = c) (b : Bool) :
    kindB b g = (c == b) := by
  unfold kindB
  rw [h]

theorem ne_of_kind {C : Circuit} {p q : Nat} (h1 : isAndFn (C.getD p GATE_DEFAULT).fn = true)
    (h2 : isAndFn (C.getD q GATE_DEFAULT).fn = false) : p ≠ q := by
  intro he
  rw [he, h2] at h1
  cases h1

theorem mf3_lift (b : Bool) (D : Circuit) (v : Nat → Bool) :
    ∃ u : Nat → Bool, u 3 = b ∧ u 4 = u 5 ∧
      runCircuitAux v [] (KnuthPairRestrict.mergeFix 3 b D) = runCircuitAux u [] D := by
  unfold KnuthPairRestrict.mergeFix mergeLast
  rw [runCircuitAux_fixInput, runCircuitAux_relabel, runCircuitAux_negateInput,
    runCircuitAux_relabel]
  exact ⟨_, by simp [flipAt, mergeMap, swapIdx, upd], by simp [flipAt, mergeMap, swapIdx, upd],
    rfl⟩

theorem mf_lhs (b : Bool) (σ : Nat → Nat) (C : Circuit) {q : Nat} (hq : q < C.length) :
    ((KnuthPairRestrict.mergeFix 3 b (relabel σ C)).getD q GATE_DEFAULT).lhs =
      fixInputWire (3 + 1) b (relabelWire (swapIdx 3 (3 + 1)) (relabelWire (mergeMap (3 + 2))
        (relabelWire σ (C.getD q GATE_DEFAULT).lhs))) := by
  rw [mf_getD 3 b (relabel σ C) (by simpa using hq), KnuthCritTransfer.relabel_getD σ hq] <;> rfl

theorem mf_rhs (b : Bool) (σ : Nat → Nat) (C : Circuit) {q : Nat} (hq : q < C.length) :
    ((KnuthPairRestrict.mergeFix 3 b (relabel σ C)).getD q GATE_DEFAULT).rhs =
      fixInputWire (3 + 1) b (relabelWire (swapIdx 3 (3 + 1)) (relabelWire (mergeMap (3 + 2))
        (relabelWire σ (C.getD q GATE_DEFAULT).rhs))) := by
  rw [mf_getD 3 b (relabel σ C) (by simpa using hq), KnuthCritTransfer.relabel_getD σ hq] <;> rfl

theorem mf_gate (b : Bool) (σ : Nat → Nat) (C : Circuit) {q k : Nat} (hq : q < C.length)
    (e : (C.getD q GATE_DEFAULT).lhs = .gate k ∨ (C.getD q GATE_DEFAULT).rhs = .gate k) :
    ((KnuthPairRestrict.mergeFix 3 b (relabel σ C)).getD q GATE_DEFAULT).lhs = .gate k ∨
      ((KnuthPairRestrict.mergeFix 3 b (relabel σ C)).getD q GATE_DEFAULT).rhs = .gate k := by
  rcases e with e | e
  · left
    rw [mf_lhs b σ C hq, e] <;> rfl
  · right
    rw [mf_rhs b σ C hq, e] <;> rfl

theorem kind_mf (σ : Nat → Nat) (b : Bool) (C : Circuit) {q : Nat} (hq : q < C.length) :
    isAndFn ((KnuthPairRestrict.mergeFix 3 b (relabel σ C)).getD q GATE_DEFAULT).fn =
      isAndFn (C.getD q GATE_DEFAULT).fn := by
  rw [mf_getD 3 b (relabel σ C) (by simpa using hq), isAndFn_mf,
    KnuthCritTransfer.relabel_getD σ hq] <;> rfl

theorem acount_mf (σ : Nat → Nat) (b : Bool) (C : Circuit) :
    Acount (KnuthPairRestrict.mergeFix 3 b (relabel σ C)) = Acount C := by
  have h := kcount_add_kin true (c := C) (c' := KnuthPairRestrict.mergeFix 3 b (relabel σ C))
    (by simp) (S := []) List.nodup_nil (fun q hq => by simp at hq)
    (fun q hq _ => kind_mf σ b C hq)
  rw [kcount_true, kcount_true] at h
  have h1 : kin true C [] = 0 := rfl
  have h2 : kin true (KnuthPairRestrict.mergeFix 3 b (relabel σ C)) [] = 0 := rfl
  omega

/-- Six local degenerations of a twelve-gate circuit for a critical `MOD₃` on four inputs leave
the six-gate critical circuit, so they contain the AND count minus two. -/
theorem exact4_false {c0 : Circuit} {r' : Nat} (hwf0 : WFFrom 0 c0) (hres : r' % 3 = 2)
    (hcomp0 : ∀ v, circuitOutput c0 v = MOD 3 r' 4 v) (hlen0 : c0.length ≤ 12)
    (S : List Nat) (hnd : S.Nodup) (hS6 : S.length = 6)
    (hS : ∀ q ∈ S, q < c0.length ∧ LocalDegen c0 q)
    (hcount : Acount c0 ≠ kin true c0 S + 2) : False := by
  obtain ⟨d, hdwf, hdcomp, hdlen, -, -, hexact⟩ :=
    shorten_graph_exact (MOD3_not_const r' 4 (by omega)) (MOD3_not_proj r' 4 (by omega))
      hwf0 hcomp0 hnd hS
  have hK4 : knuthK 4 r' = 6 := by
    unfold knuthK knuthDelta
    split <;> omega
  have hlow := kLower_four r' d hdwf hdcomp
  have hd6 : d.length = 6 := by omega
  obtain ⟨hAd, -, -⟩ := hexact (by omega)
  have hcrit := crit_K2 (D := d)
    ⟨hdwf, fun v => by rw [hdcomp v, MOD_mod_residue 3 r' 4 v, hres], hd6⟩
  omega

/-- **The merge `a = b` at `x = α`.** If `B` reads `T` and an AND gate `T2` reads `T` too, the
merge of the leaves of `Q` with `x` fixed at its expensive bit makes `G`, `Q`, `T` constant and
`Sx, B, T2` degenerate: six positions, two of them AND gates, against `A = 5`. -/
theorem merge_kill (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {G x y Sx Sy T Q a b : Nat} (h : Prof2 C G x y Sx Sy T Q a b) (hA5 : Acount C = 5)
    {B T2 : Nat} (hB : B < C.length) (hBk : isAndFn (C.getD B GATE_DEFAULT).fn = false)
    (hBT : (C.getD B GATE_DEFAULT).lhs = .gate T ∨ (C.getD B GATE_DEFAULT).rhs = .gate T)
    (hBSx : B ≠ Sx) (hT2 : T2 < C.length) (hT2k : isAndFn (C.getD T2 GATE_DEFAULT).fn = true)
    (hT2T : (C.getD T2 GATE_DEFAULT).lhs = .gate T ∨ (C.getD T2 GATE_DEFAULT).rhs = .gate T) :
    False := by
  have hwf := hmin.wf
  obtain ⟨α, β, γ, hfG⟩ := h.base.andG
  obtain ⟨s, hfT⟩ := h.xorT
  obtain ⟨sQ, hfQ⟩ := h.xorQ
  obtain ⟨sx, hfSx⟩ := h.base.xorSx
  have hthr := h.thr_x r hδ hmin hlen hfG
  have hres : (r + 1 + 2 * bn α) % 3 = 2 := by
    have hb := bn_le α
    unfold fixThr knuthDelta at hthr
    rw [ite_eq_right hδ] at hthr
    split at hthr <;> omega
  have hax := h.a_ne_x r hδ hmin hlen
  have hbx := h.b_ne_x r hδ hmin hlen
  have hGk : isAndFn (C.getD G GATE_DEFAULT).fn = true := by rw [hfG]; rfl
  have hSxk : isAndFn (C.getD Sx GATE_DEFAULT).fn = false := by rw [hfSx]; rfl
  have hQk : isAndFn (C.getD Q GATE_DEFAULT).fn = false := by rw [hfQ]; rfl
  have hTk : isAndFn (C.getD T GATE_DEFAULT).fn = false := by rw [hfT]; rfl
  have hGT := h.G_lt_T hwf
  have hQT := h.Q_lt_T hwf
  have hTB : T < B := gate_operand_lt hwf hB hBT
  have hTT2 : T < T2 := gate_operand_lt hwf hT2 hT2T
  have e1 := h.base.Sx_ne_G
  have e2 := ne_of_kind hGk hQk
  have e3 := h.Q_ne_Sx r hδ hmin hlen
  have e4 : Sx ≠ T := h.T_ne_of_inp h.base.readSx
  have e5 := ne_of_kind hT2k hSxk
  have e6 := ne_of_kind hT2k hBk
  have hnd : [G, Sx, Q, T, B, T2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    omega
  obtain ⟨σ, D, dmin, dlen, -, hσa, hσb, hσx, hget⟩ :=
    KnuthPairRestrict.exists_triple_last (k := 3) hmin h.ha h.hb h.base.hx h.hab hax hbx
  have hD : D = relabel σ C := by
    apply List.ext_get
    · simpa using dlen
    · intro i hi hri
      rw [hget i (by omega) hi]
      simp [relabel]
  subst hD
  have hwf' := KnuthPairRestrict.WFFrom_mergeFix 3 α (relabel σ C) dmin.wf
  have hcomp' := KnuthPairRestrict.mergeFix_computes (k := 3) dmin.computes α
  have hlen' : (KnuthPairRestrict.mergeFix 3 α (relabel σ C)).length = C.length := by simp
  have hlift : ∀ v, ∃ U : Nat → Bool, U x = α ∧ U a = U b ∧
      runCircuitAux v [] (KnuthPairRestrict.mergeFix 3 α (relabel σ C)) =
        runCircuitAux U [] C := by
    intro v
    obtain ⟨u, hu3, hu45, hrun⟩ := mf3_lift α (relabel σ C) v
    refine ⟨fun m => u (σ m), ?_, ?_, ?_⟩
    · show u (σ x) = α
      rw [hσx]
      exact hu3
    · show u (σ a) = u (σ b)
      rw [hσa, hσb]
      exact hu45
    · rw [hrun, runCircuitAux_relabel]
  have hGc : ∀ v, (runCircuitAux v [] (KnuthPairRestrict.mergeFix 3 α (relabel σ C))).getD G
      false = γ := by
    intro v
    obtain ⟨U, hUx, -, hrun⟩ := hlift v
    rw [hrun, h.G_val hwf hfG U, hUx]
    cases α <;> cases U y <;> cases β <;> cases γ <;> rfl
  have hQc : ∀ v, (runCircuitAux v [] (KnuthPairRestrict.mergeFix 3 α (relabel σ C))).getD Q
      false = sQ := by
    intro v
    obtain ⟨U, -, hUab, hrun⟩ := hlift v
    rw [hrun, h.Q_val hwf hfQ U, hUab]
    cases U b <;> cases sQ <;> rfl
  have hTc : ∀ v, (runCircuitAux v [] (KnuthPairRestrict.mergeFix 3 α (relabel σ C))).getD T
      false = xor (xor sQ γ) s := by
    intro v
    obtain ⟨U, -, -, hrun⟩ := hlift v
    rw [hrun, h.T_val hwf hfT U, ← hrun, hQc v, hGc v]
  have hS : ∀ q ∈ [G, Sx, Q, T, B, T2],
      q < (KnuthPairRestrict.mergeFix 3 α (relabel σ C)).length ∧
        LocalDegen (KnuthPairRestrict.mergeFix 3 α (relabel σ C)) q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hlen']
    rcases hq with he | he | he | he | he | he <;> rw [he]
    · exact ⟨h.base.hG, Or.inl ⟨γ, hGc⟩⟩
    · refine ⟨h.base.hSx, localDegen_of_const_operand hwf' (by rw [hlen']; exact h.base.hSx) α ?_⟩
      rcases h.base.readSx with h1 | h1
      · left
        intro v
        rw [mf_lhs α σ C h.base.hSx, h1]
        simp [relabelWire, hσx, mergeMap, swapIdx, fixInputWire, getWire]
      · right
        intro v
        rw [mf_rhs α σ C h.base.hSx, h1]
        simp [relabelWire, hσx, mergeMap, swapIdx, fixInputWire, getWire]
    · exact ⟨h.hQ, Or.inl ⟨sQ, hQc⟩⟩
    · exact ⟨h.base.hT, Or.inl ⟨_, hTc⟩⟩
    · exact ⟨hB, localDegen_of_reads_const hwf' (by rw [hlen']; exact hB) _ hTc
        (mf_gate α σ C hB hBT)⟩
    · exact ⟨hT2, localDegen_of_reads_const hwf' (by rw [hlen']; exact hT2) _ hTc
        (mf_gate α σ C hT2 hT2T)⟩
  have hSlt : ∀ q ∈ [G, Sx, Q, T, B, T2], q < C.length := fun q hq => by
    have := (hS q hq).1
    rw [hlen'] at this
    exact this
  have hkin : kin true C [G, Sx, Q, T, B, T2] = 2 := by
    rw [kin_cons, kin_cons, kin_cons, kin_cons, kin_cons, kin_cons, kindB_isAnd hGk,
      kindB_isAnd hSxk, kindB_isAnd hQk, kindB_isAnd hTk, kindB_isAnd hBk, kindB_isAnd hT2k]
    rfl
  have hkc := kin_congr true (c := C) (c' := KnuthPairRestrict.mergeFix 3 α (relabel σ C))
    (S := [G, Sx, Q, T, B, T2]) (fun q hq => kind_mf σ α C (hSlt q hq))
  have hac := acount_mf σ α C
  exact exact4_false hwf' hres hcomp' (by rw [hlen']; exact hlen) [G, Sx, Q, T, B, T2] hnd rfl
    hS (by omega)

/-- **`A ≠ b' ⊕ T`.** At the expensive bit of `x`, `G` is constant, `T ≡ Q`, and `A` would be
a copy of the other leaf `a'`: with `Sx`, four degenerate positions. -/
theorem UA_ne_T (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {G x y Sx Sy T Q a b : Nat} (h : Prof2 C G x y Sx Sy T Q a b) {Rx : Nat}
    (hSxo : ((C.getD Sx GATE_DEFAULT).lhs = .inp x ∧ (C.getD Sx GATE_DEFAULT).rhs = .gate Rx) ∨
      ((C.getD Sx GATE_DEFAULT).lhs = .gate Rx ∧ (C.getD Sx GATE_DEFAULT).rhs = .inp x))
    {a' b' : Nat} (hab' : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a))
    {A UA : Nat} (hAl : A < C.length) {sA : Bool}
    (hfA : (C.getD A GATE_DEFAULT).fn = .xorLike sA)
    (hAo : ((C.getD A GATE_DEFAULT).lhs = .inp b' ∧ (C.getD A GATE_DEFAULT).rhs = .gate UA) ∨
      ((C.getD A GATE_DEFAULT).lhs = .gate UA ∧ (C.getD A GATE_DEFAULT).rhs = .inp b')) :
    UA ≠ T := by
  intro hUT
  rw [hUT] at hAo
  have hwf := hmin.wf
  obtain ⟨α, β, γ, hfG⟩ := h.base.andG
  obtain ⟨s, hfT⟩ := h.xorT
  obtain ⟨sQ, hfQ⟩ := h.xorQ
  have hthr := h.thr_x r hδ hmin hlen hfG
  have hax := h.a_ne_x r hδ hmin hlen
  have hbx := h.b_ne_x r hδ hmin hlen
  have ha'x : a' ≠ x := by omega
  have hb'x : b' ≠ x := by omega
  have hAb' : (C.getD A GATE_DEFAULT).lhs = .inp b' ∨ (C.getD A GATE_DEFAULT).rhs = .inp b' := by
    rcases hAo with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hAT' : (C.getD A GATE_DEFAULT).lhs = .gate T ∨ (C.getD A GATE_DEFAULT).rhs = .gate T := by
    rcases hAo with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr h2
    · exact Or.inl h1
  have hGT := h.G_lt_T hwf
  have hTA : T < A := gate_operand_lt hwf hAl hAT'
  have hSxT : Sx ≠ T := h.T_ne_of_inp h.base.readSx
  have hSxA : Sx ≠ A := by
    intro he
    rw [he] at hSxo
    exact hb'x (side_reads hSxo hAb')
  have e1 := h.base.Sx_ne_G
  have hnd : [G, Sx, T, A].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    omega
  have hGv : ∀ v : Nat → Bool, v x = α → (runCircuitAux v [] C).getD G false = γ := by
    intro v hv
    rw [h.G_val hwf hfG v, hv]
    cases α <;> cases v y <;> cases β <;> cases γ <;> rfl
  apply fix_on_false6 r hδ hmin hlen h.base.hx α [G, Sx, T, A] hnd (by simp [hthr])
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with he | he | he | he <;> rw [he]
  · exact ⟨h.base.hG, degenOn_const γ hGv⟩
  · exact ⟨h.base.hSx, degenOn_reads hwf α h.base.hSx h.base.readSx⟩
  · refine ⟨h.base.hT, .gate Q, xor γ s, fun k hk => ?_, fun j hj => Wire.noConfusion hj,
      fun v hv => ?_⟩
    · cases hk
      exact h.Q_lt_T hwf
    · rw [h.T_val hwf hfT v, hGv v hv]
      show _ = xor ((runCircuitAux v [] C).getD Q false) (xor γ s)
      cases (runCircuitAux v [] C).getD Q false <;> cases γ <;> cases s <;> rfl
  · refine ⟨hAl, .inp a', xor (xor (xor sQ γ) s) sA, fun _ hk => Wire.noConfusion hk,
      fun j hj => by cases hj; exact ha'x, fun v hv => ?_⟩
    rw [xor_val_ops hwf hAl hfA hAo v]
    show xor (xor (v b') ((runCircuitAux v [] C).getD T false)) sA = xor (v a') _
    rw [h.T_val hwf hfT v, hGv v hv, h.Q_val hwf hfQ v]
    rcases hab' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
      cases v a <;> cases v b <;> cases sQ <;> cases γ <;> cases s <;> cases sA <;> rfl

/-- The first gate `F` outside `[G, Q, T, P]` is an XOR `j ⊕ U` only with `U = T`: `U = P` is a
private chain. -/
theorem op_T (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {G x y Sx Sy T Q a b : Nat} (h : Prof2 C G x y Sx Sy T Q a b)
    {P F U j i1 i2 RP : Nat} (hP : P < C.length) {sP : Bool}
    (hfP : (C.getD P GATE_DEFAULT).fn = .xorLike sP)
    (hPr : KnuthMixedReaders.ReadsPair (C.getD P GATE_DEFAULT) i1 i2)
    (hRPonly : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) P = true → q = RP)
    (hF : F < C.length) (hFmin : ∀ k, k < F → k ∈ [G, Q, T, P]) (hFT : F ≠ T) {sF : Bool}
    (hfF : (C.getD F GATE_DEFAULT).fn = .xorLike sF)
    (hops : ((C.getD F GATE_DEFAULT).lhs = .inp j ∧ (C.getD F GATE_DEFAULT).rhs = .gate U) ∨
      ((C.getD F GATE_DEFAULT).lhs = .gate U ∧ (C.getD F GATE_DEFAULT).rhs = .inp j)) :
    U = T := by
  have hwf := hmin.wf
  have hread : (C.getD F GATE_DEFAULT).lhs = .gate U ∨ (C.getD F GATE_DEFAULT).rhs = .gate U := by
    rcases hops with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr h2
    · exact Or.inl h1
  rcases gate_TP hwf hF hFmin hFT h.base.onlyT h.onlyQ hread with h1 | h1
  · exact h1
  · exfalso
    rw [h1] at hops hread
    have hFRP := hRPonly F hF (refs_of hread)
    exact chain_close r hδ hmin hlen h.base hP hfP hPr
      (fun q hq hr => (hRPonly q hq hr).trans hFRP.symm) hF hfF hops

theorem close113 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {G x y Sx Sy T Q a b : Nat} (h : Prof2 C G x y Sx Sy T Q a b) (hA5 : Acount C = 5)
    {Rx Ry : Nat}
    (hSxo : ((C.getD Sx GATE_DEFAULT).lhs = .inp x ∧ (C.getD Sx GATE_DEFAULT).rhs = .gate Rx) ∨
      ((C.getD Sx GATE_DEFAULT).lhs = .gate Rx ∧ (C.getD Sx GATE_DEFAULT).rhs = .inp x))
    (hSyo : ((C.getD Sy GATE_DEFAULT).lhs = .inp y ∧ (C.getD Sy GATE_DEFAULT).rhs = .gate Ry) ∨
      ((C.getD Sy GATE_DEFAULT).lhs = .gate Ry ∧ (C.getD Sy GATE_DEFAULT).rhs = .inp y))
    {a' b' u u' : Nat} (hab' : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a))
    (hu : u < 6) (hu' : u' < 6) (hua : u ≠ a) (hub : u ≠ b)
    (hu'x : u' ≠ x) (hu'y : u' ≠ y) (hu'a : u' ≠ a) (hu'b : u' ≠ b)
    {P A B UA UB : Nat} (hP : P < C.length) {sP : Bool}
    (hfP : (C.getD P GATE_DEFAULT).fn = .xorLike sP)
    (hPr : KnuthMixedReaders.ReadsPair (C.getD P GATE_DEFAULT) a' u)
    (hAl : A < C.length) {sA : Bool} (hfA : (C.getD A GATE_DEFAULT).fn = .xorLike sA)
    (hAo : ((C.getD A GATE_DEFAULT).lhs = .inp b' ∧ (C.getD A GATE_DEFAULT).rhs = .gate UA) ∨
      ((C.getD A GATE_DEFAULT).lhs = .gate UA ∧ (C.getD A GATE_DEFAULT).rhs = .inp b'))
    (hBl : B < C.length) {sB : Bool} (hfB : (C.getD B GATE_DEFAULT).fn = .xorLike sB)
    (hBo : ((C.getD B GATE_DEFAULT).lhs = .inp u' ∧ (C.getD B GATE_DEFAULT).rhs = .gate UB) ∨
      ((C.getD B GATE_DEFAULT).lhs = .gate UB ∧ (C.getD B GATE_DEFAULT).rhs = .inp u'))
    (hall : ∀ q, q < C.length → ∀ s, (C.getD q GATE_DEFAULT).fn = .xorLike s →
      q = Sx ∨ q = Sy ∨ q = T ∨ q = Q ∨ q = P ∨ q = A ∨ q = B)
    (honlyu : ∀ q, q < C.length →
      ((C.getD q GATE_DEFAULT).lhs = .inp u ∨ (C.getD q GATE_DEFAULT).rhs = .inp u) → q = P)
    (honlyu' : ∀ q, q < C.length →
      ((C.getD q GATE_DEFAULT).lhs = .inp u' ∨ (C.getD q GATE_DEFAULT).rhs = .inp u') → q = B) :
    False := by
  have hwf := hmin.wf
  obtain ⟨α, β, γ, hfG⟩ := h.base.andG
  obtain ⟨s, hfT⟩ := h.xorT
  obtain ⟨sQ, hfQ⟩ := h.xorQ
  have hax := h.a_ne_x r hδ hmin hlen
  have hbx := h.b_ne_x r hδ hmin hlen
  have ha6 := h.ha
  have hb6 := h.hb
  have ha'6 : a' < 6 := by omega
  have ha'u : a' ≠ u := by omega
  have hUA := UA_ne_T r hδ hmin hlen h hSxo hab' hAl hfA hAo
  obtain ⟨RP, -, -, hRPonly⟩ := pair_xor_reader r hδ hmin hlen hP ha'6 hu ha'u hfP hPr
  have hPlast := pair_xor_not_last hwf hmin.computes hP ha'6 hu ha'u hfP hPr
  have hGT := h.G_lt_T hwf
  have hQT := h.Q_lt_T hwf
  have hPT : P ≠ T := h.T_ne_of_inp hPr.reads_left
  have hAgate : (C.getD A GATE_DEFAULT).lhs = .gate UA ∨ (C.getD A GATE_DEFAULT).rhs = .gate UA := by
    rcases hAo with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr h2
    · exact Or.inl h1
  have hAinp : (C.getD A GATE_DEFAULT).lhs = .inp b' ∨ (C.getD A GATE_DEFAULT).rhs = .inp b' := by
    rcases hAo with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hBinp : (C.getD B GATE_DEFAULT).lhs = .inp u' ∨ (C.getD B GATE_DEFAULT).rhs = .inp u' := by
    rcases hBo with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hAG : A ≠ G := fun he => by rw [he, hfG] at hfA; cases hfA
  have hAQ : A ≠ Q := fun he => pair_ne_gate h.readsQ hAgate he.symm
  have hAT : A ≠ T := h.T_ne_of_inp hAinp
  have hAP : A ≠ P := fun he => pair_ne_gate hPr hAgate he.symm
  obtain ⟨F, ⟨hF, hFnot⟩, hFmin⟩ := exists_min_of (fun k => k < C.length ∧ k ∉ [G, Q, T, P]) A
    ⟨hAl, by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hAG, hAQ, hAT, hAP⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hFnot
  obtain ⟨hFG, hFQ, hFT, hFP⟩ := hFnot
  have hFmem : ∀ k, k < F → k ∈ [G, Q, T, P] := fun k hk =>
    Classical.byContradiction fun hn => hFmin k hk ⟨by omega, hn⟩
  obtain ⟨fF, hfF⟩ : ∃ f, (C.getD F GATE_DEFAULT).fn = f := ⟨_, rfl⟩
  cases fF with
  | andLike aF bF cF =>
      have hprof := MOD3_profile r 6 (by omega)
      have hFc := no_const_operand_of_lengthMinimal hmin hprof hF
      have hFd := no_duplicate_operand_of_lengthMinimal hmin hprof hF
      rw [← getD_ops hF] at hFc hFd
      have hwire : ∀ w : Wire,
          ((C.getD F GATE_DEFAULT).lhs = w ∨ (C.getD F GATE_DEFAULT).rhs = w) →
          w = .gate T ∨ w = .gate P := by
        intro w hw
        cases w with
        | inp i =>
            rcases h.base.and_input F hF aF bF cF hfF i hw with he | he
            · exact absurd he hFG
            · exact absurd he hFT
        | const c0 =>
            exfalso
            rcases hw with h1 | h1
            · exact hFc (Or.inl ⟨c0, h1⟩)
            · exact hFc (Or.inr ⟨c0, h1⟩)
        | gate U =>
            rcases gate_TP hwf hF hFmem hFT h.base.onlyT h.onlyQ hw with h1 | h1
            · rw [h1]
              exact Or.inl rfl
            · rw [h1]
              exact Or.inr rfl
      obtain ⟨bb, hbb, hFPr⟩ : ∃ bb, (((C.getD F GATE_DEFAULT).lhs = .gate T ∧ bb = aF) ∨
          ((C.getD F GATE_DEFAULT).rhs = .gate T ∧ bb = bF)) ∧
          refsGateB (C.getD F GATE_DEFAULT) P = true := by
        rcases hwire _ (Or.inl rfl) with hl | hl <;> rcases hwire _ (Or.inr rfl) with hr | hr
        · exact absurd (hl.trans hr.symm) hFd
        · exact ⟨aF, Or.inl ⟨hl, rfl⟩, KnuthCritical.refsGateB_of_rhs hr⟩
        · exact ⟨bF, Or.inr ⟨hr, rfl⟩, KnuthCritical.refsGateB_of_lhs hl⟩
        · exact absurd (hl.trans hr.symm) hFd
      have hFRP : F = RP := hRPonly F hF hFPr
      exact KnuthSixMixed.input_blocker3_false6 r hwf hmin.computes u hu (fun q => q = P) F hF
        aF bF cF bb hfF T hbb (fun q hq hr => Or.inl (honlyu q hq hr))
        (fun q s' hq hs hr => by
          have hs' : s' = P := hs
          rw [hs'] at hr
          exact Or.inr ((hRPonly q hq (refs_of hr)).trans hFRP.symm))
        (by show ¬ (T = P); exact fun he => hPT he.symm)
        (by show ¬ (C.length - 1 = P); omega)
        (Ne.symm hax) (Ne.symm hbx) h.hab α (xor bb (xor sQ (xor γ s))) false
        (fun v hvx hva hvb => by
          rw [h.T_val hwf hfT v, h.Q_val hwf hfQ v, h.G_val hwf hfG v, hvx, hva, hvb]
          cases bb <;> cases sQ <;> cases γ <;> cases s <;> cases α <;> cases v y <;>
            cases β <;> rfl)
  | xorLike sF =>
      rcases hall F hF sF hfF with he | he | he | he | he | he | he
      · have hUT := op_T r hδ hmin hlen h hP hfP hPr hRPonly hF hFmem hFT hfF (j := x) (U := Rx)
          (by rw [he]; exact hSxo)
        exact h.VT_x r hδ hmin hlen hSxo (by rw [hUT])
      · have hUT := op_T r hδ hmin hlen h hP hfP hPr hRPonly hF hFmem hFT hfF (j := y) (U := Ry)
          (by rw [he]; exact hSyo)
        exact h.VT_y r hδ hmin hlen hSyo (by rw [hUT])
      · exact hFT he
      · exact hFQ he
      · exact hFP he
      · exact hUA (op_T r hδ hmin hlen h hP hfP hPr hRPonly hF hFmem hFT hfF (j := b') (U := UA)
          (by rw [he]; exact hAo))
      · have hUT := op_T r hδ hmin hlen h hP hfP hPr hRPonly hF hFmem hFT hfF (j := u') (U := UB)
          (by rw [he]; exact hBo)
        rw [hUT] at hBo
        have hBT : (C.getD B GATE_DEFAULT).lhs = .gate T ∨
            (C.getD B GATE_DEFAULT).rhs = .gate T := by
          rcases hBo with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr h2
          · exact Or.inl h1
        have hTB : T < B := gate_operand_lt hwf hBl hBT
        have hBSx : B ≠ Sx := fun he' => hu'x (side_reads hSxo (by rw [← he']; exact hBinp))
        by_cases hT2 : ∃ T2, T2 < C.length ∧ isAndFn (C.getD T2 GATE_DEFAULT).fn = true ∧
            ((C.getD T2 GATE_DEFAULT).lhs = .gate T ∨ (C.getD T2 GATE_DEFAULT).rhs = .gate T)
        · obtain ⟨T2, hT2l, hT2k, hT2T⟩ := hT2
          exact merge_kill r hδ hmin hlen h hA5 hBl (by rw [hfB]; rfl) hBT hBSx hT2l hT2k hT2T
        · have honlyTB : ∀ q, q < C.length →
              ((C.getD q GATE_DEFAULT).lhs = .gate T ∨ (C.getD q GATE_DEFAULT).rhs = .gate T) →
              q = B := by
            intro q hq hr
            obtain ⟨fq, hfq⟩ : ∃ f, (C.getD q GATE_DEFAULT).fn = f := ⟨_, rfl⟩
            cases fq with
            | andLike a2 b2 c2 => exact (hT2 ⟨q, hq, by rw [hfq]; rfl, hr⟩).elim
            | xorLike s2 =>
                rcases hall q hq s2 hfq with e | e | e | e | e | e | e
                · exfalso
                  rw [e] at hr
                  exact h.VT_x r hδ hmin hlen hSxo (by rw [side_gate hSxo hr])
                · exfalso
                  rw [e] at hr
                  exact h.VT_y r hδ hmin hlen hSyo (by rw [side_gate hSyo hr])
                · exfalso
                  rw [e] at hr
                  have := gate_operand_lt hwf h.base.hT hr
                  omega
                · exact absurd e.symm (pair_ne_gate h.readsQ hr)
                · exact absurd e.symm (pair_ne_gate hPr hr)
                · exfalso
                  rw [e] at hr
                  exact hUA (side_gate hAo hr).symm
                · exact e
          have hGQ : G ≠ Q := fun he' => by rw [he', hfQ] at hfG; cases hfG
          have hG' := h.base.hG
          have hQ' := h.hQ
          have hT' := h.base.hT
          have hxu : x ≠ u' := Ne.symm hu'x
          have hyu : y ≠ u' := Ne.symm hu'y
          have hau : a ≠ u' := Ne.symm hu'a
          have hbu : b ≠ u' := Ne.symm hu'b
          have hTeq : ∀ v, (runCircuitAux (upd v u' (!v u')) [] C).getD T false =
              (runCircuitAux v [] C).getD T false := by
            intro v
            rw [h.T_val hwf hfT, h.T_val hwf hfT, h.Q_val hwf hfQ, h.Q_val hwf hfQ,
              h.G_val hwf hfG, h.G_val hwf hfG]
            simp only [upd, ite_eq_right hxu, ite_eq_right hyu, ite_eq_right hau, ite_eq_right hbu]
          have hflip : ∀ v, (runCircuitAux (upd v u' (!v u')) [] C).getD B false =
              !(runCircuitAux v [] C).getD B false := by
            intro v
            have hu'u' : upd v u' (!v u') u' = !v u' := by simp [upd]
            rw [xor_val_ops hwf hBl hfB hBo, xor_val_ops hwf hBl hfB hBo]
            show xor (xor (upd v u' (!v u') u')
                ((runCircuitAux (upd v u' (!v u')) [] C).getD T false)) sB =
              !(xor (xor (v u') ((runCircuitAux v [] C).getD T false)) sB)
            rw [hu'u', hTeq v]
            cases v u' <;> cases (runCircuitAux v [] C).getD T false <;> cases sB <;> rfl
          have hcut := KnuthSixCut.cut_six r hδ hwf hmin.computes hu' hBl [G, Q, T]
            (by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true]
              omega)
            (fun p hp => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              omega)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
            (fun q hq hr => Or.inr (honlyu' q hq hr))
            (fun p hp q hq hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with e | e | e <;> rw [e] at hr
              · exact Or.inl (by rw [h.base.onlyT q hq (refs_of hr)]; simp)
              · exact Or.inl (by rw [h.onlyQ q hq (refs_of hr)]; simp)
              · exact Or.inr (honlyTB q hq hr))
            hflip
          have hk : kin true C [G, Q, T] = 1 := by
            rw [kin_cons, kin_cons, kin_cons, kindB_of_and hfG, kindB_of_xor hfQ,
              kindB_of_xor hfT]
            rfl
          omega

theorem ne_of_two {t c d z : Nat} (ht : t = c ∨ t = d) (hc : c ≠ z) (hd : d ≠ z) : t ≠ z := by
  rcases ht with e | e <;> rw [e]
  · exact hc
  · exact hd

theorem cover7 {q q1 q2 q3 Sx Sy T Q A B : Nat} (eA : A = q1 ∨ A = q2) (eB : B = q1 ∨ B = q2)
    (hAB : A ≠ B) (h : q = q3 ∨ q = Sx ∨ q = Sy ∨ q = T ∨ q = Q ∨ q = q1 ∨ q = q2) :
    q = Sx ∨ q = Sy ∨ q = T ∨ q = Q ∨ q = q3 ∨ q = A ∨ q = B := by
  rcases h with e | e | e | e | e | e | e
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    omega

/-- **The mixed case** of case A: `q3` reads `a'` and `u`, but neither `b'` nor `u'`. -/
theorem mixed_close (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {G x y Sx Sy T Q a b : Nat} (h : Prof2 C G x y Sx Sy T Q a b) (hA5 : Acount C = 5)
    {Rx Ry : Nat}
    (hSxo : ((C.getD Sx GATE_DEFAULT).lhs = .inp x ∧ (C.getD Sx GATE_DEFAULT).rhs = .gate Rx) ∨
      ((C.getD Sx GATE_DEFAULT).lhs = .gate Rx ∧ (C.getD Sx GATE_DEFAULT).rhs = .inp x))
    (hSyo : ((C.getD Sy GATE_DEFAULT).lhs = .inp y ∧ (C.getD Sy GATE_DEFAULT).rhs = .gate Ry) ∨
      ((C.getD Sy GATE_DEFAULT).lhs = .gate Ry ∧ (C.getD Sy GATE_DEFAULT).rhs = .inp y))
    {q1 q2 q3 : Nat}
    (hall7 : ∀ q, q < C.length → ∀ s, (C.getD q GATE_DEFAULT).fn = .xorLike s →
      q = q3 ∨ q = Sx ∨ q = Sy ∨ q = T ∨ q = Q ∨ q = q1 ∨ q = q2)
    (hq1a : AncAfter C Sy (.gate Ry) q1) (hq2a : AncAfter C Sy (.gate Ry) q2)
    (hq3 : q3 < C.length) {s3 : Bool} (hfq3 : (C.getD q3 GATE_DEFAULT).fn = .xorLike s3)
    {a' b' u u' : Nat} (hab' : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a))
    (hu : u < 6) (hu' : u' < 6) (hux : u ≠ x) (huy : u ≠ y) (hua : u ≠ a) (hub : u ≠ b)
    (hu'x : u' ≠ x) (hu'y : u' ≠ y) (hu'a : u' ≠ a) (hu'b : u' ≠ b) (huu' : u ≠ u')
    (hPa : (C.getD q3 GATE_DEFAULT).lhs = .inp a' ∨ (C.getD q3 GATE_DEFAULT).rhs = .inp a')
    (hPu : (C.getD q3 GATE_DEFAULT).lhs = .inp u ∨ (C.getD q3 GATE_DEFAULT).rhs = .inp u)
    (hnb : ¬ ((C.getD q3 GATE_DEFAULT).lhs = .inp b' ∨ (C.getD q3 GATE_DEFAULT).rhs = .inp b'))
    (hnu : ¬ ((C.getD q3 GATE_DEFAULT).lhs = .inp u' ∨ (C.getD q3 GATE_DEFAULT).rhs = .inp u'))
    {A B : Nat} (hA : A < C.length) (hAQ : A ≠ Q)
    (hAr : (C.getD A GATE_DEFAULT).lhs = .inp b' ∨ (C.getD A GATE_DEFAULT).rhs = .inp b')
    (hB : B < C.length)
    (hBr : (C.getD B GATE_DEFAULT).lhs = .inp u' ∨ (C.getD B GATE_DEFAULT).rhs = .inp u') :
    False := by
  have hax := h.a_ne_x r hδ hmin hlen
  have hay := h.a_ne_y r hδ hmin hlen
  have hbx := h.b_ne_x r hδ hmin hlen
  have hby := h.b_ne_y r hδ hmin hlen
  have hb'x : b' ≠ x := by
    rcases hab' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
    · exact hbx
    · exact hax
  have hb'y : b' ≠ y := by
    rcases hab' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
    · exact hby
    · exact hay
  have ha'u : a' ≠ u := by
    rcases hab' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    · exact Ne.symm hua
    · exact Ne.symm hub
  have hb'u' : b' ≠ u' := by
    rcases hab' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
    · exact Ne.symm hu'b
    · exact Ne.symm hu'a
  have hub' : u ≠ b' := by
    rcases hab' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
    · exact hub
    · exact hua
  have eA := off3 (slot h hSxo hSyo hall7 hA hb'x hb'y hAQ hAr) hAr hnb
  have eB := off3 (slot h hSxo hSyo hall7 hB hu'x hu'y (ne_Q h hu'a hu'b hBr) hBr) hBr hnu
  have hAa := anc_of_slot hq1a hq2a eA
  have hBa := anc_of_slot hq1a hq2a eB
  have hAB : A ≠ B := by
    intro he
    rw [he] at hAr
    exact hb'u' (anc_one hBa hAr hBr)
  obtain ⟨sA, hfA⟩ := anc_xor hAa
  obtain ⟨sB, hfB⟩ := anc_xor hBa
  obtain ⟨UA, hAo⟩ := anchor_ops r hmin hA hAa hAr
  obtain ⟨UB, hBo⟩ := anchor_ops r hmin hB hBa hBr
  refine close113 r hδ hmin hlen h hA5 hSxo hSyo hab' hu hu' hua hub hu'x hu'y hu'a hu'b
    hq3 hfq3 (reads_two ha'u hPa hPu) hA hfA hAo hB hfB hBo ?_ ?_ ?_
  · intro q hq s' hf
    exact cover7 eA eB hAB (hall7 q hq s' hf)
  · intro q hq hr
    rcases slot h hSxo hSyo hall7 hq hux huy (ne_Q h hua hub hr) hr with e | e | e
    · rcases anc_slots hq1a hq2a hb'u' eA eB hAr hBr (Or.inl e) hr with ⟨_, h1⟩ | ⟨_, h1⟩
      · exact (hub' h1).elim
      · exact (huu' h1).elim
    · rcases anc_slots hq1a hq2a hb'u' eA eB hAr hBr (Or.inr e) hr with ⟨_, h1⟩ | ⟨_, h1⟩
      · exact (hub' h1).elim
      · exact (huu' h1).elim
    · exact e
  · intro q hq hr
    rcases slot h hSxo hSyo hall7 hq hu'x hu'y (ne_Q h hu'a hu'b hr) hr with e | e | e
    · rcases anc_slots hq1a hq2a hb'u' eA eB hAr hBr (Or.inl e) hr with ⟨_, h1⟩ | ⟨h2, _⟩
      · exact (hb'u' h1.symm).elim
      · exact h2
    · rcases anc_slots hq1a hq2a hb'u' eA eB hAr hBr (Or.inr e) hr with ⟨_, h1⟩ | ⟨h2, _⟩
      · exact (hb'u' h1.symm).elim
      · exact h2
    · rw [e] at hr
      exact absurd hr hnu

theorem caseA (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {G x y Sx Sy T Q a b : Nat} (h : Prof2 C G x y Sx Sy T Q a b) (hA5 : Acount C = 5)
    (hX : Xcount C = 7) {Rx Ry : Nat}
    (hSxo : ((C.getD Sx GATE_DEFAULT).lhs = .inp x ∧ (C.getD Sx GATE_DEFAULT).rhs = .gate Rx) ∨
      ((C.getD Sx GATE_DEFAULT).lhs = .gate Rx ∧ (C.getD Sx GATE_DEFAULT).rhs = .inp x))
    (hSyo : ((C.getD Sy GATE_DEFAULT).lhs = .inp y ∧ (C.getD Sy GATE_DEFAULT).rhs = .gate Ry) ∨
      ((C.getD Sy GATE_DEFAULT).lhs = .gate Ry ∧ (C.getD Sy GATE_DEFAULT).rhs = .inp y))
    (hanc : ∀ q0, q0 < C.length → q0 ∉ [Sy, G, T] → AncAfter C Sy (.gate Ry) q0 →
      ∃ q1 q2, q1 < C.length ∧ q1 ∉ [Sy, G, T] ∧ AncAfter C Sy (.gate Ry) q1 ∧
        q2 < C.length ∧ q2 ∉ [Sy, G, T] ∧ AncAfter C Sy (.gate Ry) q2 ∧ [q0, q1, q2].Nodup) :
    False := by
  have hwf := hmin.wf
  obtain ⟨sx, hfSx⟩ := h.base.xorSx
  obtain ⟨sy, hfSy⟩ := h.base.xorSy
  obtain ⟨s, hfT⟩ := h.xorT
  obtain ⟨sQ, hfQ⟩ := h.xorQ
  have hSxT : Sx ≠ T := h.T_ne_of_inp h.base.readSx
  have hSyT : Sy ≠ T := h.T_ne_of_inp h.base.readSy
  obtain ⟨q1, q2, hq1, hq1n, hq1a, hq2, hq2n, hq2a, hnd3⟩ :=
    hanc Sx h.base.hSx (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h.base.hSxy, h.base.Sx_ne_G, hSxT⟩)
      (anc_of_inp_gate hfSx hSxo (Or.inr (not_isInp_gate Ry)))
  obtain ⟨hq1Sy, -, hq1T⟩ := not_mem3 hq1n
  obtain ⟨hq2Sy, -, hq2T⟩ := not_mem3 hq2n
  obtain ⟨hSxq1, hSxq2, hq12⟩ := nodup3_parts hnd3
  have hQq1 : Q ≠ q1 := by
    intro he
    rw [← he] at hq1a
    exact not_anc_pair h.readsQ hq1a
  have hQq2 : Q ≠ q2 := by
    intro he
    rw [← he] at hq2a
    exact not_anc_pair h.readsQ hq2a
  have e1 := h.base.hSxy
  have e3 := h.Q_ne_Sx r hδ hmin hlen
  have e5 := h.Q_ne_Sy r hδ hmin hlen
  have e6 := h.Q_lt_T hwf
  have hL6 : [Sx, Sy, T, Q, q1, q2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    omega
  obtain ⟨q3, s3, hq3, hfq3, hq3n⟩ := exists_xor_not_mem (C := C) [Sx, Sy, T, Q, q1, q2]
    (by simp [hX])
  have hall7 : ∀ q, q < C.length → ∀ s', (C.getD q GATE_DEFAULT).fn = .xorLike s' →
      q = q3 ∨ q = Sx ∨ q = Sy ∨ q = T ∨ q = Q ∨ q = q1 ∨ q = q2 := by
    intro q hq s' hf
    have hm := mem_of_xor_full (q3 :: [Sx, Sy, T, Q, q1, q2]) (List.nodup_cons.mpr ⟨hq3n, hL6⟩)
      (fun k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with he | he | he | he | he | he | he <;> rw [he]
        · exact ⟨s3, hq3, hfq3⟩
        · exact ⟨sx, h.base.hSx, hfSx⟩
        · exact ⟨sy, h.base.hSy, hfSy⟩
        · exact ⟨s, h.base.hT, hfT⟩
        · exact ⟨sQ, h.hQ, hfQ⟩
        · obtain ⟨s1, hs1⟩ := anc_xor hq1a
          exact ⟨s1, hq1, hs1⟩
        · obtain ⟨s2, hs2⟩ := anc_xor hq2a
          exact ⟨s2, hq2, hs2⟩)
      (by simp [hX]) hq hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq3n
  obtain ⟨-, -, -, hq3Q, -, -⟩ := hq3n
  have hax := h.a_ne_x r hδ hmin hlen
  have hay := h.a_ne_y r hδ hmin hlen
  have hbx := h.b_ne_x r hδ hmin hlen
  have hby := h.b_ne_y r hδ hmin hlen
  have hab := h.hab
  obtain ⟨c, hc, hcn⟩ := KnuthOncePlus.exists_outside_list 6 [x, y, a, b] (by simp)
  obtain ⟨d, hd, hdn⟩ := KnuthOncePlus.exists_outside_list 6 [x, y, a, b, c] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hcn hdn
  obtain ⟨hcx, hcy, hca, hcb⟩ := hcn
  obtain ⟨hdx, hdy, hda, hdb, hdc⟩ := hdn
  obtain ⟨Sa, hSa, hSaQ, hSar⟩ := KnuthInputAND.other_input_reader (p := Q)
    (show 2 ≤ inpOutDeg C a by have := h.deg_a r hδ hmin hlen hA5; omega)
  rw [← getD_ops hSa] at hSar
  obtain ⟨Sb, hSb, hSbQ, hSbr⟩ := KnuthInputAND.other_input_reader (p := Q)
    (show 2 ≤ inpOutDeg C b by have := h.deg_b r hδ hmin hlen hA5; omega)
  rw [← getD_ops hSb] at hSbr
  have hK : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  have hstr := KnuthGeneral.counterexample_structure_ih (n := 6) (r := r) (by omega) hδ
    KnuthGeneral.kBelow_six hmin (by omega)
  obtain ⟨Rc, hRc, hRcr⟩ := exists_inp_reader (show 0 < inpOutDeg C c by
    rcases hstr.2.2.2.2.1 c hc with h1 | h1 <;> omega)
  obtain ⟨Rd, hRd, hRdr⟩ := exists_inp_reader (show 0 < inpOutDeg C d by
    rcases hstr.2.2.2.2.1 d hd with h1 | h1 <;> omega)
  have hsa := slot h hSxo hSyo hall7 hSa hax hay hSaQ hSar
  have hsb := slot h hSxo hSyo hall7 hSb hbx hby hSbQ hSbr
  have hsc := slot h hSxo hSyo hall7 hRc hcx hcy (ne_Q h hca hcb hRcr) hRcr
  have hsd := slot h hSxo hSyo hall7 hRd hdx hdy (ne_Q h hda hdb hRdr) hRdr
  by_cases ra : (C.getD q3 GATE_DEFAULT).lhs = .inp a ∨ (C.getD q3 GATE_DEFAULT).rhs = .inp a
  · by_cases rb : (C.getD q3 GATE_DEFAULT).lhs = .inp b ∨ (C.getD q3 GATE_DEFAULT).rhs = .inp b
    · exact KnuthSix.six_pair_readers_false r hδ C hmin hlen h.ha h.hb hab h.hQ hq3
        (Ne.symm hq3Q) (by rw [← getD_ops h.hQ]; exact h.readsQ)
        (by rw [← getD_ops hq3]; exact reads_two hab ra rb)
    · by_cases rc : (C.getD q3 GATE_DEFAULT).lhs = .inp c ∨
          (C.getD q3 GATE_DEFAULT).rhs = .inp c
      · by_cases rd : (C.getD q3 GATE_DEFAULT).lhs = .inp d ∨
            (C.getD q3 GATE_DEFAULT).rhs = .inp d
        · exact reads_three_false (Ne.symm hca) (Ne.symm hda) (Ne.symm hdc) ra rc rd
        · exact mixed_close r hδ hmin hlen h hA5 hSxo hSyo hall7 hq1a hq2a hq3 hfq3
            (Or.inl ⟨rfl, rfl⟩) hc hd hcx hcy hca hcb hdx hdy hda hdb (Ne.symm hdc) ra rc rb rd
            hSb hSbQ hSbr hRd hRdr
      · by_cases rd : (C.getD q3 GATE_DEFAULT).lhs = .inp d ∨
            (C.getD q3 GATE_DEFAULT).rhs = .inp d
        · exact mixed_close r hδ hmin hlen h hA5 hSxo hSyo hall7 hq1a hq2a hq3 hfq3
            (Or.inl ⟨rfl, rfl⟩) hd hc hdx hdy hda hdb hcx hcy hca hcb hdc ra rd rb rc
            hSb hSbQ hSbr hRc hRcr
        · exact three_in_two hq1a hq2a (Ne.symm hcb) (Ne.symm hdb) (Ne.symm hdc)
            (off3 hsb hSbr rb) (off3 hsc hRcr rc) (off3 hsd hRdr rd) hSbr hRcr hRdr
  · by_cases rb : (C.getD q3 GATE_DEFAULT).lhs = .inp b ∨ (C.getD q3 GATE_DEFAULT).rhs = .inp b
    · by_cases rc : (C.getD q3 GATE_DEFAULT).lhs = .inp c ∨
          (C.getD q3 GATE_DEFAULT).rhs = .inp c
      · by_cases rd : (C.getD q3 GATE_DEFAULT).lhs = .inp d ∨
            (C.getD q3 GATE_DEFAULT).rhs = .inp d
        · exact reads_three_false (Ne.symm hcb) (Ne.symm hdb) (Ne.symm hdc) rb rc rd
        · exact mixed_close r hδ hmin hlen h hA5 hSxo hSyo hall7 hq1a hq2a hq3 hfq3
            (Or.inr ⟨rfl, rfl⟩) hc hd hcx hcy hca hcb hdx hdy hda hdb (Ne.symm hdc) rb rc ra rd
            hSa hSaQ hSar hRd hRdr
      · by_cases rd : (C.getD q3 GATE_DEFAULT).lhs = .inp d ∨
            (C.getD q3 GATE_DEFAULT).rhs = .inp d
        · exact mixed_close r hδ hmin hlen h hA5 hSxo hSyo hall7 hq1a hq2a hq3 hfq3
            (Or.inr ⟨rfl, rfl⟩) hd hc hdx hdy hda hdb hcx hcy hca hcb hdc rb rd ra rc
            hSa hSaQ hSar hRc hRcr
        · exact three_in_two hq1a hq2a (Ne.symm hca) (Ne.symm hda) (Ne.symm hdc)
            (off3 hsa hSar ra) (off3 hsc hRcr rc) (off3 hsd hRdr rd) hSar hRcr hRdr
    · by_cases rc : (C.getD q3 GATE_DEFAULT).lhs = .inp c ∨
          (C.getD q3 GATE_DEFAULT).rhs = .inp c
      · by_cases rd : (C.getD q3 GATE_DEFAULT).lhs = .inp d ∨
            (C.getD q3 GATE_DEFAULT).rhs = .inp d
        · have ea := off3 hsa hSar ra
          have eb := off3 hsb hSbr rb
          exact pair_once_false r hwf hmin.computes hq3 hc hd (Ne.symm hdc) hfq3
            (reads_two (Ne.symm hdc) rc rd) (fun q hq t ht hr => by
              rcases slot h hSxo hSyo hall7 hq (ne_of_two ht hcx hdx) (ne_of_two ht hcy hdy)
                  (ne_Q h (ne_of_two ht hca hda) (ne_of_two ht hcb hdb) hr) hr with e | e | e
              · rcases anc_slots hq1a hq2a hab ea eb hSar hSbr (Or.inl e) hr with
                  ⟨_, h1⟩ | ⟨_, h1⟩
                · exact (ne_of_two ht hca hda h1).elim
                · exact (ne_of_two ht hcb hdb h1).elim
              · rcases anc_slots hq1a hq2a hab ea eb hSar hSbr (Or.inr e) hr with
                  ⟨_, h1⟩ | ⟨_, h1⟩
                · exact (ne_of_two ht hca hda h1).elim
                · exact (ne_of_two ht hcb hdb h1).elim
              · exact e)
        · exact three_in_two hq1a hq2a hab (Ne.symm hda) (Ne.symm hdb)
            (off3 hsa hSar ra) (off3 hsb hSbr rb) (off3 hsd hRdr rd) hSar hSbr hRdr
      · exact three_in_two hq1a hq2a hab (Ne.symm hca) (Ne.symm hcb)
          (off3 hsa hSar ra) (off3 hsb hSbr rb) (off3 hsc hRcr rc) hSar hSbr hRcr

theorem inp_lt6 (r : Nat) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C) {q j : Nat}
    (hq : q < C.length)
    (hj : (C.getD q GATE_DEFAULT).lhs = .inp j ∨ (C.getD q GATE_DEFAULT).rhs = .inp j) :
    j < 6 := by
  have h := no_extra_input_operand_of_lengthMinimal hmin (MOD3_profile r 6 (by omega)) hq
  rw [← getD_ops hq] at h
  rcases hj with h1 | h1
  · exact h.1 j h1
  · exact h.2 j h1

/-- A side reading `x` is `x ⊕ c` with an input `c ≠ x`, or `x ⊕ R` with a gate `R`. -/
theorem side_cases (r : Nat) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C)
    {S x : Nat} (hS : S < C.length)
    (hx : (C.getD S GATE_DEFAULT).lhs = .inp x ∨ (C.getD S GATE_DEFAULT).rhs = .inp x) :
    (∃ c, c < 6 ∧ c ≠ x ∧ KnuthMixedReaders.ReadsPair (C.getD S GATE_DEFAULT) x c) ∨
    (∃ R, ((C.getD S GATE_DEFAULT).lhs = .inp x ∧ (C.getD S GATE_DEFAULT).rhs = .gate R) ∨
      ((C.getD S GATE_DEFAULT).lhs = .gate R ∧ (C.getD S GATE_DEFAULT).rhs = .inp x)) := by
  have hprof := MOD3_profile r 6 (by omega)
  have hc := no_const_operand_of_lengthMinimal hmin hprof hS
  have hd := no_duplicate_operand_of_lengthMinimal hmin hprof hS
  rw [← getD_ops hS] at hc hd
  rcases hx with h1 | h1
  · obtain ⟨W, hW⟩ : ∃ W, (C.getD S GATE_DEFAULT).rhs = W := ⟨_, rfl⟩
    cases W with
    | inp c =>
        refine Or.inl ⟨c, inp_lt6 r hmin hS (Or.inr hW), fun he => hd ?_, Or.inl ⟨h1, hW⟩⟩
        rw [h1, hW, he]
    | const b0 => exact (hc (Or.inr ⟨b0, hW⟩)).elim
    | gate R => exact Or.inr ⟨R, Or.inl ⟨h1, hW⟩⟩
  · obtain ⟨W, hW⟩ : ∃ W, (C.getD S GATE_DEFAULT).lhs = W := ⟨_, rfl⟩
    cases W with
    | inp c =>
        refine Or.inl ⟨c, inp_lt6 r hmin hS (Or.inl hW), fun he => hd ?_, Or.inr ⟨hW, h1⟩⟩
        rw [h1, hW, he]
    | const b0 => exact (hc (Or.inl ⟨b0, hW⟩)).elim
    | gate R => exact Or.inr ⟨R, Or.inr ⟨hW, h1⟩⟩

/-- Two input sides have different readers: one reader would make a private pair. -/
theorem px_ne_py (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {G x y Sx Sy T : Nat} (h : InputAnd6 C G x y Sx Sy T) {cx cy : Nat}
    (hpx : KnuthMixedReaders.ReadsPair (C.getD Sx GATE_DEFAULT) x cx)
    (hpy : KnuthMixedReaders.ReadsPair (C.getD Sy GATE_DEFAULT) y cy)
    {Px Ux Py Uy : Nat} (hPx : Px < C.length) {sPx : Bool}
    (hfPx : (C.getD Px GATE_DEFAULT).fn = .xorLike sPx)
    (hPxops : ((C.getD Px GATE_DEFAULT).lhs = .gate Sx ∧ (C.getD Px GATE_DEFAULT).rhs = .gate Ux) ∨
      ((C.getD Px GATE_DEFAULT).lhs = .gate Ux ∧ (C.getD Px GATE_DEFAULT).rhs = .gate Sx))
    (honlyx : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) Sx = true → q = Px)
    (hPyops : ((C.getD Py GATE_DEFAULT).lhs = .gate Sy ∧ (C.getD Py GATE_DEFAULT).rhs = .gate Uy) ∨
      ((C.getD Py GATE_DEFAULT).lhs = .gate Uy ∧ (C.getD Py GATE_DEFAULT).rhs = .gate Sy))
    (honlyy : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) Sy = true → q = Py) :
    Px ≠ Py := by
  intro he
  rw [← he] at hPyops
  have honlyy' : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) Sy = true → q = Px :=
    fun q hq hr => (honlyy q hq hr).trans he.symm
  obtain ⟨sx, hfSx⟩ := h.xorSx
  obtain ⟨sy, hfSy⟩ := h.xorSy
  rcases hPxops with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hPyops with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact h.hSxy (Wire.gate.inj (h1.symm.trans h3))
  · exact h.no_pair6 r hδ hmin hlen Px Sx Sy x cx y cy
      ⟨hPx, ⟨sPx, hfPx⟩, h1, h4, ⟨sx, hfSx⟩, ⟨sy, hfSy⟩, honlyx, honlyy'⟩ hpx hpy
  · exact h.no_pair6 r hδ hmin hlen Px Sy Sx y cy x cx
      ⟨hPx, ⟨sPx, hfPx⟩, h3, h2, ⟨sy, hfSy⟩, ⟨sx, hfSx⟩, honlyy', honlyx⟩ hpy hpx
  · exact h.hSxy (Wire.gate.inj (h2.symm.trans h4))

theorem prof2_false (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {G x y Sx Sy T Q a b : Nat} (h : Prof2 C G x y Sx Sy T Q a b) : False := by
  have hwf := hmin.wf
  obtain ⟨α, β, γ, hfG⟩ := h.base.andG
  obtain ⟨sx, hfSx⟩ := h.base.xorSx
  obtain ⟨sy, hfSy⟩ := h.base.xorSy
  obtain ⟨s, hfT⟩ := h.xorT
  obtain ⟨sQ, hfQ⟩ := h.xorQ
  have hthrx := h.thr_x r hδ hmin hlen hfG
  have hthry := h.thr_y r hδ hmin hlen hfG
  have hchain := h.base.no_chain6 r hδ hmin hlen
  have hQSx := h.Q_ne_Sx r hδ hmin hlen
  have hQSy := h.Q_ne_Sy r hδ hmin hlen
  rcases side_cases r hmin h.base.hSx h.base.readSx with ⟨cx, hcx, hcxx, hpx⟩ | ⟨Rx, hSxo⟩ <;>
    rcases side_cases r hmin h.base.hSy h.base.readSy with ⟨cy, hcy, hcyy, hpy⟩ | ⟨Ry, hSyo⟩
  · obtain ⟨-, hX, hK1x, hancx⟩ :=
      censusAt r hδ hmin hlen (h.side_x r hδ hmin hlen hpx hfG) hthrx
    obtain ⟨-, -, hK1y, -⟩ := censusAt r hδ hmin hlen (h.side_y r hδ hmin hlen hpy hfG) hthry
    obtain ⟨Px, Ux, sPx, hPx, hfPx, hPxops, hUx, honlyx⟩ := input_side r hδ hmin hlen hchain
      h.base.hSx h.base.hx hcx (Ne.symm hcxx) hfSx hpx (hK1x ⟨cx, rfl⟩)
    obtain ⟨Py, Uy, sPy, hPy, hfPy, hPyops, -, honlyy⟩ := input_side r hδ hmin hlen hchain
      h.base.hSy h.base.hy hcy (Ne.symm hcyy) hfSy hpy (hK1y ⟨cy, rfl⟩)
    have hPxy := px_ne_py r hδ hmin hlen h.base hpx hpy hPx hfPx hPxops honlyx hPyops honlyy
    rcases hpx with ⟨hxl, hxr⟩ | ⟨hxl, hxr⟩ <;> rcases hpy with ⟨hyl, hyr⟩ | ⟨hyl, hyr⟩ <;>
      exact caseC_core hwf hX ⟨cx, rfl⟩ h.base.hSx hfSx hxl hxr h.base.hSy hfSy hyl hyr
        hPx hfPx hPxops hUx honlyx hPy hfPy hPyops hPxy h.hQ hfQ h.readsQ h.base.hT hfT h.opsT
        hfG hQSx hQSy h.base.hSxy hancx
  · obtain ⟨-, hX, hK1x, hancx⟩ :=
      censusAt r hδ hmin hlen (h.side_x r hδ hmin hlen hpx hfG) hthrx
    obtain ⟨-, -, -, hancy⟩ := censusAt r hδ hmin hlen (h.side_y r hδ hmin hlen hSyo hfG) hthry
    obtain ⟨P, U, sP, hP, hfP, hPops, hUS, honly⟩ := input_side r hδ hmin hlen hchain
      h.base.hSx h.base.hx hcx (Ne.symm hcxx) hfSx hpx (hK1x ⟨cx, rfl⟩)
    rcases hpx with ⟨hxl, hxr⟩ | ⟨hxl, hxr⟩ <;>
      exact caseB_core hwf hX ⟨cx, rfl⟩ h.base.hSx hfSx hxl hxr hP hfP hPops hUS honly
        h.base.hSy hfSy hSyo h.hQ hfQ h.readsQ h.base.hT hfT h.opsT hfG hQSx hancx hancy
  · obtain ⟨-, -, -, hancx⟩ := censusAt r hδ hmin hlen (h.side_x r hδ hmin hlen hSxo hfG) hthrx
    obtain ⟨-, hX, hK1y, hancy⟩ :=
      censusAt r hδ hmin hlen (h.side_y r hδ hmin hlen hpy hfG) hthry
    obtain ⟨P, U, sP, hP, hfP, hPops, hUS, honly⟩ := input_side r hδ hmin hlen hchain
      h.base.hSy h.base.hy hcy (Ne.symm hcyy) hfSy hpy (hK1y ⟨cy, rfl⟩)
    rcases hpy with ⟨hyl, hyr⟩ | ⟨hyl, hyr⟩ <;>
      exact caseB_core hwf hX ⟨cy, rfl⟩ h.base.hSy hfSy hyl hyr hP hfP hPops hUS honly
        h.base.hSx hfSx hSxo h.hQ hfQ h.readsQ h.base.hT hfT h.opsT hfG hQSy hancy hancx
  · obtain ⟨hA5, hX, -, -⟩ := censusAt r hδ hmin hlen (h.side_x r hδ hmin hlen hSxo hfG) hthrx
    obtain ⟨-, -, -, hancy⟩ := censusAt r hδ hmin hlen (h.side_y r hδ hmin hlen hSyo hfG) hthry
    exact caseA r hδ hmin hlen h hA5 hX hSxo hSyo hancy

/-- **`ProfileII` holds** for every configuration `InputAnd6`. -/
theorem profileII_of (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) {G x y Sx Sy T : Nat}
    (h : InputAnd6 C G x y Sx Sy T) : InputAnd6.ProfileII C G T :=
  fun _Q s sQ _a _b hQ hfQ hQr ha hb hab honly hfT hops =>
    prof2_false r hδ hmin hlen ⟨h, hQ, ⟨sQ, hfQ⟩, hQr, ha, hb, hab, honly, ⟨s, hfT⟩, hops⟩

end KnuthSixProfile
