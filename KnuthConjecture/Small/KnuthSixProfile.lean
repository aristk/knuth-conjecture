import KnuthConjecture.Small.KnuthSixCensus

set_option autoImplicit false
namespace KnuthSixProfile
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma KnuthInputAndBranch KnuthSixInputAnd
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

theorem fixThr_cases (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (b : Bool) :
    fixThr 6 r b = 3 ∨ fixThr 6 r b = 4 := by
  unfold fixThr knuthDelta
  split <;> split <;> omega

theorem fixThr_eq (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {b b' : Bool} (h : fixThr 6 r b = 4)
    (h' : fixThr 6 r b' = 4) : b = b' := by
  have e0 : bn false = 0 := rfl
  have e1 : bn true = 1 := rfl
  unfold fixThr knuthDelta at h h'
  rw [ite_eq_right hδ] at h h'
  cases b <;> cases b'
  · rfl
  · rw [e0] at h
    rw [e1] at h'
    split at h <;> split at h' <;> omega
  · rw [e1] at h
    rw [e0] at h'
    split at h <;> split at h' <;> omega
  · rfl

theorem fixThr_not (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {b : Bool} (h : fixThr 6 r b = 4) :
    fixThr 6 r (!b) = 3 := by
  rcases fixThr_cases r hδ (!b) with h3 | h4
  · exact h3
  · have := fixThr_eq r hδ h h4
    cases b <;> simp at this

/-- The value of an XOR gate with known operands. -/
theorem xor_val_ops {D : Circuit} (hwf : WFFrom 0 D) {q : Nat} (hq : q < D.length) {s : Bool}
    (hf : (D.getD q GATE_DEFAULT).fn = .xorLike s) {w1 w2 : Wire}
    (hops : ((D.getD q GATE_DEFAULT).lhs = w1 ∧ (D.getD q GATE_DEFAULT).rhs = w2) ∨
      ((D.getD q GATE_DEFAULT).lhs = w2 ∧ (D.getD q GATE_DEFAULT).rhs = w1)) (v : Nat → Bool) :
    (runCircuitAux v [] D).getD q false =
      xor (xor (getWire v (runCircuitAux v [] D) w1) (getWire v (runCircuitAux v [] D) w2)) s := by
  rw [gate_value hwf hq v, hf]
  rcases hops with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rfl
  · show xor (xor (getWire v (runCircuitAux v [] D) w2) (getWire v (runCircuitAux v [] D) w1)) s = _
    rw [Bool.xor_comm (getWire v (runCircuitAux v [] D) w2)]

structure Prof2 (C : Circuit) (G x y Sx Sy T Q a b : Nat) : Prop where
  base : KnuthSixInputAnd.InputAnd6 C G x y Sx Sy T
  hQ : Q < C.length
  xorQ : ∃ s, (C.getD Q GATE_DEFAULT).fn = .xorLike s
  readsQ : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b
  ha : a < 6
  hb : b < 6
  hab : a ≠ b
  onlyQ : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = T
  xorT : ∃ s, (C.getD T GATE_DEFAULT).fn = .xorLike s
  opsT : ((C.getD T GATE_DEFAULT).lhs = .gate Q ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) ∨
    ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .gate Q)

namespace Prof2
variable {C : Circuit} {G x y Sx Sy T Q a b : Nat}

theorem symm (h : Prof2 C G x y Sx Sy T Q a b) : Prof2 C G x y Sx Sy T Q b a :=
  ⟨h.base, h.hQ, h.xorQ, h.readsQ.symm, h.hb, h.ha, Ne.symm h.hab, h.onlyQ, h.xorT, h.opsT⟩

theorem G_lt_T (hwf : WFFrom 0 C) (h : Prof2 C G x y Sx Sy T Q a b) : G < T :=
  h.base.G_lt_T hwf

theorem Q_lt_T (hwf : WFFrom 0 C) (h : Prof2 C G x y Sx Sy T Q a b) : Q < T :=
  gate_operand_lt hwf h.base.hT (by
    rcases h.opsT with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2)

/-- `T` reads no input. -/
theorem T_ne_of_inp (h : Prof2 C G x y Sx Sy T Q a b) {q i : Nat}
    (hq : (C.getD q GATE_DEFAULT).lhs = .inp i ∨ (C.getD q GATE_DEFAULT).rhs = .inp i) :
    q ≠ T := by
  intro he
  rw [he] at hq
  rcases h.opsT with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq with h3 | h3
  · rw [h1] at h3; cases h3
  · rw [h2] at h3; cases h3
  · rw [h1] at h3; cases h3
  · rw [h2] at h3; cases h3

theorem G_val (hwf : WFFrom 0 C) (h : Prof2 C G x y Sx Sy T Q a b) {α β γ : Bool}
    (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ) (v : Nat → Bool) :
    (runCircuitAux v [] C).getD G false = xor ((xor (v x) α) && (xor (v y) β)) γ := by
  rw [gate_value hwf h.base.hG v, hfG, h.base.lhsG, h.base.rhsG]
  rfl

theorem Q_val (hwf : WFFrom 0 C) (h : Prof2 C G x y Sx Sy T Q a b) {sQ : Bool}
    (hfQ : (C.getD Q GATE_DEFAULT).fn = .xorLike sQ) (v : Nat → Bool) :
    (runCircuitAux v [] C).getD Q false = xor (xor (v a) (v b)) sQ := by
  rw [gate_value hwf h.hQ v, hfQ]
  rcases h.readsQ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rfl
  · show xor (xor (v b) (v a)) sQ = _
    rw [Bool.xor_comm (v b)]

theorem T_val (hwf : WFFrom 0 C) (h : Prof2 C G x y Sx Sy T Q a b) {s : Bool}
    (hfT : (C.getD T GATE_DEFAULT).fn = .xorLike s) (v : Nat → Bool) :
    (runCircuitAux v [] C).getD T false =
      xor (xor ((runCircuitAux v [] C).getD Q false) ((runCircuitAux v [] C).getD G false)) s := by
  rw [gate_value hwf h.base.hT v, hfT]
  rcases h.opsT with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rfl
  · show xor (xor ((runCircuitAux v [] C).getD G false) ((runCircuitAux v [] C).getD Q false)) s = _
    rw [Bool.xor_comm ((runCircuitAux v [] C).getD G false)]

theorem nodup_GTS (hwf : WFFrom 0 C) (h : Prof2 C G x y Sx Sy T Q a b) {S i : Nat}
    (hSG : S ≠ G)
    (hS : (C.getD S GATE_DEFAULT).lhs = .inp i ∨ (C.getD S GATE_DEFAULT).rhs = .inp i) :
    [G, T, S].Nodup := by
  have h1 : G ≠ T := by have := h.G_lt_T hwf; omega
  have h2 : S ≠ T := h.T_ne_of_inp hS
  simp [h1, Ne.symm hSG, Ne.symm h2]

/-- **S1.** The blocking bits of `G` are expensive: at the cheap one, `G`, `T ≡ Q` and the
second reader would be three degenerate positions. -/
theorem thr_x (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof2 C G x y Sx Sy T Q a b) {α β γ : Bool}
    (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ) : fixThr 6 r α = 4 := by
  have hwf := hmin.wf
  obtain ⟨s, hfT⟩ := h.xorT
  rcases fixThr_cases r hδ α with h3 | h4
  · exfalso
    apply fix_on_false6 r hδ hmin hlen h.base.hx α [G, T, Sx]
      (h.nodup_GTS hwf h.base.Sx_ne_G h.base.readSx) (by simp [h3])
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨h.base.hG, degenOn_const γ (fun v hv => ?_)⟩
      rw [h.G_val hwf hfG v, hv]
      simp
    · refine ⟨h.base.hT, .gate Q, xor γ s, fun k hk => ?_, fun j hj => Wire.noConfusion hj,
        fun v hv => ?_⟩
      · cases hk
        exact h.Q_lt_T hwf
      · rw [h.T_val hwf hfT v, h.G_val hwf hfG v, hv]
        show _ = xor ((runCircuitAux v [] C).getD Q false) (xor γ s)
        cases (runCircuitAux v [] C).getD Q false <;> cases γ <;> cases s <;> simp
    · exact ⟨h.base.hSx, degenOn_reads hwf α h.base.hSx h.base.readSx⟩
  · exact h4

theorem thr_y (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof2 C G x y Sx Sy T Q a b) {α β γ : Bool}
    (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ) : fixThr 6 r β = 4 := by
  have hwf := hmin.wf
  obtain ⟨s, hfT⟩ := h.xorT
  rcases fixThr_cases r hδ β with h3 | h4
  · exfalso
    apply fix_on_false6 r hδ hmin hlen h.base.hy β [G, T, Sy]
      (h.nodup_GTS hwf h.base.Sy_ne_G h.base.readSy) (by simp [h3])
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨h.base.hG, degenOn_const γ (fun v hv => ?_)⟩
      rw [h.G_val hwf hfG v, hv]
      simp
    · refine ⟨h.base.hT, .gate Q, xor γ s, fun k hk => ?_, fun j hj => Wire.noConfusion hj,
        fun v hv => ?_⟩
      · cases hk
        exact h.Q_lt_T hwf
      · rw [h.T_val hwf hfT v, h.G_val hwf hfG v, hv]
        show _ = xor ((runCircuitAux v [] C).getD Q false) (xor γ s)
        cases (runCircuitAux v [] C).getD Q false <;> cases γ <;> cases s <;> simp
    · exact ⟨h.base.hSy, degenOn_reads hwf β h.base.hSy h.base.readSy⟩
  · exact h4

/-- At the cheap bit of `y`, `G` is a copy of `x`. -/
theorem G_degen_y (hwf : WFFrom 0 C) (h : Prof2 C G x y Sx Sy T Q a b) {α β γ : Bool}
    (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ) : DegenOn C y (!β) G :=
  ⟨.inp x, xor α γ, fun _ hk => Wire.noConfusion hk,
    fun j hj => (by cases hj; exact h.base.hxy), fun v hv => by
      rw [h.G_val hwf hfG v, hv]
      show _ = xor (v x) (xor α γ)
      cases v x <;> cases α <;> cases β <;> cases γ <;> rfl⟩

/-- At the cheap bit of `x`, `G` is a copy of `y`. -/
theorem G_degen_x (hwf : WFFrom 0 C) (h : Prof2 C G x y Sx Sy T Q a b) {α β γ : Bool}
    (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ) : DegenOn C x (!α) G :=
  ⟨.inp y, xor β γ, fun _ hk => Wire.noConfusion hk,
    fun j hj => (by cases hj; exact Ne.symm h.base.hxy), fun v hv => by
      rw [h.G_val hwf hfG v, hv]
      show _ = xor (v y) (xor β γ)
      cases v y <;> cases α <;> cases β <;> cases γ <;> rfl⟩

/-- **S2.** `Q` does not read `x`: at the cheap bit of `y`, `G ≡ x`, `T` is a copy of the other
leaf of `Q`, and `Sy` reads `y`. -/
theorem a_ne_x (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof2 C G x y Sx Sy T Q a b) : a ≠ x := by
  intro hax
  have hwf := hmin.wf
  obtain ⟨α, β, γ, hfG⟩ := h.base.andG
  obtain ⟨s, hfT⟩ := h.xorT
  obtain ⟨sQ, hfQ⟩ := h.xorQ
  have hQx : Q = Sx := h.base.xor_reads_x h.hQ hfQ
    (refsInpB_of_reads (by rw [← hax]; exact h.readsQ.reads_left))
  have hby : b ≠ y := by
    intro hby
    have hQy : Q = Sy := h.base.xor_reads_y h.hQ hfQ
      (refsInpB_of_reads (by rw [← hby]; exact h.readsQ.symm.reads_left))
    exact h.base.hSxy (hQx.symm.trans hQy)
  have h3 : fixThr 6 r (!β) = 3 := fixThr_not r hδ (h.thr_y r hδ hmin hlen hfG)
  apply fix_on_false6 r hδ hmin hlen h.base.hy (!β) [G, T, Sy]
    (h.nodup_GTS hwf h.base.Sy_ne_G h.base.readSy) (by simp [h3])
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨h.base.hG, h.G_degen_y hwf hfG⟩
  · refine ⟨h.base.hT, .inp b, xor (xor sQ (xor α γ)) s, fun _ hk => Wire.noConfusion hk,
      fun j hj => (by cases hj; exact hby), fun v hv => ?_⟩
    rw [h.T_val hwf hfT v, h.G_val hwf hfG v, h.Q_val hwf hfQ v, hv, hax]
    show _ = xor (v b) (xor (xor sQ (xor α γ)) s)
    cases v x <;> cases v b <;> cases α <;> cases β <;> cases γ <;> cases sQ <;> cases s <;> rfl
  · exact ⟨h.base.hSy, degenOn_reads hwf (!β) h.base.hSy h.base.readSy⟩

/-- **S2.** `Q` does not read `y` (the cheap bit of `x`). -/
theorem a_ne_y (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof2 C G x y Sx Sy T Q a b) : a ≠ y := by
  intro hay
  have hwf := hmin.wf
  obtain ⟨α, β, γ, hfG⟩ := h.base.andG
  obtain ⟨s, hfT⟩ := h.xorT
  obtain ⟨sQ, hfQ⟩ := h.xorQ
  have hQy : Q = Sy := h.base.xor_reads_y h.hQ hfQ
    (refsInpB_of_reads (by rw [← hay]; exact h.readsQ.reads_left))
  have hbx : b ≠ x := by
    intro hbx
    have hQx : Q = Sx := h.base.xor_reads_x h.hQ hfQ
      (refsInpB_of_reads (by rw [← hbx]; exact h.readsQ.symm.reads_left))
    exact h.base.hSxy (hQx.symm.trans hQy)
  have h3 : fixThr 6 r (!α) = 3 := fixThr_not r hδ (h.thr_x r hδ hmin hlen hfG)
  apply fix_on_false6 r hδ hmin hlen h.base.hx (!α) [G, T, Sx]
    (h.nodup_GTS hwf h.base.Sx_ne_G h.base.readSx) (by simp [h3])
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨h.base.hG, h.G_degen_x hwf hfG⟩
  · refine ⟨h.base.hT, .inp b, xor (xor sQ (xor β γ)) s, fun _ hk => Wire.noConfusion hk,
      fun j hj => (by cases hj; exact hbx), fun v hv => ?_⟩
    rw [h.T_val hwf hfT v, h.G_val hwf hfG v, h.Q_val hwf hfQ v, hv, hay]
    show _ = xor (v b) (xor (xor sQ (xor β γ)) s)
    cases v y <;> cases v b <;> cases α <;> cases β <;> cases γ <;> cases sQ <;> cases s <;> rfl
  · exact ⟨h.base.hSx, degenOn_reads hwf (!α) h.base.hSx h.base.readSx⟩

theorem b_ne_x (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof2 C G x y Sx Sy T Q a b) : b ≠ x :=
  h.symm.a_ne_x r hδ hmin hlen

theorem b_ne_y (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof2 C G x y Sx Sy T Q a b) : b ≠ y :=
  h.symm.a_ne_y r hδ hmin hlen

theorem Q_ne_Sx (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof2 C G x y Sx Sy T Q a b) : Q ≠ Sx := by
  intro he
  have hx := h.base.readSx
  rw [← he] at hx
  rcases reads_mem_pair h.readsQ hx with h1 | h1
  · exact h.a_ne_x r hδ hmin hlen h1.symm
  · exact h.b_ne_x r hδ hmin hlen h1.symm

theorem Q_ne_Sy (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof2 C G x y Sx Sy T Q a b) : Q ≠ Sy := by
  intro he
  have hy := h.base.readSy
  rw [← he] at hy
  rcases reads_mem_pair h.readsQ hy with h1 | h1
  · exact h.a_ne_y r hδ hmin hlen h1.symm
  · exact h.b_ne_y r hδ hmin hlen h1.symm

/-- **S6.** `Sx ≠ x ⊕ T`: at the cheap bit of `y`, `G ≡ x`, `Sx ≡ Q` and `Sy` degenerate. -/
theorem VT_x (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof2 C G x y Sx Sy T Q a b) {V : Wire}
    (hV : ((C.getD Sx GATE_DEFAULT).lhs = .inp x ∧ (C.getD Sx GATE_DEFAULT).rhs = V) ∨
      ((C.getD Sx GATE_DEFAULT).lhs = V ∧ (C.getD Sx GATE_DEFAULT).rhs = .inp x)) :
    V ≠ .gate T := by
  intro hVT
  subst hVT
  have hwf := hmin.wf
  obtain ⟨α, β, γ, hfG⟩ := h.base.andG
  obtain ⟨s, hfT⟩ := h.xorT
  obtain ⟨sx, hfSx⟩ := h.base.xorSx
  have hTS : T < Sx := gate_operand_lt hwf h.base.hSx (by
    rcases hV with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr h2
    · exact Or.inl h1)
  have hQS : Q < Sx := by have := h.Q_lt_T hwf; omega
  have h3 : fixThr 6 r (!β) = 3 := fixThr_not r hδ (h.thr_y r hδ hmin hlen hfG)
  have hnd : [G, Sx, Sy].Nodup := by
    simp [Ne.symm h.base.Sx_ne_G, Ne.symm h.base.Sy_ne_G, h.base.hSxy]
  apply fix_on_false6 r hδ hmin hlen h.base.hy (!β) [G, Sx, Sy] hnd (by simp [h3])
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨h.base.hG, h.G_degen_y hwf hfG⟩
  · refine ⟨h.base.hSx, .gate Q, xor (xor α γ) (xor s sx), fun k hk => ?_,
      fun _ hj => Wire.noConfusion hj, fun v hv => ?_⟩
    · cases hk
      exact hQS
    · rw [xor_val_ops hwf h.base.hSx hfSx hV v]
      show xor (xor (v x) ((runCircuitAux v [] C).getD T false)) sx = _
      rw [h.T_val hwf hfT v, h.G_val hwf hfG v, hv]
      show _ = xor ((runCircuitAux v [] C).getD Q false) (xor (xor α γ) (xor s sx))
      cases v x <;> cases (runCircuitAux v [] C).getD Q false <;> cases α <;> cases β <;>
        cases γ <;> cases s <;> cases sx <;> rfl
  · exact ⟨h.base.hSy, degenOn_reads hwf (!β) h.base.hSy h.base.readSy⟩

/-- **S6.** `Sy ≠ y ⊕ T` (the cheap bit of `x`). -/
theorem VT_y (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof2 C G x y Sx Sy T Q a b) {V : Wire}
    (hV : ((C.getD Sy GATE_DEFAULT).lhs = .inp y ∧ (C.getD Sy GATE_DEFAULT).rhs = V) ∨
      ((C.getD Sy GATE_DEFAULT).lhs = V ∧ (C.getD Sy GATE_DEFAULT).rhs = .inp y)) :
    V ≠ .gate T := by
  intro hVT
  subst hVT
  have hwf := hmin.wf
  obtain ⟨α, β, γ, hfG⟩ := h.base.andG
  obtain ⟨s, hfT⟩ := h.xorT
  obtain ⟨sy, hfSy⟩ := h.base.xorSy
  have hTS : T < Sy := gate_operand_lt hwf h.base.hSy (by
    rcases hV with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr h2
    · exact Or.inl h1)
  have hQS : Q < Sy := by have := h.Q_lt_T hwf; omega
  have h3 : fixThr 6 r (!α) = 3 := fixThr_not r hδ (h.thr_x r hδ hmin hlen hfG)
  have hnd : [G, Sy, Sx].Nodup := by
    simp [Ne.symm h.base.Sx_ne_G, Ne.symm h.base.Sy_ne_G, Ne.symm h.base.hSxy]
  apply fix_on_false6 r hδ hmin hlen h.base.hx (!α) [G, Sy, Sx] hnd (by simp [h3])
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨h.base.hG, h.G_degen_x hwf hfG⟩
  · refine ⟨h.base.hSy, .gate Q, xor (xor β γ) (xor s sy), fun k hk => ?_,
      fun _ hj => Wire.noConfusion hj, fun v hv => ?_⟩
    · cases hk
      exact hQS
    · rw [xor_val_ops hwf h.base.hSy hfSy hV v]
      show xor (xor (v y) ((runCircuitAux v [] C).getD T false)) sy = _
      rw [h.T_val hwf hfT v, h.G_val hwf hfG v, hv]
      show _ = xor ((runCircuitAux v [] C).getD Q false) (xor (xor β γ) (xor s sy))
      cases v y <;> cases (runCircuitAux v [] C).getD Q false <;> cases α <;> cases β <;>
        cases γ <;> cases s <;> cases sy <;> rfl
  · exact ⟨h.base.hSx, degenOn_reads hwf (!α) h.base.hSx h.base.readSx⟩

theorem gG (h : Prof2 C G x y Sx Sy T Q a b) (k : Nat) :
    refsGateB (C.getD G GATE_DEFAULT) k = false := by
  unfold refsGateB
  rw [h.base.lhsG, h.base.rhsG]
  simp

/-- The census configuration at `x`. -/
theorem side_x (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof2 C G x y Sx Sy T Q a b) {V : Wire}
    (hV : ((C.getD Sx GATE_DEFAULT).lhs = .inp x ∧ (C.getD Sx GATE_DEFAULT).rhs = V) ∨
      ((C.getD Sx GATE_DEFAULT).lhs = V ∧ (C.getD Sx GATE_DEFAULT).rhs = .inp x))
    {α β γ : Bool} (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ) :
    SideAt C x G Sx T Q V α :=
  ⟨h.base.hx, h.base.hG, h.base.hSx, h.base.hT, ⟨α, β, γ, hfG, Or.inl ⟨h.base.lhsG, rfl⟩⟩,
    h.gG, h.base.xorSx, hV, h.xorT, h.opsT, h.base.readers_x, h.base.onlyT,
    h.VT_x r hδ hmin hlen hV, h.Q_ne_Sx r hδ hmin hlen⟩

/-- The census configuration at `y`. -/
theorem side_y (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof2 C G x y Sx Sy T Q a b) {V : Wire}
    (hV : ((C.getD Sy GATE_DEFAULT).lhs = .inp y ∧ (C.getD Sy GATE_DEFAULT).rhs = V) ∨
      ((C.getD Sy GATE_DEFAULT).lhs = V ∧ (C.getD Sy GATE_DEFAULT).rhs = .inp y))
    {α β γ : Bool} (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ) :
    SideAt C y G Sy T Q V β :=
  ⟨h.base.hy, h.base.hG, h.base.hSy, h.base.hT, ⟨α, β, γ, hfG, Or.inr ⟨h.base.rhsG, rfl⟩⟩,
    h.gG, h.base.xorSy, hV, h.xorT, h.opsT, h.base.readers_y, h.base.onlyT,
    h.VT_y r hδ hmin hlen hV, h.Q_ne_Sy r hδ hmin hlen⟩

/-- **S4.** Both leaves of `Q` are read twice: a leaf read only by `Q` makes `T` a copy of it,
and the reversible cut kills `G, Q` against `A = 5`. -/
theorem deg_a (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof2 C G x y Sx Sy T Q a b) (hA : Acount C = 5) :
    inpOutDeg C a = 2 := by
  have hwf := hmin.wf
  have hK : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  have hstr := KnuthGeneral.counterexample_structure_ih (n := 6) (r := r) (by omega) hδ
    KnuthGeneral.kBelow_six hmin (by omega)
  rcases hstr.2.2.2.2.1 a h.ha with h1 | h2
  · exfalso
    have honly : ∀ q, q < C.length →
        ((C.getD q GATE_DEFAULT).lhs = .inp a ∨ (C.getD q GATE_DEFAULT).rhs = .inp a) → q = Q :=
      fun q hq hr => R1Star.inp_reader_unique_of_outDeg_one C a q Q h1 hq h.hQ hr
        h.readsQ.reads_left
    obtain ⟨α, β, γ, hfG⟩ := h.base.andG
    obtain ⟨s, hfT⟩ := h.xorT
    obtain ⟨sQ, hfQ⟩ := h.xorQ
    have hGT := h.G_lt_T hwf
    have hQT := h.Q_lt_T hwf
    have hTl := h.base.hT
    have hGQ : G ≠ Q := by
      intro he
      rw [he, hfQ] at hfG
      cases hfG
    have hxa : x ≠ a := Ne.symm (h.a_ne_x r hδ hmin hlen)
    have hya : y ≠ a := Ne.symm (h.a_ne_y r hδ hmin hlen)
    have hba : b ≠ a := Ne.symm h.hab
    have hcut := KnuthSixCut.cut_six r hδ hwf hmin.computes h.ha h.base.hT [G, Q]
      (by simp [hGQ]) (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (fun q hq hr => Or.inl (by rw [honly q hq hr]; simp))
      (fun p hp q hq hr => by
        have hr' : refsGateB (C.getD q GATE_DEFAULT) p = true := by
          rcases hr with h1 | h1
          · exact KnuthCritical.refsGateB_of_lhs h1
          · exact KnuthCritical.refsGateB_of_rhs h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact Or.inr (h.base.onlyT q hq hr')
        · exact Or.inr (h.onlyQ q hq hr'))
      (fun v => by
        rw [h.T_val hwf hfT, h.T_val hwf hfT, h.G_val hwf hfG, h.G_val hwf hfG, h.Q_val hwf hfQ,
          h.Q_val hwf hfQ]
        simp only [upd, ite_eq_right hxa, ite_eq_right hya, ite_eq_right hba]
        cases xor ((xor (v x) α) && (xor (v y) β)) γ <;> cases v a <;> cases v b <;>
          cases sQ <;> cases s <;> rfl)
    have hk : kin true C [G, Q] = 1 := by
      rw [kin_cons, kin_cons, kindB_of_and hfG, kindB_of_xor hfQ]
      rfl
    omega
  · exact h2

theorem deg_b (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof2 C G x y Sx Sy T Q a b) (hA : Acount C = 5) :
    inpOutDeg C b = 2 :=
  h.symm.deg_a r hδ hmin hlen hA

end Prof2
end KnuthSixProfile
