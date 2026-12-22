import KnuthConjecture.Small.KnuthSixGateSides

set_option autoImplicit false
namespace KnuthSixProfile
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma KnuthInputAndBranch KnuthSixInputAnd
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- **Replacing a gate by one of equal value** keeps the length, the values and minimality. -/
theorem replace_gate {f : (Nat → Bool) → Bool} {C : Circuit} (hmin : LengthMinimalFor f C)
    {k : Nat} (hk : k < C.length) (gd : GateDef) (hl : wireRefOk k gd.lhs)
    (hr : wireRefOk k gd.rhs)
    (hval : ∀ v, evalGate gd.fn (getWire v (runCircuitAux v [] C) gd.lhs)
      (getWire v (runCircuitAux v [] C) gd.rhs) = (runCircuitAux v [] C).getD k false) :
    ∃ C' : Circuit, LengthMinimalFor f C' ∧ C'.length = C.length ∧
      (∀ v, runCircuitAux v [] C' = runCircuitAux v [] C) ∧
      C'.getD k GATE_DEFAULT = gd ∧
      ∀ q, q < C.length → q ≠ k → C'.getD q GATE_DEFAULT = C.getD q GATE_DEFAULT := by
  have hwf := hmin.wf
  have hrun : ∀ v, runCircuitAux v [] (L4R3ReplaceGateAt.replaceGateAt k gd C) =
      runCircuitAux v [] C := by
    intro v
    apply L4R3ReplaceGateAt.runCircuitAux_replaceGateAt v [] C k
    apply L4R3ReplaceGateAt.replacementCorrectFrom_of_computed v [] C hwf k hk gd
      (by simpa using hl) (by simpa using hr)
    show evalGate gd.fn (getWire v (runCircuitAux v [] C) gd.lhs)
        (getWire v (runCircuitAux v [] C) gd.rhs) =
      evalGate (C.getD k GATE_DEFAULT).fn
        (getWire v (runCircuitAux v [] C) (C.getD k GATE_DEFAULT).lhs)
        (getWire v (runCircuitAux v [] C) (C.getD k GATE_DEFAULT).rhs)
    rw [hval v, gate_value hwf hk v]
  refine ⟨_, lengthMinimalFor_of_same_length hmin
      (L4R3ReplaceGateAt.WF_replaceGateAt C hwf k gd hl hr)
      (fun v => by
        unfold circuitOutput
        rw [hrun v]
        exact hmin.computes v)
      (L4R3ReplaceGateAt.replaceGateAt_length C k _),
    L4R3ReplaceGateAt.replaceGateAt_length C k _, hrun, ?_, ?_⟩
  · rw [replaceGateAt_getD C k _ k hk, ite_eq_left rfl]
  · intro q hq hne
    rw [replaceGateAt_getD C k _ q hq, ite_eq_right hne]

theorem gateOutDeg_one {c : Circuit} {p t : Nat} (ht : t < c.length)
    (hr : refsGateB (c.getD t GATE_DEFAULT) p = true)
    (honly : ∀ q, q < c.length → refsGateB (c.getD q GATE_DEFAULT) p = true → q = t) :
    gateOutDeg c p = 1 := by
  rw [← gateReaders_length]
  have hmem : t ∈ gateReaders c p := List.mem_filter.mpr ⟨List.mem_range.mpr ht, hr⟩
  have hsub := L4R9ListCore.nodup_subset_length_le (gateReaders c p) [t]
    (List.nodup_range.filter _) (fun q hq => by
      obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq
      rw [honly q (List.mem_range.mp hq1) hq2]
      exact List.mem_singleton_self t)
  have hpos := List.length_pos_of_mem hmem
  simp only [List.length_singleton] at hsub
  omega

theorem three_le_inpOutDeg {c : Circuit} {i q1 q2 q3 : Nat} (hnd : [q1, q2, q3].Nodup)
    (h : ∀ q ∈ [q1, q2, q3], q < c.length ∧ refsInpB (c.getD q GATE_DEFAULT) i = true) :
    3 ≤ inpOutDeg c i :=
  L4R9ListCore.nodup_subset_length_le [q1, q2, q3]
    ((List.range c.length).filter (fun q => refsInpB (c.getD q GATE_DEFAULT) i)) hnd
    (fun q hq => List.mem_filter.mpr ⟨List.mem_range.mpr (h q hq).1, (h q hq).2⟩)

structure Prof1 (C : Circuit) (G x y Sx Sy T z : Nat) : Prop where
  base : InputAnd6 C G x y Sx Sy T
  xorT : ∃ s, (C.getD T GATE_DEFAULT).fn = .xorLike s
  opsT : ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .inp z) ∨
    ((C.getD T GATE_DEFAULT).lhs = .inp z ∧ (C.getD T GATE_DEFAULT).rhs = .gate G)

namespace Prof1
variable {C : Circuit} {G x y Sx Sy T z : Nat}

theorem G_lt_T (hwf : WFFrom 0 C) (h : Prof1 C G x y Sx Sy T z) : G < T :=
  h.base.G_lt_T hwf

theorem readz (h : Prof1 C G x y Sx Sy T z) :
    (C.getD T GATE_DEFAULT).lhs = .inp z ∨ (C.getD T GATE_DEFAULT).rhs = .inp z := by
  rcases h.opsT with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Or.inr h2
  · exact Or.inl h1

theorem T_inp (h : Prof1 C G x y Sx Sy T z) {j : Nat}
    (hj : (C.getD T GATE_DEFAULT).lhs = .inp j ∨ (C.getD T GATE_DEFAULT).rhs = .inp j) :
    j = z := by
  rcases h.opsT with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj with h3 | h3
  · rw [h1] at h3; cases h3
  · rw [h2] at h3; cases h3; rfl
  · rw [h1] at h3; cases h3; rfl
  · rw [h2] at h3; cases h3

theorem gG (h : Prof1 C G x y Sx Sy T z) (k : Nat) :
    refsGateB (C.getD G GATE_DEFAULT) k = false := by
  unfold refsGateB
  rw [h.base.lhsG, h.base.rhsG]
  simp

theorem G_val (hwf : WFFrom 0 C) (h : Prof1 C G x y Sx Sy T z) {α β γ : Bool}
    (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ) (v : Nat → Bool) :
    (runCircuitAux v [] C).getD G false = xor ((xor (v x) α) && (xor (v y) β)) γ := by
  rw [gate_value hwf h.base.hG v, hfG, h.base.lhsG, h.base.rhsG]
  rfl

theorem T_val (hwf : WFFrom 0 C) (h : Prof1 C G x y Sx Sy T z) {s : Bool}
    (hfT : (C.getD T GATE_DEFAULT).fn = .xorLike s) (v : Nat → Bool) :
    (runCircuitAux v [] C).getD T false =
      xor (xor ((runCircuitAux v [] C).getD G false) (v z)) s :=
  xor_val_ops hwf h.base.hT hfT h.opsT v

/-- `T` does not read `x`: `G ⊕ x` is one AND gate on `x, y`, a second reader of their pair. -/
theorem z_ne_x (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof1 C G x y Sx Sy T z) : z ≠ x := by
  intro hzx
  have hwf := hmin.wf
  obtain ⟨α, β, γ, hfG⟩ := h.base.andG
  obtain ⟨s, hfT⟩ := h.xorT
  have hGT := h.G_lt_T hwf
  obtain ⟨C', hmin', hlen', -, hT', hother⟩ := replace_gate hmin h.base.hT
    ⟨.andLike α (!β) (xor (xor α γ) s), .inp x, .inp y⟩ trivial trivial (fun v => by
      rw [h.T_val hwf hfT v, h.G_val hwf hfG v, hzx]
      show xor ((xor (v x) α) && (xor (v y) (!β))) (xor (xor α γ) s) = _
      cases v x <;> cases v y <;> cases α <;> cases β <;> cases γ <;> cases s <;> rfl)
  have hG' : C'.getD G GATE_DEFAULT = C.getD G GATE_DEFAULT := hother G h.base.hG (by omega)
  exact KnuthSix.six_pair_readers_false r hδ C' hmin' (by omega) h.base.hx h.base.hy h.base.hxy
    (show G < C'.length by rw [hlen']; exact h.base.hG)
    (show T < C'.length by rw [hlen']; exact h.base.hT) (by omega)
    (by rw [← getD_ops (show G < C'.length by rw [hlen']; exact h.base.hG), hG']
        exact Or.inl ⟨h.base.lhsG, h.base.rhsG⟩)
    (by rw [← getD_ops (show T < C'.length by rw [hlen']; exact h.base.hT), hT']
        exact Or.inl ⟨rfl, rfl⟩)

theorem z_ne_y (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof1 C G x y Sx Sy T z) : z ≠ y := by
  intro hzy
  have hwf := hmin.wf
  obtain ⟨α, β, γ, hfG⟩ := h.base.andG
  obtain ⟨s, hfT⟩ := h.xorT
  have hGT := h.G_lt_T hwf
  obtain ⟨C', hmin', hlen', -, hT', hother⟩ := replace_gate hmin h.base.hT
    ⟨.andLike (!α) β (xor (xor β γ) s), .inp x, .inp y⟩ trivial trivial (fun v => by
      rw [h.T_val hwf hfT v, h.G_val hwf hfG v, hzy]
      show xor ((xor (v x) (!α)) && (xor (v y) β)) (xor (xor β γ) s) = _
      cases v x <;> cases v y <;> cases α <;> cases β <;> cases γ <;> cases s <;> rfl)
  have hG' : C'.getD G GATE_DEFAULT = C.getD G GATE_DEFAULT := hother G h.base.hG (by omega)
  exact KnuthSix.six_pair_readers_false r hδ C' hmin' (by omega) h.base.hx h.base.hy h.base.hxy
    (show G < C'.length by rw [hlen']; exact h.base.hG)
    (show T < C'.length by rw [hlen']; exact h.base.hT) (by omega)
    (by rw [← getD_ops (show G < C'.length by rw [hlen']; exact h.base.hG), hG']
        exact Or.inl ⟨h.base.lhsG, h.base.rhsG⟩)
    (by rw [← getD_ops (show T < C'.length by rw [hlen']; exact h.base.hT), hT']
        exact Or.inl ⟨rfl, rfl⟩)

theorem T_ne_of_x (h : Prof1 C G x y Sx Sy T z) (hzx : z ≠ x) {q : Nat}
    (hq : (C.getD q GATE_DEFAULT).lhs = .inp x ∨ (C.getD q GATE_DEFAULT).rhs = .inp x) :
    q ≠ T := by
  intro he
  rw [he] at hq
  exact hzx (h.T_inp hq).symm

/-- The blocking bit of `x` is expensive: at the cheap one `G`, `T ≡ z` and `Sx` degenerate. -/
theorem thr_x (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof1 C G x y Sx Sy T z) (hzx : z ≠ x) {α β γ : Bool}
    (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ) : fixThr 6 r α = 4 := by
  have hwf := hmin.wf
  obtain ⟨s, hfT⟩ := h.xorT
  rcases fixThr_cases r hδ α with h3 | h4
  · exfalso
    have hGT := h.G_lt_T hwf
    have hTSx := h.T_ne_of_x hzx h.base.readSx
    have hnd : [G, T, Sx].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨by omega, Ne.symm h.base.Sx_ne_G⟩, Ne.symm hTSx⟩
    apply fix_on_false6 r hδ hmin hlen h.base.hx α [G, T, Sx] hnd (by simp [h3])
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨h.base.hG, degenOn_const γ (fun v hv => ?_)⟩
      rw [h.G_val hwf hfG v, hv]
      simp
    · refine ⟨h.base.hT, .inp z, xor γ s, fun k hk => Wire.noConfusion hk,
        fun j hj => by cases hj; exact hzx, fun v hv => ?_⟩
      rw [h.T_val hwf hfT v, h.G_val hwf hfG v, hv]
      show _ = xor (v z) (xor γ s)
      cases v z <;> cases γ <;> cases s <;> simp
    · exact ⟨h.base.hSx, degenOn_reads hwf α h.base.hSx h.base.readSx⟩
  · exact h4

theorem T_ne_of_y (h : Prof1 C G x y Sx Sy T z) (hzy : z ≠ y) {q : Nat}
    (hq : (C.getD q GATE_DEFAULT).lhs = .inp y ∨ (C.getD q GATE_DEFAULT).rhs = .inp y) :
    q ≠ T := by
  intro he
  rw [he] at hq
  exact hzy (h.T_inp hq).symm

theorem thr_y (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof1 C G x y Sx Sy T z) (hzy : z ≠ y) {α β γ : Bool}
    (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ) : fixThr 6 r β = 4 := by
  have hwf := hmin.wf
  obtain ⟨s, hfT⟩ := h.xorT
  rcases fixThr_cases r hδ β with h3 | h4
  · exfalso
    have hGT := h.G_lt_T hwf
    have hTSy := h.T_ne_of_y hzy h.base.readSy
    have hnd : [G, T, Sy].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨by omega, Ne.symm h.base.Sy_ne_G⟩, Ne.symm hTSy⟩
    apply fix_on_false6 r hδ hmin hlen h.base.hy β [G, T, Sy] hnd (by simp [h3])
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨h.base.hG, degenOn_const γ (fun v hv => ?_)⟩
      rw [h.G_val hwf hfG v, hv]
      simp
    · refine ⟨h.base.hT, .inp z, xor γ s, fun k hk => Wire.noConfusion hk,
        fun j hj => by cases hj; exact hzy, fun v hv => ?_⟩
      rw [h.T_val hwf hfT v, h.G_val hwf hfG v, hv]
      show _ = xor (v z) (xor γ s)
      cases v z <;> cases γ <;> cases s <;> simp
    · exact ⟨h.base.hSy, degenOn_reads hwf β h.base.hSy h.base.readSy⟩
  · exact h4

/-- `Sx ≠ x ⊕ T`: at the cheap bit of `y`, `G ≡ x`, `Sx ≡ z` and `Sy` degenerate. -/
theorem VT_x (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof1 C G x y Sx Sy T z) (hzy : z ≠ y) {V : Wire}
    (hV : ((C.getD Sx GATE_DEFAULT).lhs = .inp x ∧ (C.getD Sx GATE_DEFAULT).rhs = V) ∨
      ((C.getD Sx GATE_DEFAULT).lhs = V ∧ (C.getD Sx GATE_DEFAULT).rhs = .inp x)) :
    V ≠ .gate T := by
  intro hVT
  subst hVT
  have hwf := hmin.wf
  obtain ⟨α, β, γ, hfG⟩ := h.base.andG
  obtain ⟨s, hfT⟩ := h.xorT
  obtain ⟨sx, hfSx⟩ := h.base.xorSx
  have h3 : fixThr 6 r (!β) = 3 := fixThr_not r hδ (h.thr_y r hδ hmin hlen hzy hfG)
  have hnd : [G, Sx, Sy].Nodup := by
    simp [Ne.symm h.base.Sx_ne_G, Ne.symm h.base.Sy_ne_G, h.base.hSxy]
  apply fix_on_false6 r hδ hmin hlen h.base.hy (!β) [G, Sx, Sy] hnd (by simp [h3])
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · refine ⟨h.base.hG, .inp x, xor α γ, fun _ hk => Wire.noConfusion hk,
      fun j hj => by cases hj; exact h.base.hxy, fun v hv => ?_⟩
    rw [h.G_val hwf hfG v, hv]
    show _ = xor (v x) (xor α γ)
    cases v x <;> cases α <;> cases β <;> cases γ <;> rfl
  · refine ⟨h.base.hSx, .inp z, xor (xor α γ) (xor s sx), fun _ hk => Wire.noConfusion hk,
      fun j hj => by cases hj; exact hzy, fun v hv => ?_⟩
    rw [xor_val_ops hwf h.base.hSx hfSx hV v]
    show xor (xor (v x) ((runCircuitAux v [] C).getD T false)) sx = _
    rw [h.T_val hwf hfT v, h.G_val hwf hfG v, hv]
    show _ = xor (v z) (xor (xor α γ) (xor s sx))
    cases v x <;> cases v z <;> cases α <;> cases β <;> cases γ <;> cases s <;> cases sx <;> rfl
  · exact ⟨h.base.hSy, degenOn_reads hwf (!β) h.base.hSy h.base.readSy⟩

theorem VT_y (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof1 C G x y Sx Sy T z) (hzx : z ≠ x) {V : Wire}
    (hV : ((C.getD Sy GATE_DEFAULT).lhs = .inp y ∧ (C.getD Sy GATE_DEFAULT).rhs = V) ∨
      ((C.getD Sy GATE_DEFAULT).lhs = V ∧ (C.getD Sy GATE_DEFAULT).rhs = .inp y)) :
    V ≠ .gate T := by
  intro hVT
  subst hVT
  have hwf := hmin.wf
  obtain ⟨α, β, γ, hfG⟩ := h.base.andG
  obtain ⟨s, hfT⟩ := h.xorT
  obtain ⟨sy, hfSy⟩ := h.base.xorSy
  have h3 : fixThr 6 r (!α) = 3 := fixThr_not r hδ (h.thr_x r hδ hmin hlen hzx hfG)
  have hnd : [G, Sy, Sx].Nodup := by
    simp [Ne.symm h.base.Sx_ne_G, Ne.symm h.base.Sy_ne_G, Ne.symm h.base.hSxy]
  apply fix_on_false6 r hδ hmin hlen h.base.hx (!α) [G, Sy, Sx] hnd (by simp [h3])
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · refine ⟨h.base.hG, .inp y, xor β γ, fun _ hk => Wire.noConfusion hk,
      fun j hj => by cases hj; exact Ne.symm h.base.hxy, fun v hv => ?_⟩
    rw [h.G_val hwf hfG v, hv]
    show _ = xor (v y) (xor β γ)
    cases v y <;> cases α <;> cases β <;> cases γ <;> rfl
  · refine ⟨h.base.hSy, .inp z, xor (xor β γ) (xor s sy), fun _ hk => Wire.noConfusion hk,
      fun j hj => by cases hj; exact hzx, fun v hv => ?_⟩
    rw [xor_val_ops hwf h.base.hSy hfSy hV v]
    show xor (xor (v y) ((runCircuitAux v [] C).getD T false)) sy = _
    rw [h.T_val hwf hfT v, h.G_val hwf hfG v, hv]
    show _ = xor (v z) (xor (xor β γ) (xor s sy))
    cases v y <;> cases v z <;> cases α <;> cases β <;> cases γ <;> cases s <;> cases sy <;> rfl
  · exact ⟨h.base.hSx, degenOn_reads hwf (!α) h.base.hSx h.base.readSx⟩

/-- No reader of `T` reads `z`: an AND would be a third input AND, and `T ⊕ z` is `G` up to a
constant. -/
theorem no_TZ (r : Nat) (hmin : LengthMinimalFor (MOD 3 r 6) C) (h : Prof1 C G x y Sx Sy T z)
    {q : Nat} (hq : q < C.length) (hqT : refsGateB (C.getD q GATE_DEFAULT) T = true)
    (hqz : (C.getD q GATE_DEFAULT).lhs = .inp z ∨ (C.getD q GATE_DEFAULT).rhs = .inp z) :
    False := by
  have hwf := hmin.wf
  have hTq : T < q := gate_operand_lt hwf hq (reads_of_refsGateB hqT)
  have hGT := h.G_lt_T hwf
  obtain ⟨s, hfT⟩ := h.xorT
  obtain ⟨fq, hfq⟩ : ∃ f, (C.getD q GATE_DEFAULT).fn = f := ⟨_, rfl⟩
  cases fq with
  | andLike a b c =>
      rcases h.base.and_input q hq a b c hfq z hqz with he | he
      · rw [he, h.gG T] at hqT
        cases hqT
      · omega
  | xorLike sq =>
      have hops : ((C.getD q GATE_DEFAULT).lhs = .gate T ∧ (C.getD q GATE_DEFAULT).rhs = .inp z) ∨
          ((C.getD q GATE_DEFAULT).lhs = .inp z ∧ (C.getD q GATE_DEFAULT).rhs = .gate T) := by
        rcases reads_of_refsGateB hqT with h1 | h1 <;> rcases hqz with h2 | h2
        · rw [h1] at h2; cases h2
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · rw [h1] at h2; cases h2
      obtain ⟨C', hmin', hlen', -, hq', -⟩ := replace_gate hmin hq
        ⟨.xorLike (xor s sq), .gate G, .const false⟩ (show G < q by omega) trivial (fun v => by
          rw [xor_val_ops hwf hq hfq hops v]
          show xor (xor ((runCircuitAux v [] C).getD G false) false) (xor s sq) =
            xor (xor ((runCircuitAux v [] C).getD T false) (v z)) sq
          rw [h.T_val hwf hfT v]
          cases (runCircuitAux v [] C).getD G false <;> cases v z <;> cases s <;> cases sq <;>
            rfl)
      have hq'l : q < C'.length := by rw [hlen']; exact hq
      have hc := no_const_operand_of_lengthMinimal hmin' (MOD3_profile r 6 (by omega)) hq'l
      rw [← getD_ops hq'l, hq'] at hc
      exact hc (Or.inr ⟨false, rfl⟩)

/-- `T` has a reader: as the output it would depend on `x, y, z` only. -/
theorem T_live (r : Nat) (hmin : LengthMinimalFor (MOD 3 r 6) C) (h : Prof1 C G x y Sx Sy T z)
    (hzx : z ≠ x) (hzy : z ≠ y) : 0 < gateOutDeg C T := by
  apply gates_live_of_lengthMinimal hmin T
  apply Classical.byContradiction
  intro hlast
  have hwf := hmin.wf
  have hT := h.base.hT
  have hTl : T = C.length - 1 := by omega
  obtain ⟨α, β, γ, hfG⟩ := h.base.andG
  obtain ⟨s, hfT⟩ := h.xorT
  have hout : ∀ v, MOD 3 r 6 v =
      xor (xor (xor ((xor (v x) α) && (xor (v y) β)) γ) (v z)) s := by
    intro v
    rw [← hmin.computes v, output_eq_getD_last C v (by omega), ← hTl, h.T_val hwf hfT v,
      h.G_val hwf hfG v]
  obtain ⟨v1, h1x, h1y, h1z, h1⟩ := KnuthSixMixed.MOD6_true_three_fixed r h.base.hxy
    (Ne.symm hzx) (Ne.symm hzy) false false false
  obtain ⟨v2, h2x, h2y, h2z, h2⟩ := KnuthSixMixed.MOD6_true_three_fixed (r + 1) h.base.hxy
    (Ne.symm hzx) (Ne.symm hzy) false false false
  have h2' := MOD_succ_false h2
  rw [hout, h1x, h1y, h1z] at h1
  rw [hout, h2x, h2y, h2z, h1] at h2'
  cases h2'

end Prof1
end KnuthSixProfile
