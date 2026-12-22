import KnuthConjecture.Small.KnuthSixCensusOne

set_option autoImplicit false
namespace KnuthSixProfile
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma KnuthInputAndBranch KnuthSixInputAnd
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- Replacing two gates keeps well-formedness and the other gates. -/
theorem replace_two {C : Circuit} (hwf : WFFrom 0 C) {T R : Nat} (hT : T < C.length)
    (hR : R < C.length) (hTR : T ≠ R) (gT gR : GateDef) (hlT : wireRefOk T gT.lhs)
    (hrT : wireRefOk T gT.rhs) (hlR : wireRefOk R gR.lhs) (hrR : wireRefOk R gR.rhs) :
    ∃ C' : Circuit, WFFrom 0 C' ∧ C'.length = C.length ∧ C'.getD T GATE_DEFAULT = gT ∧
      C'.getD R GATE_DEFAULT = gR ∧
      ∀ q, q < C.length → q ≠ T → q ≠ R → C'.getD q GATE_DEFAULT = C.getD q GATE_DEFAULT := by
  have hlen1 := L4R3ReplaceGateAt.replaceGateAt_length C T gT
  refine ⟨L4R3ReplaceGateAt.replaceGateAt R gR (L4R3ReplaceGateAt.replaceGateAt T gT C),
    L4R3ReplaceGateAt.WF_replaceGateAt _ (L4R3ReplaceGateAt.WF_replaceGateAt C hwf T gT hlT hrT)
      R gR hlR hrR,
    by rw [L4R3ReplaceGateAt.replaceGateAt_length, hlen1], ?_, ?_, ?_⟩
  · rw [replaceGateAt_getD _ R gR T (by rw [hlen1]; exact hT), ite_eq_right hTR,
      replaceGateAt_getD C T gT T hT, ite_eq_left rfl]
  · rw [replaceGateAt_getD _ R gR R (by rw [hlen1]; exact hR), ite_eq_left rfl]
  · intro q hq hqT hqR
    rw [replaceGateAt_getD _ R gR q (by rw [hlen1]; exact hq), ite_eq_right hqR,
      replaceGateAt_getD C T gT q hq, ite_eq_right hqT]

theorem inpOutDeg_congr {c c' : Circuit} (hlen : c'.length = c.length) {i : Nat}
    (h : ∀ q, q < c.length →
      refsInpB (c'.getD q GATE_DEFAULT) i = refsInpB (c.getD q GATE_DEFAULT) i) :
    inpOutDeg c' i = inpOutDeg c i := by
  unfold inpOutDeg
  rw [hlen]
  congr 1
  apply List.filter_congr
  intro q hq
  exact h q (List.mem_range.mp hq)

theorem refsInpB_false {gd : GateDef} {i : Nat} (h : ¬ (gd.lhs = .inp i ∨ gd.rhs = .inp i)) :
    refsInpB gd i = false := by
  cases hb : refsInpB gd i
  · rfl
  · exact absurd (reads_of_refsInpB hb) h

theorem refsGateB_false {gd : GateDef} {k : Nat} (h : ¬ (gd.lhs = .gate k ∨ gd.rhs = .gate k)) :
    refsGateB gd k = false := by
  cases hb : refsGateB gd k
  · rfl
  · exact absurd (reads_of_refsGateB hb) h

theorem side_of {gd : GateDef} {x : Nat} (h : gd.lhs = .inp x ∨ gd.rhs = .inp x) :
    ∃ V, (gd.lhs = .inp x ∧ gd.rhs = V) ∨ (gd.lhs = V ∧ gd.rhs = .inp x) := by
  rcases h with h1 | h1
  · exact ⟨_, Or.inl ⟨h1, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨rfl, h1⟩⟩

/-- A side `S = x ⊕ V` reads the gate `k` only as `V`. -/
theorem side_wire {gd : GateDef} {x k : Nat} {V : Wire}
    (hSo : (gd.lhs = .inp x ∧ gd.rhs = V) ∨ (gd.lhs = V ∧ gd.rhs = .inp x))
    (hk : refsGateB gd k = true) : V = .gate k := by
  rcases hSo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases reads_of_refsGateB hk with h | h
  · rw [h1] at h; cases h
  · rw [← h2]; exact h
  · rw [← h1]; exact h
  · rw [h2] at h; cases h

namespace Prof1
variable {C : Circuit} {G x y Sx Sy T z : Nat}

theorem reassemble (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof1 C G x y Sx Sy T z) (hzx : z ≠ x) (hzy : z ≠ y)
    {R w : Nat} {sR : Bool} (hR : R < C.length)
    (hfR : (C.getD R GATE_DEFAULT).fn = .xorLike sR)
    (hopsR : ((C.getD R GATE_DEFAULT).lhs = .gate T ∧ (C.getD R GATE_DEFAULT).rhs = .inp w) ∨
      ((C.getD R GATE_DEFAULT).lhs = .inp w ∧ (C.getD R GATE_DEFAULT).rhs = .gate T))
    (honly : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) T = true → q = R)
    (hw : w < 6) (hwz : w ≠ z) (hwx : w ≠ x) (hwy : w ≠ y) : False := by
  have hwf := hmin.wf
  obtain ⟨s, hfT⟩ := h.xorT
  have hT := h.base.hT
  have hGT := h.G_lt_T hwf
  have hTR : T < R := gate_operand_lt hwf hR (by
    rcases hopsR with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2)
  have hz6 : z < 6 := inp_lt6 r hmin hT h.readz
  obtain ⟨C', hwf', hlen', hCT, hCR, hgo⟩ := replace_two hwf hT hR (by omega)
    ⟨.xorLike false, .inp z, .inp w⟩ ⟨.xorLike (xor s sR), .gate T, .gate G⟩
    trivial trivial (show T < R from hTR) (show G < R by omega)
  -- every value but `T`'s is kept
  have hval : ∀ v q, q < C.length → q ≠ T →
      (runCircuitAux v [] C').getD q false = (runCircuitAux v [] C).getD q false := by
    intro v q
    induction q using Nat.strongRecOn with
    | _ q ih =>
      intro hq hqT
      have hq' : q < C'.length := by rw [hlen']; exact hq
      by_cases hqR : q = R
      · rw [hqR] at hq' ⊢
        have hGv := ih G (by omega) h.base.hG (by omega)
        have hTv : (runCircuitAux v [] C').getD T false = xor (v z) (v w) := by
          rw [gate_value hwf' (by rw [hlen']; exact hT) v, hCT]
          show xor (xor (v z) (v w)) false = _
          cases v z <;> cases v w <;> rfl
        rw [gate_value hwf' hq' v, hCR, xor_val_ops hwf hR hfR hopsR v]
        show xor (xor ((runCircuitAux v [] C').getD T false)
            ((runCircuitAux v [] C').getD G false)) (xor s sR) =
          xor (xor ((runCircuitAux v [] C).getD T false) (v w)) sR
        rw [hTv, hGv, h.T_val hwf hfT v]
        cases (runCircuitAux v [] C).getD G false <;> cases v z <;> cases v w <;> cases s <;>
          cases sR <;> rfl
      · rw [gate_value hwf' hq' v, gate_value hwf hq v, hgo q hq hqT hqR]
        have hw0 : ∀ w0 : Wire,
            (C.getD q GATE_DEFAULT).lhs = w0 ∨ (C.getD q GATE_DEFAULT).rhs = w0 →
            getWire v (runCircuitAux v [] C') w0 = getWire v (runCircuitAux v [] C) w0 := by
          intro w0 hw0
          cases w0 with
          | inp j => rfl
          | const b => rfl
          | gate k =>
              have hkq : k < q := gate_operand_lt hwf hq hw0
              have hkT : k ≠ T := by
                intro he
                rw [he] at hw0
                exact hqR (honly q hq (by
                  rcases hw0 with h1 | h1
                  · exact KnuthCritical.refsGateB_of_lhs h1
                  · exact KnuthCritical.refsGateB_of_rhs h1))
              exact ih k hkq (by omega) hkT
        rw [hw0 _ (Or.inl rfl), hw0 _ (Or.inr rfl)]
  have hout : ∀ v, circuitOutput C' v = circuitOutput C v := by
    intro v
    have hpos : 0 < C.length := by omega
    rw [output_eq_getD_last C' v (by rw [hlen']; exact hpos), output_eq_getD_last C v hpos, hlen']
    exact hval v (C.length - 1) (by omega) (by omega)
  have hmin' : LengthMinimalFor (MOD 3 r 6) C' :=
    lengthMinimalFor_of_same_length hmin hwf' (fun v => by rw [hout v]; exact hmin.computes v)
      hlen'
  -- the configuration in `C'`
  have hRx : ∀ j, (C.getD R GATE_DEFAULT).lhs = .inp j ∨ (C.getD R GATE_DEFAULT).rhs = .inp j →
      j = w := by
    intro j hj
    rcases hopsR with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj with h3 | h3
    · rw [h1] at h3; cases h3
    · rw [h2] at h3; cases h3; rfl
    · rw [h1] at h3; cases h3; rfl
    · rw [h2] at h3; cases h3
  have hrefsI : ∀ i, i ≠ z → i ≠ w → ∀ q, q < C.length →
      refsInpB (C'.getD q GATE_DEFAULT) i = refsInpB (C.getD q GATE_DEFAULT) i := by
    intro i hiz hiw q hq
    by_cases hqR : q = R
    · rw [hqR, hCR, refsInpB_false (gd := C.getD R GATE_DEFAULT)
        (fun hj => hiw (hRx i hj))]
      exact refsInpB_false (by rintro (h1 | h1) <;> cases h1)
    · by_cases hqT : q = T
      · rw [hqT, hCT, refsInpB_false (gd := C.getD T GATE_DEFAULT)
          (fun hj => hiz (h.T_inp hj))]
        apply refsInpB_false
        rintro (h1 | h1)
        · exact hiz (Wire.inp.inj h1).symm
        · exact hiw (Wire.inp.inj h1).symm
      · rw [hgo q hq hqT hqR]
  have hG' := hgo G h.base.hG (by omega) (by omega)
  have hSxT : Sx ≠ T := h.T_ne_of_x hzx h.base.readSx
  have hSyT : Sy ≠ T := h.T_ne_of_y hzy h.base.readSy
  have hSxR : Sx ≠ R := by
    intro he
    exact hwx (hRx x (by rw [← he]; exact h.base.readSx)).symm
  have hSyR : Sy ≠ R := by
    intro he
    exact hwy (hRx y (by rw [← he]; exact h.base.readSy)).symm
  have hSx' := hgo Sx h.base.hSx hSxT hSxR
  have hSy' := hgo Sy h.base.hSy hSyT hSyR
  have hnoT : ∀ k, refsGateB (C'.getD T GATE_DEFAULT) k = false := by
    intro k
    rw [hCT]
    exact refsGateB_false (by rintro (h1 | h1) <;> cases h1)
  have base' : InputAnd6 C' G x y Sx Sy R :=
    { hG := by rw [hlen']; exact h.base.hG
      hx := h.base.hx
      hy := h.base.hy
      hxy := h.base.hxy
      andG := by rw [hG']; exact h.base.andG
      lhsG := by rw [hG']; exact h.base.lhsG
      rhsG := by rw [hG']; exact h.base.rhsG
      degx := by
        rw [inpOutDeg_congr hlen' (hrefsI x (Ne.symm hzx) (Ne.symm hwx))]
        exact h.base.degx
      degy := by
        rw [inpOutDeg_congr hlen' (hrefsI y (Ne.symm hzy) (Ne.symm hwy))]
        exact h.base.degy
      hSx := by rw [hlen']; exact h.base.hSx
      hSy := by rw [hlen']; exact h.base.hSy
      xorSx := by rw [hSx']; exact h.base.xorSx
      xorSy := by rw [hSy']; exact h.base.xorSy
      readSx := by rw [hSx']; exact h.base.readSx
      readSy := by rw [hSy']; exact h.base.readSy
      hSxy := h.base.hSxy
      hT := by rw [hlen']; exact hR
      readT := by rw [hCR]; exact KnuthCritical.refsGateB_of_rhs rfl
      onlyT := by
        intro q hq hqr
        rw [hlen'] at hq
        by_cases hqR : q = R
        · exact hqR
        · by_cases hqT : q = T
          · rw [hqT, hnoT] at hqr
            cases hqr
          · rw [hgo q hq hqT hqR] at hqr
            exact absurd (h.base.onlyT q hq hqr) hqT
      and_input := by
        intro g hg a b cc hfg i hi
        rw [hlen'] at hg
        by_cases hgR : g = R
        · rw [hgR, hCR] at hfg
          cases hfg
        · by_cases hgT : g = T
          · rw [hgT, hCT] at hfg
            cases hfg
          · rw [hgo g hg hgT hgR] at hfg hi
            rcases h.base.and_input g hg a b cc hfg i hi with e | e
            · exact Or.inl e
            · exact absurd e hgT }
  have hP2 : Prof2 C' G x y Sx Sy R T z w :=
    { base := base'
      hQ := by rw [hlen']; exact hT
      xorQ := ⟨false, by rw [hCT]⟩
      readsQ := by rw [hCT]; exact Or.inl ⟨rfl, rfl⟩
      ha := hz6
      hb := hw
      hab := Ne.symm hwz
      onlyQ := by
        intro t ht htr
        rw [hlen'] at ht
        by_cases htR : t = R
        · exact htR
        · by_cases htT : t = T
          · rw [htT, hnoT] at htr
            cases htr
          · rw [hgo t ht htT htR] at htr
            exact absurd (honly t ht htr) htR
      xorT := ⟨xor s sR, by rw [hCR]⟩
      opsT := by rw [hCR]; exact Or.inl ⟨rfl, rfl⟩ }
  exact prof2_false r hδ hmin' (by rw [hlen']; exact hlen) hP2

theorem sideI_x (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof1 C G x y Sx Sy T z) (hzx : z ≠ x) (hzy : z ≠ y)
    {α β γ : Bool} (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ) {V : Wire}
    (hV : ((C.getD Sx GATE_DEFAULT).lhs = .inp x ∧ (C.getD Sx GATE_DEFAULT).rhs = V) ∨
      ((C.getD Sx GATE_DEFAULT).lhs = V ∧ (C.getD Sx GATE_DEFAULT).rhs = .inp x)) :
    SideI C x G Sx T z V α :=
  ⟨h.base.hx, inp_lt6 r hmin h.base.hT h.readz, hzx, h.base.hG, h.base.hSx, h.base.hT,
    ⟨α, β, γ, hfG, Or.inl ⟨h.base.lhsG, rfl⟩⟩, h.gG, h.base.xorSx, hV, h.xorT, h.opsT,
    h.base.readers_x, h.base.onlyT, h.VT_x r hδ hmin hlen hzy hV⟩

theorem sideI_y (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof1 C G x y Sx Sy T z) (hzx : z ≠ x) (hzy : z ≠ y)
    {α β γ : Bool} (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ) {V : Wire}
    (hV : ((C.getD Sy GATE_DEFAULT).lhs = .inp y ∧ (C.getD Sy GATE_DEFAULT).rhs = V) ∨
      ((C.getD Sy GATE_DEFAULT).lhs = V ∧ (C.getD Sy GATE_DEFAULT).rhs = .inp y)) :
    SideI C y G Sy T z V β :=
  ⟨h.base.hy, inp_lt6 r hmin h.base.hT h.readz, hzy, h.base.hG, h.base.hSy, h.base.hT,
    ⟨α, β, γ, hfG, Or.inr ⟨h.base.rhsG, rfl⟩⟩, h.gG, h.base.xorSy, hV, h.xorT, h.opsT,
    h.base.readers_y, h.base.onlyT, h.VT_y r hδ hmin hlen hzx hV⟩

theorem false_of (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : Prof1 C G x y Sx Sy T z)
    (hmax : ∀ q, q < C.length → KnuthHeight.height C q ≤ KnuthHeight.height C G)
    (hpref : ∀ q, q < C.length → KnuthHeight.height C q = KnuthHeight.height C G →
      KnuthHeight.IsXorAt C q → KnuthHeight.IsXorAt C G) : False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
  obtain ⟨α, β, γ, hfG⟩ := h.base.andG
  obtain ⟨s, hfT⟩ := h.xorT
  have hzx := h.z_ne_x r hδ hmin hlen
  have hzy := h.z_ne_y r hδ hmin hlen
  have hz6 : z < 6 := inp_lt6 r hmin h.base.hT h.readz
  have hT := h.base.hT
  have hGT := h.G_lt_T hwf
  obtain ⟨Vx, hVx⟩ := side_of h.base.readSx
  obtain ⟨Vy, hVy⟩ := side_of h.base.readSy
  obtain ⟨hA5, hK1, hdx, hcx⟩ := censusI_at r hδ hmin hlen
    (h.sideI_x r hδ hmin hlen hzx hzy hfG hVx) (h.thr_x r hδ hmin hlen hzx hfG)
  obtain ⟨-, -, hdy, hcy⟩ := censusI_at r hδ hmin hlen
    (h.sideI_y r hδ hmin hlen hzx hzy hfG hVy) (h.thr_y r hδ hmin hlen hzy hfG)
  -- readers of `T` are not `G, T, Sx, Sy`
  have hrd : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) T = true →
      q ≠ G ∧ q ≠ T ∧ q ≠ Sx ∧ q ≠ Sy := by
    intro q hq hqr
    have hTq : T < q := gate_operand_lt hwf hq (reads_of_refsGateB hqr)
    refine ⟨by omega, by omega, fun he => ?_, fun he => ?_⟩
    · rw [he] at hqr
      exact h.VT_x r hδ hmin hlen hzy hVx (side_wire hVx hqr)
    · rw [he] at hqr
      exact h.VT_y r hδ hmin hlen hzx hVy (side_wire hVy hqr)
  -- `z` has a second reader: else the reversible cut leaves four AND gates
  obtain ⟨qz, hqz, hqzT, hqzr⟩ :
      ∃ q, q < C.length ∧ q ≠ T ∧ refsInpB (C.getD q GATE_DEFAULT) z = true := by
    apply Classical.byContradiction
    intro hZ
    have hcut := KnuthSixCut.cut_six r hδ hwf hmin.computes hz6 hT [G] (by simp)
      (by simp [h.base.hG]) (by simp; omega) (by simp; omega)
      (fun q hq hqz => by
        right
        apply Classical.byContradiction
        intro hqT
        exact hZ ⟨q, hq, hqT, refsInpB_of_reads hqz⟩)
      (fun p hp q hq hqp => by
        rw [List.mem_singleton.mp hp] at hqp
        right
        exact h.base.onlyT q hq (by
          rcases hqp with h1 | h1
          · exact KnuthCritical.refsGateB_of_lhs h1
          · exact KnuthCritical.refsGateB_of_rhs h1))
      (fun v => by
        rw [h.T_val hwf hfT, h.T_val hwf hfT v, h.G_val hwf hfG, h.G_val hwf hfG v]
        have hx' : upd v z (!v z) x = v x := by simp [upd, Ne.symm hzx]
        have hy' : upd v z (!v z) y = v y := by simp [upd, Ne.symm hzy]
        have hz' : upd v z (!v z) z = !v z := by simp [upd]
        rw [hx', hy', hz']
        cases (xor ((xor (v x) α) && (xor (v y) β)) γ) <;> cases v z <;> cases s <;> rfl)
    have hk1 : kin true C [G] = 1 := by
      rw [kin_single, kindB_of_and hfG true]
      rfl
    omega
  have hqzG : qz ≠ G := by
    intro he
    rw [he] at hqzr
    rcases reads_of_refsInpB hqzr with h1 | h1
    · rw [h.base.lhsG] at h1
      exact hzx (Wire.inp.inj h1).symm
    · rw [h.base.rhsG] at h1
      exact hzy (Wire.inp.inj h1).symm
  have hqzR : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) T = true → q ≠ qz := by
    intro q hq hqr he
    rw [he] at hqr
    exact h.no_TZ r hmin hqz hqr (reads_of_refsInpB hqzr)
  -- `T` has exactly one reader `R`
  obtain ⟨R, hR, hRr⟩ := exists_reader_of_pos (h.T_live r hmin hzx hzy)
  have honly : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) T = true → q = R := by
    intro q hq hqr
    apply Classical.byContradiction
    intro hne
    obtain ⟨hRG, hRT, hRSx, hRSy⟩ := hrd R hR hRr
    obtain ⟨hqG, hqT, hqSx, hqSy⟩ := hrd q hq hqr
    have hRz := hqzR R hR hRr
    have hqz' := hqzR q hq hqr
    have hnd : [qz, R, q].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨Ne.symm hRz, Ne.symm hqz'⟩, Ne.symm hne⟩
    by_cases hqzx : qz = Sx
    · apply hdy qz R q hnd
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · refine ⟨hqz, ?_, Or.inl hqzr⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨by rw [hqzx]; exact h.base.hSxy, hqzG, hqzT⟩
      · exact ⟨hR, by simp [hRSy, hRG, hRT], Or.inr hRr⟩
      · exact ⟨hq, by simp [hqSy, hqG, hqT], Or.inr hqr⟩
    · apply hdx qz R q hnd
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨hqz, by simp [hqzx, hqzG, hqzT], Or.inl hqzr⟩
      · exact ⟨hR, by simp [hRSx, hRG, hRT], Or.inr hRr⟩
      · exact ⟨hq, by simp [hqSx, hqG, hqT], Or.inr hqr⟩
  have hdegT : gateOutDeg C T = 1 := gateOutDeg_one hR hRr honly
  obtain ⟨hRG, hRT, hRSx, hRSy⟩ := hrd R hR hRr
  have hTR : T < R := gate_operand_lt hwf hR (reads_of_refsGateB hRr)
  -- `R` is an XOR gate (K1)
  obtain ⟨sR, hfR⟩ : ∃ sR, (C.getD R GATE_DEFAULT).fn = .xorLike sR := by
    cases hRa : isAndFn (C.getD R GATE_DEFAULT).fn
    · exact xor_of_isAndFn hRa
    · exact (hK1 R hR hRa hRr).elim
  -- the other operand `V` of `R`
  obtain ⟨V, hopsR⟩ : ∃ V, ((C.getD R GATE_DEFAULT).lhs = .gate T ∧
      (C.getD R GATE_DEFAULT).rhs = V) ∨
      ((C.getD R GATE_DEFAULT).lhs = V ∧ (C.getD R GATE_DEFAULT).rhs = .gate T) := by
    rcases reads_of_refsGateB hRr with h1 | h1
    · exact ⟨_, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨rfl, h1⟩⟩
  have hRc := no_const_operand_of_lengthMinimal hmin hprof hR
  have hRnd := no_duplicate_operand_of_lengthMinimal hmin hprof hR
  rw [← getD_ops hR] at hRc hRnd
  cases V with
  | const b =>
      apply hRc
      rcases hopsR with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr ⟨b, h2⟩
      · exact Or.inl ⟨b, h1⟩
  | inp w =>
      -- `V = w` is a fresh input: reassemble into profile (ii)
      have hRw : (C.getD R GATE_DEFAULT).lhs = .inp w ∨ (C.getD R GATE_DEFAULT).rhs = .inp w := by
        rcases hopsR with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr h2
        · exact Or.inl h1
      have hw6 : w < 6 := inp_lt6 r hmin hR hRw
      have hwz : w ≠ z := fun he => h.no_TZ r hmin hR hRr (by rw [← he]; exact hRw)
      have hwx : w ≠ x := by
        intro he
        rcases h.base.readers_x R hR (refsInpB_of_reads (by rw [← he]; exact hRw)) with e | e
        · exact hRG e
        · exact hRSx e
      have hwy : w ≠ y := by
        intro he
        rcases h.base.readers_y R hR (refsInpB_of_reads (by rw [← he]; exact hRw)) with e | e
        · exact hRG e
        · exact hRSy e
      exact h.reassemble r hδ hmin hlen hzx hzy hR hfR hopsR honly hw6 hwz hwx hwy
  | gate k =>
      have hkT : k ≠ T := by
        intro he
        apply hRnd
        rcases hopsR with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, he]
      have hRk : refsGateB (C.getD R GATE_DEFAULT) k = true := by
        rcases hopsR with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact KnuthCritical.refsGateB_of_rhs h2
        · exact KnuthCritical.refsGateB_of_lhs h1
      have hkR : k < R := gate_operand_lt hwf hR (reads_of_refsGateB hRk)
      have hkG : k ≠ G := by
        intro he
        rw [he] at hRk
        have := h.base.onlyT R hR hRk
        omega
      have hk : k < C.length := by omega
      -- heights: `h(G) = h(T) + 1 = h(R) + 2 ≤ h(k) + 1`
      have hmemT : T ∈ gateReaders C G :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hT, h.base.readT⟩
      have hmemR : R ∈ gateReaders C T := List.mem_filter.mpr ⟨List.mem_range.mpr hR, hRr⟩
      have hmemRk : R ∈ gateReaders C k := List.mem_filter.mpr ⟨List.mem_range.mpr hR, hRk⟩
      have hhG := KnuthHeight.height_unique_reader hwf h.base.outDeg_G hmemT
      have hhT := KnuthHeight.height_unique_reader hwf hdegT hmemR
      have hhk := KnuthHeight.height_reader hwf hmemRk
      have hGxor : ¬ KnuthHeight.IsXorAt C G := by
        rintro ⟨s', hs'⟩
        rw [hfG] at hs'
        cases hs'
      -- `k` reads no gate: such a gate would be an input AND of maximal height
      have hkng : ∀ m, (C.getD k GATE_DEFAULT).lhs = .gate m ∨
          (C.getD k GATE_DEFAULT).rhs = .gate m → False := by
        intro m hm
        have hmk : m < k := gate_operand_lt hwf hk hm
        have hm' : m < C.length := by omega
        have hmemk : k ∈ gateReaders C m := List.mem_filter.mpr ⟨List.mem_range.mpr hk, by
          rcases hm with h1 | h1
          · exact KnuthCritical.refsGateB_of_lhs h1
          · exact KnuthCritical.refsGateB_of_rhs h1⟩
        have hhm := KnuthHeight.height_reader hwf hmemk
        have hmax_m := hmax m hm'
        have heq : KnuthHeight.height C m = KnuthHeight.height C G := by omega
        obtain ⟨a', b', c', hfm⟩ : ∃ a' b' c', (C.getD m GATE_DEFAULT).fn = .andLike a' b' c' := by
          cases hfm : (C.getD m GATE_DEFAULT).fn with
          | xorLike s' => exact (hGxor (hpref m hm' heq ⟨s', hfm⟩)).elim
          | andLike a' b' c' => exact ⟨a', b', c', rfl⟩
        have hmng : ∀ j, (C.getD m GATE_DEFAULT).lhs = .gate j ∨
            (C.getD m GATE_DEFAULT).rhs = .gate j → False := by
          intro j hj
          exact KnuthHeight.max_height_reads_no_gate hwf hm'
            (fun q hq => by rw [heq]; exact hmax q hq) j (by rw [← getD_ops hm']; exact hj)
        have hmc := no_const_operand_of_lengthMinimal hmin hprof hm'
        rw [← getD_ops hm'] at hmc
        obtain ⟨j, hj⟩ : ∃ j, (C.getD m GATE_DEFAULT).lhs = .inp j := by
          cases hl : (C.getD m GATE_DEFAULT).lhs with
          | inp j => exact ⟨j, rfl⟩
          | gate j => exact (hmng j (Or.inl hl)).elim
          | const b => exact (hmc (Or.inl ⟨b, hl⟩)).elim
        rcases h.base.and_input m hm' a' b' c' hfm j (Or.inl hj) with e | e
        · rw [e] at hm
          exact hkT (h.base.onlyT k hk (by
            rcases hm with h1 | h1
            · exact KnuthCritical.refsGateB_of_lhs h1
            · exact KnuthCritical.refsGateB_of_rhs h1))
        · rw [e, hfT] at hfm
          cases hfm
      -- so `k = u ⊕ u'` is a private input XOR
      have hkc := no_const_operand_of_lengthMinimal hmin hprof hk
      have hknd := no_duplicate_operand_of_lengthMinimal hmin hprof hk
      rw [← getD_ops hk] at hkc hknd
      obtain ⟨u, hlk⟩ : ∃ u, (C.getD k GATE_DEFAULT).lhs = .inp u := by
        cases hl : (C.getD k GATE_DEFAULT).lhs with
        | inp u => exact ⟨u, rfl⟩
        | gate j => exact (hkng j (Or.inl hl)).elim
        | const b => exact (hkc (Or.inl ⟨b, hl⟩)).elim
      obtain ⟨u', hrk⟩ : ∃ u', (C.getD k GATE_DEFAULT).rhs = .inp u' := by
        cases hr : (C.getD k GATE_DEFAULT).rhs with
        | inp u' => exact ⟨u', rfl⟩
        | gate j => exact (hkng j (Or.inr hr)).elim
        | const b => exact (hkc (Or.inr ⟨b, hr⟩)).elim
      have huu : u ≠ u' := by
        intro he
        apply hknd
        rw [hlk, hrk, he]
      have hu6 : u < 6 := inp_lt6 r hmin hk (Or.inl hlk)
      have hu'6 : u' < 6 := inp_lt6 r hmin hk (Or.inr hrk)
      obtain ⟨sk, hfk⟩ : ∃ sk, (C.getD k GATE_DEFAULT).fn = .xorLike sk := by
        cases hfk : (C.getD k GATE_DEFAULT).fn with
        | xorLike sk => exact ⟨sk, rfl⟩
        | andLike a' b' c' =>
            rcases h.base.and_input k hk a' b' c' hfk u (Or.inl hlk) with e | e
            · exact (hkG e).elim
            · exact (hkT e).elim
      have hdegk : gateOutDeg C k ≤ 1 :=
        KnuthSix.input_xor_private (by omega) hmin (KnuthSix.six_no_menu r hδ hlen) hk hu6 hu'6
          huu hfk (Or.inl ⟨hlk, hrk⟩)
      -- the sides `Sx, Sy` do not read `k`: its only reader `R` reads no input
      have hRin : ∀ j, (C.getD R GATE_DEFAULT).lhs = .inp j ∨
          (C.getD R GATE_DEFAULT).rhs = .inp j → False := by
        intro j hj
        rcases hopsR with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj with h3 | h3
        · rw [h1] at h3; cases h3
        · rw [h2] at h3; cases h3
        · rw [h1] at h3; cases h3
        · rw [h2] at h3; cases h3
      have hVk : ∀ {S i : Nat} {W : Wire}, S < C.length →
          (((C.getD S GATE_DEFAULT).lhs = .inp i ∧ (C.getD S GATE_DEFAULT).rhs = W) ∨
            ((C.getD S GATE_DEFAULT).lhs = W ∧ (C.getD S GATE_DEFAULT).rhs = .inp i)) →
          W ≠ .gate k := by
        intro S i W hS hSo he
        have hSk : refsGateB (C.getD S GATE_DEFAULT) k = true := by
          rcases hSo with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact KnuthCritical.refsGateB_of_rhs (h2.trans he)
          · exact KnuthCritical.refsGateB_of_lhs (h1.trans he)
        have hSR := KnuthCritical.only_reader hdegk hR hRk S hS hSk
        rw [hSR] at hSo
        apply hRin i
        rcases hSo with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      -- `k` does not read the pair `x, y`
      have hnpair : ¬ ((u = x ∧ u' = y) ∨ (u = y ∧ u' = x)) := by
        have hGp : KnuthMixedReaders.ReadsPair (C.get ⟨G, h.base.hG⟩) x y := by
          rw [← getD_ops h.base.hG]
          exact Or.inl ⟨h.base.lhsG, h.base.rhsG⟩
        rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
        · rw [e1] at hlk
          rw [e2] at hrk
          exact KnuthSix.six_pair_readers_false r hδ C hmin hlen h.base.hx h.base.hy h.base.hxy
            h.base.hG hk (Ne.symm hkG) hGp (by rw [← getD_ops hk]; exact Or.inl ⟨hlk, hrk⟩)
        · rw [e1] at hlk
          rw [e2] at hrk
          exact KnuthSix.six_pair_readers_false r hδ C hmin hlen h.base.hx h.base.hy h.base.hxy
            h.base.hG hk (Ne.symm hkG) hGp (by rw [← getD_ops hk]; exact Or.inr ⟨hlk, hrk⟩)
      have hfk' : isAndFn (C.getD k GATE_DEFAULT).fn = false := by rw [hfk]; rfl
      have hfR' : isAndFn (C.getD R GATE_DEFAULT).fn = false := by rw [hfR]; rfl
      by_cases hkx : u = x ∨ u' = x
      · -- the chain `k ⊕ T` survives the fixation of `y`
        have huy : u ≠ y := by
          intro he
          rcases hkx with e | e
          · exact h.base.hxy (e.symm.trans he)
          · exact hnpair (Or.inr ⟨he, e⟩)
        have hu'y : u' ≠ y := by
          intro he
          rcases hkx with e | e
          · exact hnpair (Or.inl ⟨e, he⟩)
          · exact h.base.hxy (e.symm.trans he)
        exact hcy k R u u' hk hR hfk' hlk hrk huy hu'y hfR' hopsR.symm hdegk
          (hVk h.base.hSy hVy)
      · -- the chain `k ⊕ T` survives the fixation of `x`
        have hux : u ≠ x := fun he => hkx (Or.inl he)
        have hu'x : u' ≠ x := fun he => hkx (Or.inr he)
        exact hcx k R u u' hk hR hfk' hlk hrk hux hu'x hfR' hopsR.symm hdegk
          (hVk h.base.hSx hVx)

end Prof1

/-- **Profile (i) holds** in every twelve-gate counterexample of branch (I.a). -/
theorem profileI_of (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {G x y Sx Sy T : Nat} (h : InputAnd6 C G x y Sx Sy T) : InputAnd6.ProfileI C G T :=
  fun s _z hfT hops hmax hpref =>
    Prof1.false_of r hδ hmin hlen ⟨h, ⟨s, hfT⟩, hops⟩ hmax hpref

end KnuthSixProfile
