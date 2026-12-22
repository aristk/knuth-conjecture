import KnuthConjecture.Small.KnuthSixMixed

set_option autoImplicit false
namespace KnuthSixInputAnd
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma KnuthInputAndBranch
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- **Branch (I.a) at six inputs.** The AND gate `G` reads the inputs `x, y`;
both are read twice, their second readers are the XOR gates `Sx ≠ Sy`, `T` is
the only reader of `G`, and every AND gate reading an input is `G` or `T`. -/
structure InputAnd6 (C : Circuit) (G x y Sx Sy T : Nat) : Prop where
  hG : G < C.length
  hx : x < 6
  hy : y < 6
  hxy : x ≠ y
  andG : ∃ a b cc, (C.getD G GATE_DEFAULT).fn = .andLike a b cc
  lhsG : (C.getD G GATE_DEFAULT).lhs = .inp x
  rhsG : (C.getD G GATE_DEFAULT).rhs = .inp y
  degx : inpOutDeg C x = 2
  degy : inpOutDeg C y = 2
  hSx : Sx < C.length
  hSy : Sy < C.length
  xorSx : ∃ s, (C.getD Sx GATE_DEFAULT).fn = .xorLike s
  xorSy : ∃ s, (C.getD Sy GATE_DEFAULT).fn = .xorLike s
  readSx : (C.getD Sx GATE_DEFAULT).lhs = .inp x ∨ (C.getD Sx GATE_DEFAULT).rhs = .inp x
  readSy : (C.getD Sy GATE_DEFAULT).lhs = .inp y ∨ (C.getD Sy GATE_DEFAULT).rhs = .inp y
  hSxy : Sx ≠ Sy
  hT : T < C.length
  readT : refsGateB (C.getD T GATE_DEFAULT) G = true
  onlyT : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) G = true → q = T
  and_input : ∀ g, g < C.length → ∀ a b cc : Bool,
    (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
    ∀ i, ((C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) →
      g = G ∨ g = T

/-- A second reader of an input of an input AND gate is an XOR gate: two AND
readers are a menu witness. -/
theorem second_reader6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) {G i : Nat}
    (hG : G < C.length) {α β γ : Bool} (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ)
    (hi : i < 6) (hdi : 2 ≤ inpOutDeg C i)
    (hGi : (C.getD G GATE_DEFAULT).lhs = .inp i ∨ (C.getD G GATE_DEFAULT).rhs = .inp i) :
    ∃ S, S < C.length ∧ S ≠ G ∧
      ((C.getD S GATE_DEFAULT).lhs = .inp i ∨ (C.getD S GATE_DEFAULT).rhs = .inp i) ∧
      ∃ s, (C.getD S GATE_DEFAULT).fn = .xorLike s := by
  have hno := KnuthSix.six_no_menu r hδ hlen
  obtain ⟨S, hS, hSG, hSi⟩ := KnuthInputAND.other_input_reader (p := G) hdi
  rw [← getD_ops hS] at hSi
  refine ⟨S, hS, hSG, hSi, ?_⟩
  obtain ⟨fS, hfS⟩ : ∃ f, (C.getD S GATE_DEFAULT).fn = f := ⟨_, rfl⟩
  cases fS with
  | xorLike s => exact ⟨s, hfS⟩
  | andLike a' b' c' =>
      exact (hno (KnuthDoubleBlocked.two_and_readers_witness_at (m := 5) (by omega) hmin i hi
        hS hG hSG (by rw [← getD_ops hS]; exact hSi) (by rw [← getD_ops hG]; exact hGi)
        a' b' c' α β γ (by rw [← getD_ops hS]; exact hfS)
        (by rw [← getD_ops hG]; exact hfG))).elim

theorem inputAnd6_exists (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) {G x y : Nat}
    (hG : G < C.length) {α β γ : Bool} (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ)
    (hl : (C.getD G GATE_DEFAULT).lhs = .inp x) (hr : (C.getD G GATE_DEFAULT).rhs = .inp y) :
    ∃ Sx Sy T, InputAnd6 C G x y Sx Sy T := by
  have hprof := MOD3_profile r 6 (by omega)
  have hK : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  have hstr := KnuthGeneral.counterexample_structure_ih (n := 6) (r := r) (by omega) (by omega)
    KnuthGeneral.kBelow_six hmin (by omega)
  have hops := no_extra_input_operand_of_lengthMinimal hmin hprof hG
  have hnd := no_duplicate_operand_of_lengthMinimal hmin hprof hG
  rw [← getD_ops hG] at hops hnd
  have hx : x < 6 := hops.1 x hl
  have hy : y < 6 := hops.2 y hr
  have hxy : x ≠ y := fun h => hnd (by rw [hl, hr, h])
  obtain ⟨hdx, hdy⟩ :=
    KnuthInputAND.direct_and_degrees 6 r (by omega) C hmin hG hx hy hxy α β γ hfG hl hr
  have hdx2 : inpOutDeg C x = 2 := by rcases hstr.2.2.2.2.1 x hx with h | h <;> omega
  have hdy2 : inpOutDeg C y = 2 := by rcases hstr.2.2.2.2.1 y hy with h | h <;> omega
  obtain ⟨Sx, hSx, hSxG, hSxr, sx, hfSx⟩ :=
    second_reader6 r hδ hmin hlen hG hfG hx (by omega) (Or.inl hl)
  obtain ⟨Sy, hSy, hSyG, hSyr, sy, hfSy⟩ :=
    second_reader6 r hδ hmin hlen hG hfG hy (by omega) (Or.inr hr)
  have hSxy : Sx ≠ Sy := by
    intro he
    rw [← he] at hSyr
    have hpair : KnuthMixedReaders.ReadsPair (C.getD Sx GATE_DEFAULT) x y := by
      rcases hSxr with h1 | h1 <;> rcases hSyr with h2 | h2
      · rw [h1] at h2; cases h2; exact absurd rfl hxy
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · rw [h1] at h2; cases h2; exact absurd rfl hxy
    exact KnuthSix.six_pair_readers_false r hδ C hmin hlen hx hy hxy hG hSx (Ne.symm hSxG)
      (by rw [← getD_ops hG]; exact Or.inl ⟨hl, hr⟩) (by rw [← getD_ops hSx]; exact hpair)
  obtain ⟨T, hT, hTr, hTonly, hand⟩ :=
    KnuthMixedGeneral.mixed_and_input (m := 4) (by omega) (by omega) KnuthGeneral.kBelow_six hmin
      (by show C.length < knuthK 6 r; omega) hx hSx hG hfSx (refsInpB_of_reads hSxr) hfG
      (refsInpB_of_reads (Or.inl hl))
  exact ⟨Sx, Sy, T, hG, hx, hy, hxy, ⟨α, β, γ, hfG⟩, hl, hr, hdx2, hdy2, hSx, hSy, ⟨sx, hfSx⟩,
    ⟨sy, hfSy⟩, hSxr, hSyr, hSxy, hT, hTr, hTonly, hand⟩

namespace InputAnd6
variable {C : Circuit} {G x y Sx Sy T : Nat}

theorem G_lt_T (hwf : WFFrom 0 C) (h : InputAnd6 C G x y Sx Sy T) : G < T :=
  gate_operand_lt hwf h.hT (reads_of_refsGateB h.readT)

theorem outDeg_G (h : InputAnd6 C G x y Sx Sy T) : gateOutDeg C G = 1 :=
  outDeg_eq_one h.hT h.readT h.onlyT

theorem Sx_ne_G (h : InputAnd6 C G x y Sx Sy T) : Sx ≠ G := by
  intro he
  obtain ⟨s, hs⟩ := h.xorSx
  obtain ⟨a, b, cc, hf⟩ := h.andG
  rw [he, hf] at hs
  cases hs

theorem Sy_ne_G (h : InputAnd6 C G x y Sx Sy T) : Sy ≠ G := by
  intro he
  obtain ⟨s, hs⟩ := h.xorSy
  obtain ⟨a, b, cc, hf⟩ := h.andG
  rw [he, hf] at hs
  cases hs

/-- The readers of `x` are `G` and `Sx`. -/
theorem readers_x (h : InputAnd6 C G x y Sx Sy T) :
    ∀ q, q < C.length → refsInpB (C.getD q GATE_DEFAULT) x = true → q = G ∨ q = Sx :=
  readers_of_deg_two h.degx h.hG h.hSx (Ne.symm h.Sx_ne_G) (refsInpB_of_reads (Or.inl h.lhsG))
    (refsInpB_of_reads h.readSx)

/-- The readers of `y` are `G` and `Sy`. -/
theorem readers_y (h : InputAnd6 C G x y Sx Sy T) :
    ∀ q, q < C.length → refsInpB (C.getD q GATE_DEFAULT) y = true → q = G ∨ q = Sy :=
  readers_of_deg_two h.degy h.hG h.hSy (Ne.symm h.Sy_ne_G) (refsInpB_of_reads (Or.inr h.rhsG))
    (refsInpB_of_reads h.readSy)

/-- **§6, nonlinear `T`.** The other operand of an AND gate `T` is a gate:
`x` or `y` would be a triangle; another input read once is blocked by `G`;
read twice, it makes `G` branch. -/
theorem T_second6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : InputAnd6 C G x y Sx Sy T) {αT βT γT : Bool}
    (hfT : (C.getD T GATE_DEFAULT).fn = .andLike αT βT γT) :
    ∃ U, U ≠ G ∧ (((C.getD T GATE_DEFAULT).lhs = .gate G ∧
      (C.getD T GATE_DEFAULT).rhs = .gate U) ∨
      ((C.getD T GATE_DEFAULT).lhs = .gate U ∧ (C.getD T GATE_DEFAULT).rhs = .gate G)) := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
  have hno := KnuthSix.six_no_menu r hδ hlen
  have hK : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  have hT := h.hT
  obtain ⟨α, β, γ, hfG⟩ := h.andG
  have hTc := no_const_operand_of_lengthMinimal hmin hprof hT
  have hTops := no_extra_input_operand_of_lengthMinimal hmin hprof hT
  have hTnd := no_duplicate_operand_of_lengthMinimal hmin hprof hT
  rw [← getD_ops hT] at hTc hTops hTnd
  have hGT := h.G_lt_T hwf
  obtain ⟨W, hW⟩ : ∃ W, ((C.getD T GATE_DEFAULT).lhs = .gate G ∧
      (C.getD T GATE_DEFAULT).rhs = W) ∨
      ((C.getD T GATE_DEFAULT).lhs = W ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) := by
    rcases reads_of_refsGateB h.readT with h1 | h1
    · exact ⟨_, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨rfl, h1⟩⟩
  cases W with
  | const b0 =>
      rcases hW with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact (hTc (Or.inr ⟨b0, h2⟩)).elim
      · exact (hTc (Or.inl ⟨b0, h1⟩)).elim
  | gate U =>
      refine ⟨U, fun he => hTnd ?_, hW⟩
      rcases hW with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, he]
  | inp i =>
      exfalso
      have hTi : (C.getD T GATE_DEFAULT).lhs = .inp i ∨ (C.getD T GATE_DEFAULT).rhs = .inp i := by
        rcases hW with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr h2
        · exact Or.inl h1
      have hi : i < 6 := by
        rcases hTi with h1 | h1
        · exact hTops.1 i h1
        · exact hTops.2 i h1
      by_cases hix : i = x
      · rw [hix] at hW
        exact triangle_impossible hmin hT hGT h.onlyT hW (Or.inl ⟨h.lhsG, h.rhsG⟩)
      by_cases hiy : i = y
      · rw [hiy] at hW
        exact triangle_impossible hmin hT hGT h.onlyT hW (Or.inr ⟨h.lhsG, h.rhsG⟩)
      have hstr := KnuthGeneral.counterexample_structure_ih (n := 6) (r := r) (by omega)
        (by omega) KnuthGeneral.kBelow_six hmin (by omega)
      rcases hstr.2.2.2.2.1 i hi with hdeg | hdeg
      · obtain ⟨bG, hbG⟩ : ∃ bG, ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ bG = αT) ∨
            ((C.getD T GATE_DEFAULT).rhs = .gate G ∧ bG = βT) := by
          rcases hW with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ⟨αT, Or.inl ⟨h1, rfl⟩⟩
          · exact ⟨βT, Or.inr ⟨h2, rfl⟩⟩
        obtain ⟨vx, vy, hv⟩ := and_attains α β γ bG
        exact KnuthSix.input_blocker_false r hwf hmin.computes i hi (fun _ => False) T hT αT βT γT
          bG hfT G hbG (fun q hq hread => by
            right
            apply Classical.byContradiction
            intro hqT
            have := KnuthInputAND.only_reader_getD hdeg hT hTi q hq hqT
            rw [refsInpB_of_reads hread] at this
            cases this)
          (fun _ _ _ hs _ => hs.elim) id id h.hx h.hy h.hxy vx vy (fun z hzx hzy => by
            rw [gate_value hwf h.hG z, hfG, h.lhsG, h.rhsG]
            show evalGate _ (z x) (z y) = _
            rw [hzx, hzy]
            exact hv)
      · have hb := KnuthDeadOperand.and_reader_operand_shared (m := 5) (by omega) hmin hno i hi
          (by omega) T hT αT βT γT (by rw [← getD_ops hT]; exact hfT)
          (by rw [← getD_ops hT]; exact hTi) G h.hG
          (by rw [← getD_ops hT]; exact reads_of_refsGateB h.readT)
        exact hb h.outDeg_G

end InputAnd6

theorem mergeLast6_getD {D : Circuit} {t : Nat} (ht : t < D.length) :
    (mergeLast (4 + 1) D).getD t GATE_DEFAULT =
      negGate 4 (relabelGate (mergeMap (4 + 1)) (D.getD t GATE_DEFAULT)) := by
  show ((D.map (relabelGate (mergeMap (4 + 1)))).map (negGate 4)).getD t GATE_DEFAULT = _
  rw [getD_map_gate _ _ (by simpa using ht), getD_map_gate _ D ht]

theorem merged_inp6 (y : Nat → Bool) {t : Nat} (ht : t = 4 ∨ t = 5) :
    flipAt 4 y (mergeMap (4 + 1) t) = !y 4 := by
  rcases ht with rfl | rfl <;> simp [flipAt, mergeMap]

theorem merged_other6 (y : Nat → Bool) {t : Nat} (h4 : t ≠ 4) (h5 : t ≠ 5) :
    flipAt 4 y (mergeMap (4 + 1) t) = y t := by
  simp [flipAt, mergeMap, h4, h5]

theorem merged_refs6 {D : Circuit} {p : Nat} (p' : GateDef) {t : Nat} (ht : t < D.length)
    (htp : t ≠ p) (k : Nat) :
    refsGateB ((L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (4 + 1) D)).getD t
      GATE_DEFAULT) k = refsGateB (D.getD t GATE_DEFAULT) k := by
  rw [replaceGateAt_getD _ p p' t (by simpa using ht), ite_eq_right htp, mergeLast6_getD ht,
    KnuthMenuLemmas.refsGateB_negGate, refsGateB_relabelGate]

theorem merged_dead6 {D : Circuit} {p : Nat} (p' : GateDef) (hp'l : ∀ k, p'.lhs ≠ .gate k)
    (hp'r : ∀ k, p'.rhs ≠ .gate k) (P : List Nat) (val : Nat → Bool)
    (hdead : ∀ q ∈ P, ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q = true → t = p) :
    KnuthConstify.Admissible P val
      (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (4 + 1) D)) := by
  intro q0 hq0
  right
  intro t ht hread
  exfalso
  have htD : t < D.length := by
    have h := ht
    rw [L4R3ReplaceGateAt.replaceGateAt_length, mergeLast_length] at h
    exact h
  have hr : refsGateB ((L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (4 + 1) D)).getD t
      GATE_DEFAULT) q0 = true := by
    rw [getD_eq_get_of_lt _ t ht]
    rcases hread with h | h
    · exact KnuthCritical.refsGateB_of_lhs h
    · exact KnuthCritical.refsGateB_of_rhs h
  by_cases htp : t = p
  · rw [htp, replaceGateAt_getD _ p p' p (by rw [← htp]; simpa using htD), ite_eq_left rfl] at hr
    rcases reads_of_refsGateB hr with h | h
    · exact hp'l q0 h
    · exact hp'r q0 h
  · rw [merged_refs6 p' htD htp] at hr
    exact htp (hdead q0 hq0 t htD hr)

/-- An AND gate reading inputs 4 and 5 reads the merged input twice. -/
theorem merged_G_degen6 {D : Circuit} (hwf : WFFrom 0 D) {G p : Nat} (hG : G < D.length)
    (hGl : (D.getD G GATE_DEFAULT).lhs = .inp 4) (hGr : (D.getD G GATE_DEFAULT).rhs = .inp 5)
    (hpG : p ≠ G) (p' : GateDef) (hwl : wireRefOk p p'.lhs) (hwr : wireRefOk p p'.rhs)
    (P : List Nat) (val : Nat → Bool) (hGP : G ∉ P) :
    DegenAllX (KnuthConstify.constify P val
      (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (4 + 1) D))) G := by
  have hwf3 : WFFrom 0 (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (4 + 1) D)) :=
    L4R3ReplaceGateAt.WF_replaceGateAt _ (WFFrom_mergeLast (4 + 1) D hwf) p p' hwl hwr
  have hG3 : G < (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (4 + 1) D)).length := by
    rw [L4R3ReplaceGateAt.replaceGateAt_length, mergeLast_length]
    exact hG
  have hG4 : G < (KnuthConstify.constify P val
      (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (4 + 1) D))).length := by
    rw [KnuthConstify.constify_length]
    exact hG3
  have hget : (KnuthConstify.constify P val
      (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (4 + 1) D))).get ⟨G, hG4⟩ =
      negGate 4 (relabelGate (mergeMap (4 + 1)) (D.getD G GATE_DEFAULT)) := by
    rw [KnuthConstify.constify_get_not_mem val _ hG3 hGP, ← getD_eq_get_of_lt _ G hG3,
      replaceGateAt_getD _ p p' G (by simpa using hG), ite_eq_right (Ne.symm hpG), mergeLast6_getD hG]
  apply KnuthMixedReaders.degen_of_same_input (KnuthConstify.WFFrom_constify P val _ hwf3)
    hG4 (i := 4)
  · rw [hget]
    show relabelWire (mergeMap (4 + 1)) (D.getD G GATE_DEFAULT).lhs = _
    rw [hGl]
    simp [relabelWire, mergeMap]
  · rw [hget]
    show relabelWire (mergeMap (4 + 1)) (D.getD G GATE_DEFAULT).rhs = _
    rw [hGr]
    simp [relabelWire, mergeMap]

/-- **Merge with a replaced gate** at six inputs: merge inputs 4, 5 and
replace `p` by an equivalent gate `p'`; three deletions are a menu witness
against the merge threshold. -/
theorem merge_finish6 (r : Nat) {D : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) D)
    (hno : ¬ MenuWitness 6 r D) {p : Nat} (hp : p < D.length) (p' : GateDef)
    (hwl : wireRefOk p p'.lhs) (hwr : wireRefOk p p'.rhs)
    (hval : ∀ y : Nat → Bool,
      evalGate p'.fn (getWire y (runCircuitAux y [] (mergeLast (4 + 1) D)) p'.lhs)
          (getWire y (runCircuitAux y [] (mergeLast (4 + 1) D)) p'.rhs) =
        (runCircuitAux y [] (mergeLast (4 + 1) D)).getD p false)
    (P : List Nat) (val : Nat → Bool)
    (hP : KnuthConstify.Admissible P val
      (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (4 + 1) D)))
    (hPlt : ∀ q ∈ P, q < D.length)
    (hlast : KnuthConstify.Keep P val
      (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (4 + 1) D)) (D.length - 1))
    (S : List Nat) (hnd : (P ++ S).Nodup)
    (hS : ∀ q ∈ S, q < D.length ∧ DegenAllX (KnuthConstify.constify P val
      (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (4 + 1) D))) q)
    (h3 : 3 ≤ P.length + S.length) : False := by
  have hwf := hmin.wf
  have hwf2 : WFFrom 0 (mergeLast (4 + 1) D) := WFFrom_mergeLast _ D hwf
  have hlen2 : (mergeLast (4 + 1) D).length = D.length := mergeLast_length _ D
  have hp2 : p < (mergeLast (4 + 1) D).length := by rw [hlen2]; exact hp
  have hcomp2 : ∀ y, circuitOutput (mergeLast (4 + 1) D) y = MOD 3 (r + 1) 5 y := by
    intro y
    rw [circuitOutput_mergeLast, hmin.computes]
    exact MOD_mergeLast r 4 y
  have hwf3 := L4R3ReplaceGateAt.WF_replaceGateAt _ hwf2 p p' hwl hwr
  have hlen3 : (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (4 + 1) D)).length =
      D.length := by
    rw [L4R3ReplaceGateAt.replaceGateAt_length, hlen2]
  have hcomp3 : ∀ y, circuitOutput
      (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (4 + 1) D)) y = MOD 3 (r + 1) 5 y := by
    intro y
    rw [L4R3ReplaceGateAt.circuitOutput_replaceGateAt _ hwf2 p hp2 p' hwl hwr
      (fun z => (hval z).trans (gate_value hwf2 hp2 z)) y, hcomp2]
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ := KnuthConstify.shorten_constify
    (MOD3_not_const _ 5 (by omega)) (MOD3_not_proj _ 5 (by omega)) hwf3 hcomp3 P val hP
    (fun q hq => by rw [hlen3]; exact hPlt q hq) (by rw [hlen3]; omega)
    (by rw [hlen3]; exact hlast) S hnd
    (fun q hq => ⟨by rw [hlen3]; exact (hS q hq).1, (hS q hq).2⟩)
  rw [hlen3] at hdlen
  exact hno (menu_merge (k := 4) (by omega) hmin.computes d hdwf
    (fun y => by rw [hdcomp, hcomp2]) (by omega))

/-- The other leaf of an input XOR on a merged input is not merged: it would
repeat the operand or read the pair of `G`. -/
theorem other_leaf_free6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {D : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) D) (hlen : D.length ≤ 12) {G q i j b : Nat}
    (hG : G < D.length) {α β γ : Bool} (hfG : (D.getD G GATE_DEFAULT).fn = .andLike α β γ)
    (hGl : (D.getD G GATE_DEFAULT).lhs = .inp 4) (hGr : (D.getD G GATE_DEFAULT).rhs = .inp 5)
    (hij : (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4))
    (hq : q < D.length) {sq : Bool} (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike sq)
    (hqr : KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) i b) : b ≠ 4 ∧ b ≠ 5 := by
  have hprof := MOD3_profile r 6 (by omega)
  have hqnd := no_duplicate_operand_of_lengthMinimal hmin hprof hq
  rw [← getD_ops hq] at hqnd
  have hbi : b ≠ i := by
    intro he
    apply hqnd
    rcases hqr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, he]
  have hqG : q ≠ G := by
    intro he
    rw [he, hfG] at hfq
    cases hfq
  have hbj : b ≠ j := by
    intro he
    rw [he] at hqr
    have hq45 : KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) 4 5 := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hqr
      · exact hqr.symm
    exact KnuthSix.six_pair_readers_false r hδ D hmin hlen (i := 4) (j := 5)
      (by omega) (by omega) (by omega) hG hq (Ne.symm hqG)
      (by rw [← getD_ops hG]; exact Or.inl ⟨hGl, hGr⟩) (by rw [← getD_ops hq]; exact hq45)
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- **A private chain through `x` and `y`** at inputs 4, 5: after the merge
`p` equals `x_b` up to a constant; replaced by a gate on `x_b` alone, it
degenerates and `q` dies, and `G` reads the merged input twice. -/
theorem chain_merge_false6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {D : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) D) (hlen : D.length ≤ 12) {G q p i j b : Nat}
    (hG : G < D.length) {α β γ : Bool} (hfG : (D.getD G GATE_DEFAULT).fn = .andLike α β γ)
    (hGl : (D.getD G GATE_DEFAULT).lhs = .inp 4) (hGr : (D.getD G GATE_DEFAULT).rhs = .inp 5)
    (hij : (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4))
    (hq : q < D.length) {sq : Bool} (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike sq)
    (hqr : KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) i b)
    (hp : p < D.length) {sp : Bool} (hfp : (D.getD p GATE_DEFAULT).fn = .xorLike sp)
    (hpq : ((D.getD p GATE_DEFAULT).lhs = .gate q ∧ (D.getD p GATE_DEFAULT).rhs = .inp j) ∨
      ((D.getD p GATE_DEFAULT).lhs = .inp j ∧ (D.getD p GATE_DEFAULT).rhs = .gate q))
    (honly : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q = true → t = p) :
    False := by
  have hwf := hmin.wf
  have hno := KnuthSix.six_no_menu r hδ hlen
  obtain ⟨hb4, hb5⟩ := other_leaf_free6 r hδ hmin hlen hG hfG hGl hGr hij hq hfq hqr
  have hqp : q < p := gate_operand_lt hwf hp (by
    rcases hpq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2)
  have hqG : q ≠ G := by
    intro he
    rw [he, hfG] at hfq
    cases hfq
  have hpG : p ≠ G := by
    intro he
    rw [he, hfG] at hfp
    cases hfp
  have hval : ∀ y : Nat → Bool, evalGate (.xorLike (xor sq sp)) (y b) false =
      (runCircuitAux y [] (mergeLast (4 + 1) D)).getD p false := by
    intro y
    have hqv : (runCircuitAux (fun t => flipAt 4 y (mergeMap (4 + 1) t)) [] D).getD q false =
        xor (xor (flipAt 4 y (mergeMap (4 + 1) i)) (flipAt 4 y (mergeMap (4 + 1) b))) sq :=
      xor_value hwf hq hfq hqr _
    have hi' : flipAt 4 y (mergeMap (4 + 1) i) = !y 4 := merged_inp6 y (by
      rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1)
    have hj' : flipAt 4 y (mergeMap (4 + 1) j) = !y 4 := merged_inp6 y (by
      rcases hij with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2)
    have hb' : flipAt 4 y (mergeMap (4 + 1) b) = y b := merged_other6 y hb4 hb5
    rw [run_mergeLast 4 y D, gate_value hwf hp, hfp]
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [getWire] <;>
      rw [hqv, hi', hj', hb'] <;> cases y 4 <;> cases y b <;> cases sq <;> cases sp <;> rfl
  let p' : GateDef := { fn := .xorLike (xor sq sp), lhs := .inp b, rhs := .const false }
  have hp3 : p < (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (4 + 1) D)).length := by
    rw [L4R3ReplaceGateAt.replaceGateAt_length, mergeLast_length]
    exact hp
  have hPdead := merged_dead6 (D := D) p' (fun k h => by cases h) (fun k h => by cases h) [q]
    (fun _ => false) (fun q0 hq0 t ht hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
      rw [hq0] at hr
      exact honly t ht hr)
  refine merge_finish6 r hmin hno hp p' trivial trivial hval [q] (fun _ => false) hPdead
    (fun q0 hq0 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
      omega)
    (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) [p, G]
    (by simp; omega) (fun q0 hq0 => ?_) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
  rcases hq0 with hq0 | hq0 <;> rw [hq0]
  · refine ⟨hp, KnuthConstify.constify_degen_const _ ?_ hp3
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) ?_⟩
    · exact L4R3ReplaceGateAt.WF_replaceGateAt _ (WFFrom_mergeLast (4 + 1) D hwf) p p' trivial
        trivial
    · right
      refine ⟨false, ?_⟩
      rw [← getD_eq_get_of_lt _ p hp3, replaceGateAt_getD _ p p' p (by simpa using hp),
        ite_eq_left rfl]
  · exact ⟨hG, merged_G_degen6 hwf hG hGl hGr hpG p' trivial trivial [q] _
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)⟩

/-- **A private pair through `x` and `y`** at inputs 4, 5: after the merge `p`
equals `x_a ⊕ x_b` up to a constant; replaced by one gate on these inputs, it
kills `q, q'`, and `G` reads the merged input twice. -/
theorem pair_merge_false6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {D : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) D) (hlen : D.length ≤ 12) {G q q' p i j a b : Nat}
    (hG : G < D.length) {α β γ : Bool} (hfG : (D.getD G GATE_DEFAULT).fn = .andLike α β γ)
    (hGl : (D.getD G GATE_DEFAULT).lhs = .inp 4) (hGr : (D.getD G GATE_DEFAULT).rhs = .inp 5)
    (hij : (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4))
    (hq : q < D.length) {sq : Bool} (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike sq)
    (hqr : KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) i a)
    (hq' : q' < D.length) {sq' : Bool} (hfq' : (D.getD q' GATE_DEFAULT).fn = .xorLike sq')
    (hq'r : KnuthMixedReaders.ReadsPair (D.getD q' GATE_DEFAULT) j b)
    (hp : p < D.length) {sp : Bool} (hfp : (D.getD p GATE_DEFAULT).fn = .xorLike sp)
    (hpl : (D.getD p GATE_DEFAULT).lhs = .gate q) (hpr : (D.getD p GATE_DEFAULT).rhs = .gate q')
    (honly : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q = true → t = p)
    (honly' : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q' = true → t = p) :
    False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
  have hno := KnuthSix.six_no_menu r hδ hlen
  obtain ⟨ha4, ha5⟩ := other_leaf_free6 r hδ hmin hlen hG hfG hGl hGr hij hq hfq hqr
  obtain ⟨hb4, hb5⟩ := other_leaf_free6 r hδ hmin hlen hG hfG hGl hGr
    (by rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩) hq' hfq' hq'r
  have hpnd := no_duplicate_operand_of_lengthMinimal hmin hprof hp
  rw [← getD_ops hp] at hpnd
  have hqq' : q ≠ q' := fun he => hpnd (by rw [hpl, hpr, he])
  have hqp : q < p := gate_operand_lt hwf hp (Or.inl hpl)
  have hq'p : q' < p := gate_operand_lt hwf hp (Or.inr hpr)
  have hqG : q ≠ G := by
    intro he
    rw [he, hfG] at hfq
    cases hfq
  have hq'G : q' ≠ G := by
    intro he
    rw [he, hfG] at hfq'
    cases hfq'
  have hpG : p ≠ G := by
    intro he
    rw [he, hfG] at hfp
    cases hfp
  have hval : ∀ y : Nat → Bool, evalGate (.xorLike (xor (xor sq sq') sp)) (y a) (y b) =
      (runCircuitAux y [] (mergeLast (4 + 1) D)).getD p false := by
    intro y
    have hqv : (runCircuitAux (fun t => flipAt 4 y (mergeMap (4 + 1) t)) [] D).getD q false =
        xor (xor (flipAt 4 y (mergeMap (4 + 1) i)) (flipAt 4 y (mergeMap (4 + 1) a))) sq :=
      xor_value hwf hq hfq hqr _
    have hq'v : (runCircuitAux (fun t => flipAt 4 y (mergeMap (4 + 1) t)) [] D).getD q' false =
        xor (xor (flipAt 4 y (mergeMap (4 + 1) j)) (flipAt 4 y (mergeMap (4 + 1) b))) sq' :=
      xor_value hwf hq' hfq' hq'r _
    have hi' : flipAt 4 y (mergeMap (4 + 1) i) = !y 4 := merged_inp6 y (by
      rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1)
    have hj' : flipAt 4 y (mergeMap (4 + 1) j) = !y 4 := merged_inp6 y (by
      rcases hij with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2)
    have ha' : flipAt 4 y (mergeMap (4 + 1) a) = y a := merged_other6 y ha4 ha5
    have hb' : flipAt 4 y (mergeMap (4 + 1) b) = y b := merged_other6 y hb4 hb5
    rw [run_mergeLast 4 y D, gate_value hwf hp, hfp, hpl, hpr]
    simp only [getWire]
    rw [hqv, hq'v, hi', hj', ha', hb']
    cases y 4 <;> cases y a <;> cases y b <;> cases sq <;> cases sq' <;> cases sp <;> rfl
  let p' : GateDef := { fn := .xorLike (xor (xor sq sq') sp), lhs := .inp a, rhs := .inp b }
  have hPdead := merged_dead6 (D := D) p' (fun k h => by cases h) (fun k h => by cases h)
    [q, q'] (fun _ => false) (fun q0 hq0 t ht hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
      rcases hq0 with hq0 | hq0 <;> rw [hq0] at hr
      · exact honly t ht hr
      · exact honly' t ht hr)
  refine merge_finish6 r hmin hno hp p' trivial trivial hval [q, q'] (fun _ => false) hPdead
    (fun q0 hq0 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
      omega)
    (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) [G]
    (by simp; omega) (fun q0 hq0 => ?_) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
  rw [hq0]
  exact ⟨hG, merged_G_degen6 hwf hG hGl hGr hpG p' trivial trivial [q, q'] _
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)⟩

theorem refsGateB_of_inputs {gd : GateDef} {a b : Nat}
    (h : KnuthMixedReaders.ReadsPair gd a b) (k : Nat) : refsGateB gd k = false := by
  cases hr : refsGateB gd k
  · rfl
  · exfalso
    rcases reads_of_refsGateB hr with h1 | h1 <;> rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
    · rw [h1] at h3; cases h3
    · rw [h1] at h3; cases h3

theorem refsInpB_of_pair {gd : GateDef} {a b i : Nat}
    (h : KnuthMixedReaders.ReadsPair gd a b) (ha : a ≠ i) (hb : b ≠ i) :
    refsInpB gd i = false := by
  unfold refsInpB
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp [ha, hb]

/-- **F2 at the mixed fixation, pair**: a private pair of input XORs has
input 5 among its leaves. -/
theorem mixed_pair_at5 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    (hdeg : inpOutDeg C 5 = 2) {sv mv : Nat} (hsv : sv < C.length) (hmv : mv < C.length)
    {s : Bool} (hfs : (C.getD sv GATE_DEFAULT).fn = .xorLike s)
    (hrs : refsInpB (C.getD sv GATE_DEFAULT) 5 = true) {a0 b0 c0 : Bool}
    (hfm : (C.getD mv GATE_DEFAULT).fn = .andLike a0 b0 c0)
    (hrm : refsInpB (C.getD mv GATE_DEFAULT) 5 = true)
    {p q q' a b c e : Nat} (hpr : PairAt C p q q')
    (hqr : KnuthMixedReaders.ReadsPair (C.getD q GATE_DEFAULT) a b)
    (hq'r : KnuthMixedReaders.ReadsPair (C.getD q' GATE_DEFAULT) c e) :
    a = 5 ∨ b = 5 ∨ c = 5 ∨ e = 5 := by
  obtain ⟨tv, bb, d, π, _, htr, hR⟩ :=
    KnuthSixMixed.mixedRem_exists6 r hδ hmin hlen hdeg hsv hmv hfs hrs hfm hrm
  apply Classical.byContradiction
  intro hne
  have ha : a ≠ 5 := fun h => hne (Or.inl h)
  have hb : b ≠ 5 := fun h => hne (Or.inr (Or.inl h))
  have hc : c ≠ 5 := fun h => hne (Or.inr (Or.inr (Or.inl h)))
  have he : e ≠ 5 := fun h => hne (Or.inr (Or.inr (Or.inr h)))
  obtain ⟨_, ⟨sp, hfp⟩, hl, hr, ⟨sq, hfq⟩, ⟨sq', hfq'⟩, _, _⟩ := id hpr
  have hq5 := refsInpB_of_pair hqr ha hb
  have hq'5 := refsInpB_of_pair hq'r hc he
  have hp5 : refsInpB (C.getD p GATE_DEFAULT) 5 = false := by
    unfold refsInpB
    rw [hl, hr]
    simp
  have hqm : q ≠ mv := fun h => by rw [h, hfm] at hfq; cases hfq
  have hq'm : q' ≠ mv := fun h => by rw [h, hfm] at hfq'; cases hfq'
  have hpm : p ≠ mv := fun h => by rw [h, hfm] at hfp; cases hfp
  have hqs : q ≠ sv := fun h => by rw [h, hrs] at hq5; cases hq5
  have hq's : q' ≠ sv := fun h => by rw [h, hrs] at hq'5; cases hq'5
  have hps : p ≠ sv := fun h => by rw [h, hrs] at hp5; cases hp5
  have hqt : q ≠ tv := fun h => by
    rw [← h, refsGateB_of_inputs hqr] at htr
    cases htr
  have hq't : q' ≠ tv := fun h => by
    rw [← h, refsGateB_of_inputs hq'r] at htr
    cases htr
  have hpt : p ≠ tv := by
    intro h
    rw [← h] at htr
    rcases reads_of_refsGateB htr with h1 | h1
    · rw [hl] at h1
      injection h1 with h1
      exact hqm h1
    · rw [hr] at h1
      injection h1 with h1
      exact hq'm h1
  have hnot : ∀ t, t ≠ sv → t ≠ mv → t ≠ tv → t ∉ [sv, mv, tv] := by
    intro t h1 h2 h3
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h1, h2, h3⟩
  exact hR.no_pair hpr hqr hq'r (hnot p hps hpm hpt) (hnot q hqs hqm hqt) (hnot q' hq's hq'm hq't)
    ha hb hc he

/-- **The mixed input is a leaf** of every private pair of input XORs
(`mixed_pair_at5` after moving `v` onto input 5). -/
theorem mixed_pair6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {v : Nat} (hv : v < 6) (hdeg : inpOutDeg C v = 2) {sv mv : Nat} (hsv : sv < C.length)
    (hmv : mv < C.length) {s : Bool} (hfs : (C.getD sv GATE_DEFAULT).fn = .xorLike s)
    (hrs : refsInpB (C.getD sv GATE_DEFAULT) v = true) {a0 b0 c0 : Bool}
    (hfm : (C.getD mv GATE_DEFAULT).fn = .andLike a0 b0 c0)
    (hrm : refsInpB (C.getD mv GATE_DEFAULT) v = true)
    {p q q' a b c e : Nat} (hpr : PairAt C p q q')
    (hqr : KnuthMixedReaders.ReadsPair (C.getD q GATE_DEFAULT) a b)
    (hq'r : KnuthMixedReaders.ReadsPair (C.getD q' GATE_DEFAULT) c e) :
    a = v ∨ b = v ∨ c = v ∨ e = v := by
  have hwf := hmin.wf
  let σ := swapIdx v 5
  have hlen' : (relabel σ C).length = C.length := relabel_length σ C
  have dmin : LengthMinimalFor (MOD 3 r 6) (relabel σ C) :=
    lengthMinimalFor_of_same_length hmin (WFFrom_relabel σ 0 C hwf)
      (computes_swap r 6 v 5 hv (by omega) C hmin.computes) (relabel_length σ C)
  have hinp : ∀ t, t < C.length →
      refsInpB ((relabel σ C).getD t GATE_DEFAULT) 5 = refsInpB (C.getD t GATE_DEFAULT) v :=
    fun t ht => by rw [relabel_getD σ ht, KnuthMixedGeneral.refsInpB_relabel_swap_to]
  obtain ⟨hp, _, hl, hr, _, _, _, _⟩ := id hpr
  have hq : q < C.length := by
    have := gate_operand_lt hwf hp (Or.inl hl)
    omega
  have hq' : q' < C.length := by
    have := gate_operand_lt hwf hp (Or.inr hr)
    omega
  have hqr' : KnuthMixedReaders.ReadsPair ((relabel σ C).getD q GATE_DEFAULT) (σ a) (σ b) := by
    rw [relabel_getD σ hq]
    exact hqr.relabel σ
  have hq'r' : KnuthMixedReaders.ReadsPair ((relabel σ C).getD q' GATE_DEFAULT) (σ c) (σ e) := by
    rw [relabel_getD σ hq']
    exact hq'r.relabel σ
  have h := mixed_pair_at5 r hδ dmin (by rw [hlen']; exact hlen)
    (by rw [inpOutDeg_swap]; exact hdeg) (by rw [hlen']; exact hsv)
    (by rw [hlen']; exact hmv) (by rw [relabel_getD σ hsv]; exact hfs)
    (by rw [hinp sv hsv]; exact hrs) (by rw [relabel_getD σ hmv]; exact hfm)
    (by rw [hinp mv hmv]; exact hrm) (pairAt_relabel σ hwf hpr) hqr' hq'r'
  have hσ : ∀ t, σ t = 5 → t = v := fun t ht => (swapIdx_eq_right v 5 t).mp ht
  rcases h with h | h | h | h
  · exact Or.inl (hσ a h)
  · exact Or.inr (Or.inl (hσ b h))
  · exact Or.inr (Or.inr (Or.inl (hσ c h)))
  · exact Or.inr (Or.inr (Or.inr (hσ e h)))

namespace InputAnd6
variable {C : Circuit} {G x y Sx Sy T : Nat}

/-- Move `x, y` onto inputs 4, 5. -/
theorem relabel_xy6 (r : Nat) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (h : InputAnd6 C G x y Sx Sy T) :
    ∃ (σ : Nat → Nat) (D : Circuit), LengthMinimalFor (MOD 3 r 6) D ∧ D.length = C.length ∧
      σ x = 4 ∧ σ y = 5 ∧
      ∀ p, p < C.length → D.getD p GATE_DEFAULT = relabelGate σ (C.getD p GATE_DEFAULT) := by
  obtain ⟨σ, D, dmin, dlen, _, hσx, hσy, dget⟩ :=
    KnuthMixedReaders.exists_pair_last (k := 4) hmin (by have := h.hx; omega : x < 4 + 2)
      (by have := h.hy; omega : y < 4 + 2) h.hxy
  refine ⟨σ, D, dmin, dlen, hσx, hσy, fun p hp => ?_⟩
  rw [getD_eq_get_of_lt D p (by omega), getD_eq_get_of_lt C p hp, dget p hp (by omega)]

theorem relabel_G6 {D : Circuit} {σ : Nat → Nat} (h : InputAnd6 C G x y Sx Sy T)
    (hσx : σ x = 4) (hσy : σ y = 5)
    (hget : ∀ p, p < C.length → D.getD p GATE_DEFAULT = relabelGate σ (C.getD p GATE_DEFAULT)) :
    (D.getD G GATE_DEFAULT).lhs = .inp 4 ∧ (D.getD G GATE_DEFAULT).rhs = .inp 5 := by
  rw [hget G h.hG]
  constructor
  · show relabelWire σ (C.getD G GATE_DEFAULT).lhs = _
    rw [h.lhsG]
    exact congrArg Wire.inp hσx
  · show relabelWire σ (C.getD G GATE_DEFAULT).rhs = _
    rw [h.rhsG]
    exact congrArg Wire.inp hσy

/-- **No private chain** (§6). By the mixed fixations at `x` and at `y` its
leaves contain both; the lower XOR reading both is a second reader of the pair
of `G`, otherwise the merge `x = y` applies (`chain_merge_false6`). -/
theorem no_chain6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : InputAnd6 C G x y Sx Sy T) :
    ∀ q p a b c, ¬ ChainAt C q p a b c := by
  intro q p a b c hch
  obtain ⟨sx, hfSx⟩ := h.xorSx
  obtain ⟨sy, hfSy⟩ := h.xorSy
  obtain ⟨α, β, γ, hfG⟩ := h.andG
  have hx3 := KnuthSixMixed.mixed_chain6 r hδ hmin hlen h.hx h.degx h.hSx h.hG hfSx
    (refsInpB_of_reads h.readSx) hfG (refsInpB_of_reads (Or.inl h.lhsG)) hch
  have hy3 := KnuthSixMixed.mixed_chain6 r hδ hmin hlen h.hy h.degy h.hSy h.hG hfSy
    (refsInpB_of_reads h.readSy) hfG (refsInpB_of_reads (Or.inr h.rhsG)) hch
  obtain ⟨hq, hp, ⟨sq, hfq⟩, hlq, hrq, ⟨sp, hfp⟩, hpq, honly⟩ := id hch
  have hqG : q ≠ G := fun he => by
    rw [he, hfG] at hfq
    cases hfq
  have hxy := h.hxy
  obtain ⟨σ, D, dmin, dlen, hσx, hσy, hget⟩ := h.relabel_xy6 r hmin
  obtain ⟨hGlD, hGrD⟩ := h.relabel_G6 hσx hσy hget
  have hfGD : (D.getD G GATE_DEFAULT).fn = .andLike α β γ := by rw [hget G h.hG]; exact hfG
  have hfqD : (D.getD q GATE_DEFAULT).fn = .xorLike sq := by rw [hget q hq]; exact hfq
  have hfpD : (D.getD p GATE_DEFAULT).fn = .xorLike sp := by rw [hget p hp]; exact hfp
  have hqrD : KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) (σ a) (σ b) :=
    readsPair_of_gates hget hq (Or.inl ⟨hlq, hrq⟩)
  have hpqD : ((D.getD p GATE_DEFAULT).lhs = .gate q ∧
      (D.getD p GATE_DEFAULT).rhs = .inp (σ c)) ∨
      ((D.getD p GATE_DEFAULT).lhs = .inp (σ c) ∧ (D.getD p GATE_DEFAULT).rhs = .gate q) := by
    rw [hget p hp]
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨?_, ?_⟩
      · show relabelWire σ _ = _
        rw [h1]
        rfl
      · show relabelWire σ _ = _
        rw [h2]
        rfl
    · refine Or.inr ⟨?_, ?_⟩
      · show relabelWire σ _ = _
        rw [h1]
        rfl
      · show relabelWire σ _ = _
        rw [h2]
        rfl
  have honlyD : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q = true → t = p := by
    intro t ht hr
    rw [hget t (by omega), refsGateB_relabelGate] at hr
    exact honly t (by omega) hr
  have merge : ∀ i j b', (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) →
      KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) i b' → σ c = j → False := by
    intro i j b' hij hqr hcj
    rw [hcj] at hpqD
    exact chain_merge_false6 r hδ dmin (by omega) (by have := h.hG; omega) hfGD hGlD hGrD hij
      (by omega) hfqD hqr (by omega) hfpD hpqD honlyD
  have same : (a = x ∧ b = y) ∨ (a = y ∧ b = x) → False := by
    intro hab
    refine KnuthSix.six_pair_readers_false r hδ C hmin hlen h.hx h.hy hxy h.hG hq
      (Ne.symm hqG) (by rw [← getD_ops h.hG]; exact Or.inl ⟨h.lhsG, h.rhsG⟩) ?_
    rw [← getD_ops hq]
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨by rw [hlq, ha], by rw [hrq, hb]⟩
    · exact Or.inr ⟨by rw [hlq, ha], by rw [hrq, hb]⟩
  by_cases hcx : c = x
  · have hcj : σ c = 4 := by rw [hcx, hσx]
    rcases hy3 with hay | hby | hcy
    · have hqr := hqrD
      rw [hay, hσy] at hqr
      exact merge 5 4 (σ b) (Or.inr ⟨rfl, rfl⟩) hqr hcj
    · have hqr := hqrD
      rw [hby, hσy] at hqr
      exact merge 5 4 (σ a) (Or.inr ⟨rfl, rfl⟩) hqr.symm hcj
    · exact hxy (hcx.symm.trans hcy)
  · by_cases hcy : c = y
    · have hcj : σ c = 5 := by rw [hcy, hσy]
      rcases hx3 with hax | hbx | hcx'
      · have hqr := hqrD
        rw [hax, hσx] at hqr
        exact merge 4 5 (σ b) (Or.inl ⟨rfl, rfl⟩) hqr hcj
      · have hqr := hqrD
        rw [hbx, hσx] at hqr
        exact merge 4 5 (σ a) (Or.inl ⟨rfl, rfl⟩) hqr.symm hcj
      · exact hcx hcx'
    · rcases hx3 with hax | hbx | hcx'
      · rcases hy3 with hay | hby | hcy'
        · exact hxy (hax.symm.trans hay)
        · exact same (Or.inl ⟨hax, hby⟩)
        · exact hcy hcy'
      · rcases hy3 with hay | hby | hcy'
        · exact same (Or.inr ⟨hay, hbx⟩)
        · exact hxy (hbx.symm.trans hby)
        · exact hcy hcy'
      · exact hcx hcx'

/-- An input XOR reading `x` is `Sx`. -/
theorem xor_reads_x (h : InputAnd6 C G x y Sx Sy T) {q : Nat} (hq : q < C.length)
    {s : Bool} (hfq : (C.getD q GATE_DEFAULT).fn = .xorLike s)
    (hqx : refsInpB (C.getD q GATE_DEFAULT) x = true) : q = Sx := by
  rcases h.readers_x q hq hqx with he | he
  · obtain ⟨a, b, cc, hf⟩ := h.andG
    rw [he, hf] at hfq
    cases hfq
  · exact he

theorem xor_reads_y (h : InputAnd6 C G x y Sx Sy T) {q : Nat} (hq : q < C.length)
    {s : Bool} (hfq : (C.getD q GATE_DEFAULT).fn = .xorLike s)
    (hqy : refsInpB (C.getD q GATE_DEFAULT) y = true) : q = Sy := by
  rcases h.readers_y q hq hqy with he | he
  · obtain ⟨a, b, cc, hf⟩ := h.andG
    rw [he, hf] at hfq
    cases hfq
  · exact he

/-- **No private pair of input XORs** (§6). By the mixed fixations its two XOR
gates are `Sx, Sy`; the merge `x = y` applies (`pair_merge_false6`). -/
theorem no_pair6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : InputAnd6 C G x y Sx Sy T) :
    ∀ p q q' a b c d, PairAt C p q q' →
      KnuthMixedReaders.ReadsPair (C.getD q GATE_DEFAULT) a b →
      KnuthMixedReaders.ReadsPair (C.getD q' GATE_DEFAULT) c d → False := by
  intro p q q' a b c d hpr hqr hq'r
  obtain ⟨sx, hfSx⟩ := h.xorSx
  obtain ⟨sy, hfSy⟩ := h.xorSy
  obtain ⟨α, β, γ, hfG⟩ := h.andG
  obtain ⟨hp, ⟨sp, hfp⟩, hl, hr, ⟨sq, hfq⟩, ⟨sq', hfq'⟩, honly, honly'⟩ := id hpr
  have hwf := hmin.wf
  have hq : q < C.length := by
    have := gate_operand_lt hwf hp (Or.inl hl)
    omega
  have hq' : q' < C.length := by
    have := gate_operand_lt hwf hp (Or.inr hr)
    omega
  have hx4 := mixed_pair6 r hδ hmin hlen h.hx h.degx h.hSx h.hG hfSx
    (refsInpB_of_reads h.readSx) hfG (refsInpB_of_reads (Or.inl h.lhsG)) hpr hqr hq'r
  have hy4 := mixed_pair6 r hδ hmin hlen h.hy h.degy h.hSy h.hG hfSy
    (refsInpB_of_reads h.readSy) hfG (refsInpB_of_reads (Or.inr h.rhsG)) hpr hqr hq'r
  have hx2 : q = Sx ∨ q' = Sx := by
    rcases hx4 with e | e | e | e
    · exact Or.inl (h.xor_reads_x hq hfq (refsInpB_of_reads (by rw [← e]; exact hqr.reads_left)))
    · exact Or.inl (h.xor_reads_x hq hfq (refsInpB_of_reads (by rw [← e]; exact hqr.symm.reads_left)))
    · exact Or.inr (h.xor_reads_x hq' hfq' (refsInpB_of_reads (by rw [← e]; exact hq'r.reads_left)))
    · exact Or.inr (h.xor_reads_x hq' hfq'
        (refsInpB_of_reads (by rw [← e]; exact hq'r.symm.reads_left)))
  have hy2 : q = Sy ∨ q' = Sy := by
    rcases hy4 with e | e | e | e
    · exact Or.inl (h.xor_reads_y hq hfq (refsInpB_of_reads (by rw [← e]; exact hqr.reads_left)))
    · exact Or.inl (h.xor_reads_y hq hfq (refsInpB_of_reads (by rw [← e]; exact hqr.symm.reads_left)))
    · exact Or.inr (h.xor_reads_y hq' hfq' (refsInpB_of_reads (by rw [← e]; exact hq'r.reads_left)))
    · exact Or.inr (h.xor_reads_y hq' hfq'
        (refsInpB_of_reads (by rw [← e]; exact hq'r.symm.reads_left)))
  obtain ⟨σ, D, dmin, dlen, hσx, hσy, hget⟩ := h.relabel_xy6 r hmin
  obtain ⟨hGlD, hGrD⟩ := h.relabel_G6 hσx hσy hget
  have hfGD : (D.getD G GATE_DEFAULT).fn = .andLike α β γ := by rw [hget G h.hG]; exact hfG
  have hfqD : (D.getD q GATE_DEFAULT).fn = .xorLike sq := by rw [hget q hq]; exact hfq
  have hfq'D : (D.getD q' GATE_DEFAULT).fn = .xorLike sq' := by rw [hget q' hq']; exact hfq'
  have hfpD : (D.getD p GATE_DEFAULT).fn = .xorLike sp := by rw [hget p hp]; exact hfp
  have hlD : (D.getD p GATE_DEFAULT).lhs = .gate q := by
    rw [hget p hp]
    show relabelWire σ _ = _
    rw [hl]
    rfl
  have hrD : (D.getD p GATE_DEFAULT).rhs = .gate q' := by
    rw [hget p hp]
    show relabelWire σ _ = _
    rw [hr]
    rfl
  have honlyD : ∀ k, k = q ∨ k = q' → ∀ t, t < D.length →
      refsGateB (D.getD t GATE_DEFAULT) k = true → t = p := by
    intro k hk t ht hrt
    rw [hget t (by omega), refsGateB_relabelGate] at hrt
    rcases hk with rfl | rfl
    · exact honly t (by omega) hrt
    · exact honly' t (by omega) hrt
  have core : ∀ i j a' b', (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) →
      KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) i a' →
      KnuthMixedReaders.ReadsPair (D.getD q' GATE_DEFAULT) j b' → False :=
    fun i j a' b' hij hqr' hq'r' => pair_merge_false6 r hδ dmin (by omega)
      (by have := h.hG; omega) hfGD hGlD hGrD hij (by omega) hfqD hqr' (by omega) hfq'D hq'r'
      (by omega) hfpD hlD hrD (honlyD q (Or.inl rfl)) (honlyD q' (Or.inr rfl))
  have leaf : ∀ (k : Nat) (u v w : Nat), KnuthMixedReaders.ReadsPair (C.getD k GATE_DEFAULT) u v →
      k < C.length → ((C.getD k GATE_DEFAULT).lhs = .inp w ∨
        (C.getD k GATE_DEFAULT).rhs = .inp w) →
      ∃ b', KnuthMixedReaders.ReadsPair (D.getD k GATE_DEFAULT) (σ w) b' := by
    intro k u v w hk hkl hw
    have hmem := reads_mem_pair hk hw
    exact ReadsPair.of_mem (readsPair_of_gates hget hkl hk) (by
      rcases hmem with h1 | h1
      · exact Or.inl (by rw [h1])
      · exact Or.inr (by rw [h1]))
  rcases hx2 with hqx | hq'x <;> rcases hy2 with hqy | hq'y
  · exact h.hSxy (hqx.symm.trans hqy)
  · obtain ⟨a', ha'⟩ := leaf q a b x hqr hq (by rw [hqx]; exact h.readSx)
    obtain ⟨b', hb'⟩ := leaf q' c d y hq'r hq' (by rw [hq'y]; exact h.readSy)
    rw [hσx] at ha'
    rw [hσy] at hb'
    exact core 4 5 a' b' (Or.inl ⟨rfl, rfl⟩) ha' hb'
  · obtain ⟨a', ha'⟩ := leaf q a b y hqr hq (by rw [hqy]; exact h.readSy)
    obtain ⟨b', hb'⟩ := leaf q' c d x hq'r hq' (by rw [hq'x]; exact h.readSx)
    rw [hσy] at ha'
    rw [hσx] at hb'
    exact core 5 4 a' b' (Or.inr ⟨rfl, rfl⟩) ha' hb'
  · exact h.hSxy (hq'x.symm.trans hq'y)

/-- The blocking bits of `T` at `G` and at `Q`, and the value of `T`. -/
theorem T_bits6 (hwf : WFFrom 0 C) (h : InputAnd6 C G x y Sx Sy T) {Q : Nat} {αT βT γT : Bool}
    (hfT : (C.getD T GATE_DEFAULT).fn = .andLike αT βT γT)
    (hops : ((C.getD T GATE_DEFAULT).lhs = .gate Q ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) ∨
      ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .gate Q)) :
    ∃ bG bQ : Bool, (((C.getD T GATE_DEFAULT).lhs = .gate G ∧ bG = αT) ∨
      ((C.getD T GATE_DEFAULT).rhs = .gate G ∧ bG = βT)) ∧
      (((C.getD T GATE_DEFAULT).lhs = .gate Q ∧ bQ = αT) ∨
        ((C.getD T GATE_DEFAULT).rhs = .gate Q ∧ bQ = βT)) ∧
      ∀ v : Nat → Bool, (runCircuitAux v [] C).getD T false =
        xor ((xor ((runCircuitAux v [] C).getD G false) bG) &&
          (xor ((runCircuitAux v [] C).getD Q false) bQ)) γT := by
  have hT := h.hT
  rcases hops with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨βT, αT, Or.inr ⟨h2, rfl⟩, Or.inl ⟨h1, rfl⟩, fun v => ?_⟩
    rw [gate_value hwf hT v, hfT, h1, h2]
    simp only [getWire, evalGate]
    rw [Bool.and_comm]
  · refine ⟨αT, βT, Or.inl ⟨h1, rfl⟩, Or.inr ⟨h2, rfl⟩, fun v => ?_⟩
    rw [gate_value hwf hT v, hfT, h1, h2]
    simp only [getWire, evalGate]

/-- **§6.1, one shared input.** `Q` reads the input `w` of `G` and an outside
input `z`. With the other input of `G` and `z` fixed so that `G` blocks `T`
exactly when `Q` does not, `T` is constant in `x_w`; all paths from `w` pass
`G` or `Q` into `T`, but `MOD₃` depends on `x_w`. -/
theorem cut_false6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : InputAnd6 C G x y Sx Sy T) {Q : Nat} (hQ : Q < C.length)
    {sQ : Bool} (hfQ : (C.getD Q GATE_DEFAULT).fn = .xorLike sQ) {w w' z : Nat}
    (hw : (w = x ∧ w' = y) ∨ (w = y ∧ w' = x))
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) w z) (hz : z < 6)
    (hzx : z ≠ x) (hzy : z ≠ y)
    (honlyQ : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = T)
    {αT βT γT : Bool} (hfT : (C.getD T GATE_DEFAULT).fn = .andLike αT βT γT)
    (hops : ((C.getD T GATE_DEFAULT).lhs = .gate Q ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) ∨
      ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .gate Q)) :
    False := by
  have hwf := hmin.wf
  have hno := KnuthSix.six_no_menu r hδ hlen
  obtain ⟨α, β, γ, hfG⟩ := h.andG
  have hT := h.hT
  have hQG : Q ≠ G := fun he => by
    rw [he, hfG] at hfQ
    cases hfQ
  have hxy := h.hxy
  have hw6 : w < 6 := by
    rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    · exact h.hx
    · exact h.hy
  have hw'6 : w' < 6 := by
    rcases hw with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
    · exact h.hy
    · exact h.hx
  have hww' : w ≠ w' := by
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hxy
    · exact Ne.symm hxy
  have hwz : w ≠ z := by
    rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    · exact Ne.symm hzx
    · exact Ne.symm hzy
  have hw'z : w' ≠ z := by
    rcases hw with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
    · exact Ne.symm hzy
    · exact Ne.symm hzx
  have hdegw : inpOutDeg C w = 2 := by
    rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    · exact h.degx
    · exact h.degy
  have hGw : refsInpB (C.getD G GATE_DEFAULT) w = true := by
    apply refsInpB_of_reads
    rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    · exact Or.inl h.lhsG
    · exact Or.inr h.rhsG
  obtain ⟨bG, bQ, hbG, hbQ, hTv⟩ := h.T_bits6 hwf hfT hops
  have hbGγ : bG = !γ := by
    have hne : bG ≠ γ := by
      intro he
      apply hno
      refine KnuthMixedReaders.blocked_cascade_witness_at (m := 5) (by omega) hmin x
        (by have := h.hx; omega) (by have := h.degx; omega) G h.hG α β γ α
        (by rw [← getD_ops h.hG]; exact hfG)
        (by rw [← getD_ops h.hG]; exact Or.inl ⟨h.lhsG, rfl⟩)
        T hT αT βT γT (by rw [← getD_ops hT]; exact hfT) ?_
      rw [← getD_ops hT]
      rcases hbG with ⟨h1, hb⟩ | ⟨h1, hb⟩
      · exact Or.inl ⟨h1, he.symm.trans hb⟩
      · exact Or.inr ⟨h1, he.symm.trans hb⟩
    revert hne
    cases bG <;> cases γ <;> simp
  have hbQs : bQ = !sQ := by
    have hne : bQ ≠ sQ := by
      intro he
      refine KnuthMixedReaders.input_xor_reader_not_blocked (k := 4) (by omega) hmin hno
        (i := w) (j := z) (by omega) (by omega) hwz hQ sQ (by rw [← getD_ops hQ]; exact hfQ)
        (by rw [← getD_ops hQ]; exact hQr) T hT αT βT γT (by rw [← getD_ops hT]; exact hfT) ?_
      rw [← getD_ops hT]
      rcases hbQ with ⟨h1, hb⟩ | ⟨h1, hb⟩
      · exact Or.inl ⟨h1, he.symm.trans hb⟩
      · exact Or.inr ⟨h1, he.symm.trans hb⟩
    revert hne
    cases bQ <;> cases sQ <;> simp
  obtain ⟨bw, nw', hGv⟩ : ∃ bw nw' : Bool, ∀ v : Nat → Bool, v w' = nw' →
      (runCircuitAux v [] C).getD G false = xor (xor (v w) bw) γ := by
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨α, !β, fun v hv => ?_⟩
      rw [h2] at hv
      rw [gate_value hwf h.hG v, hfG, h.lhsG, h.rhsG, h1]
      simp only [getWire, evalGate]
      rw [hv]
      cases v x <;> cases α <;> cases β <;> cases γ <;> rfl
    · refine ⟨β, !α, fun v hv => ?_⟩
      rw [h2] at hv
      rw [gate_value hwf h.hG v, hfG, h.lhsG, h.rhsG, h1]
      simp only [getWire, evalGate]
      rw [hv]
      cases v y <;> cases α <;> cases β <;> cases γ <;> rfl
  have hTc : ∀ v : Nat → Bool, v w' = nw' → v z = !bw →
      (runCircuitAux v [] C).getD T false = γT := by
    intro v hv hvz
    rw [hTv v, hGv v hv, xor_value hwf hQ hfQ hQr v, hvz, hbGγ, hbQs]
    cases v w <;> cases bw <;> cases γ <;> cases sQ <;> cases γT <;> rfl
  obtain ⟨x0, hx0w', hx0z, hmod⟩ := KnuthSix.MOD6_true_two_fixed r hw'6 hz hw'z nw' (!bw)
  have hx1 : ∀ t, t ≠ w → x0 t = upd x0 w (!x0 w) t := fun t ht => by simp [upd, ht]
  have hcut := output_eq_of_cut C hwf (fun q => q = G ∨ q = Q) (i := w) (k := T)
    (fun q hq hread => Or.inl (readers_of_deg_two hdegw h.hG hQ (Ne.symm hQG) hGw
      (refsInpB_of_reads hQr.reads_left) q hq (refsInpB_of_reads hread)))
    (fun q s hq hs hread => by
      right
      have hr : refsGateB (C.getD q GATE_DEFAULT) s = true := by
        rcases hread with h1 | h1
        · exact KnuthCritical.refsGateB_of_lhs h1
        · exact KnuthCritical.refsGateB_of_rhs h1
      rcases hs with hs | hs <;> rw [hs] at hr
      · exact h.onlyT q hq hr
      · exact honlyQ q hq hr)
    (by omega) (by
      have hGT := h.G_lt_T hwf
      have hQT : Q < T := gate_operand_lt hwf hT (by
        rcases hops with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2)
      show ¬ (C.length - 1 = G ∨ C.length - 1 = Q)
      omega) x0
    (upd x0 w (!x0 w)) hx1 (by
      show (runCircuitAux x0 [] C).getD T false =
        (runCircuitAux (upd x0 w (!x0 w)) [] C).getD T false
      rw [hTc x0 hx0w' hx0z, hTc _ (by rw [← hx1 w' (Ne.symm hww')]; exact hx0w')
        (by rw [← hx1 z (Ne.symm hwz)]; exact hx0z)])
  rw [hmin.computes, hmin.computes] at hcut
  have := KnuthOutputGuard.MOD3_flip_both_false 6 r w hw6 x0 hcut
  rw [hmod] at this
  cases this

/-- **§6.1, disjoint pairs.** The leaves of `Q` are read twice (a leaf read
once is blocked by `G`); their second readers differ and are not `G`. Move the
pair of `Q` onto inputs 4, 5 and fix it (`KnuthSix.disjoint_fix_last` with
`R = G`). -/
theorem disjoint_false6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : InputAnd6 C G x y Sx Sy T) {Q : Nat} (hQ : Q < C.length)
    {sQ : Bool} (hfQ : (C.getD Q GATE_DEFAULT).fn = .xorLike sQ) {a b : Nat}
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b) (ha : a < 6) (hb : b < 6)
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (honlyQ : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = T)
    {αT βT γT : Bool} (hfT : (C.getD T GATE_DEFAULT).fn = .andLike αT βT γT)
    (hops : ((C.getD T GATE_DEFAULT).lhs = .gate Q ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) ∨
      ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .gate Q)) :
    False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
  obtain ⟨α, β, γ, hfG⟩ := h.andG
  have hT := h.hT
  have hQT : Q < T := gate_operand_lt hwf hT (by
    rcases hops with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2)
  have hQG : Q ≠ G := fun he => by
    rw [he, hfG] at hfQ
    cases hfQ
  obtain ⟨bG, _, hbG, _, _⟩ := h.T_bits6 hwf hfT hops
  obtain ⟨vx, vy, hv⟩ := and_attains α β γ bG
  have hGval : ∀ v : Nat → Bool, v x = vx → v y = vy →
      (runCircuitAux v [] C).getD G false = bG := by
    intro v hvx hvy
    rw [gate_value hwf h.hG v, hfG, h.lhsG, h.rhsG]
    show evalGate _ (v x) (v y) = _
    rw [hvx, hvy]
    exact hv
  have deg2 : ∀ e e', KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) e e' → e < 6 →
      2 ≤ inpOutDeg C e := by
    intro e e' hQe he
    apply Classical.byContradiction
    intro h2
    have h1 : inpOutDeg C e = 1 := by
      have := inputs_live_of_lengthMinimal hmin hprof e he
      omega
    exact KnuthSix.input_blocker_false r hwf hmin.computes e he (fun q => q = Q) T hT αT βT γT
      bG hfT G hbG (fun q hq hread => by
        left
        apply Classical.byContradiction
        intro hqQ
        have := KnuthInputAND.only_reader_getD h1 hQ hQe.reads_left q hq hqQ
        rw [refsInpB_of_reads hread] at this
        cases this)
      (fun q s hq hs hread => by
        right
        rw [hs] at hread
        exact honlyQ q hq (by
          rcases hread with h' | h'
          · exact KnuthCritical.refsGateB_of_lhs h'
          · exact KnuthCritical.refsGateB_of_rhs h'))
      (fun he => hQG he.symm) (by show ¬ (C.length - 1 = Q); omega) h.hx h.hy h.hxy vx vy
      hGval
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
    exact KnuthSix.six_pair_readers_false r hδ C hmin hlen ha hb hab hQ hSa
      (Ne.symm hSaQ) (by rw [← getD_ops hQ]; exact hQr) (by rw [← getD_ops hSa]; exact hpair)
  have hGx : KnuthMixedReaders.ReadsPair (C.getD G GATE_DEFAULT) x y := Or.inl ⟨h.lhsG, h.rhsG⟩
  have hSaG : Sa ≠ G := fun he => by
    rw [he] at hSar
    rcases reads_mem_pair hGx hSar with h1 | h1
    · exact hax h1
    · exact hay h1
  have hSbG : Sb ≠ G := fun he => by
    rw [he] at hSbr
    rcases reads_mem_pair hGx hSbr with h1 | h1
    · exact hbx h1
    · exact hby h1
  obtain ⟨σ, D, dmin, dlen, dback, hσa, hσb, dget⟩ :=
    KnuthMixedReaders.exists_pair_last (k := 4) hmin (by omega : a < 4 + 2)
      (by omega : b < 4 + 2) hab
  have hσa4 : σ a = 4 := hσa
  have hσb5 : σ b = 5 := hσb
  have hgetD : ∀ p, p < C.length →
      D.getD p GATE_DEFAULT = relabelGate σ (C.getD p GATE_DEFAULT) := by
    intro p hp
    rw [getD_eq_get_of_lt D p (by omega), getD_eq_get_of_lt C p hp, dget p hp (by omega)]
  have hQD : KnuthMixedReaders.ReadsPair (D.getD Q GATE_DEFAULT) 4 5 := by
    rw [hgetD Q hQ]
    have := hQr.relabel σ
    rwa [hσa4, hσb5] at this
  have hcfg : AndOverPair C Q G T :=
    ⟨hQ, h.hG, hT, ⟨sQ, hfQ⟩, ⟨αT, βT, γT, hfT⟩, hops, h.onlyT⟩
  exact KnuthSix.disjoint_fix_last r dmin
    (fun hw => KnuthSix.six_no_menu r hδ hlen (dback hw))
    (hcfg.transport σ dlen hgetD) hQD hQG (by omega)
    (by rw [hgetD Sa hSa]; exact KnuthMixedReaders.relabel_reads_inp hσa4 hSar) (by omega)
    (by rw [hgetD Sb hSb]; exact KnuthMixedReaders.relabel_reads_inp hσb5 hSbr)
    hSaQ hSbQ hSab hSaG hSbG

/-- **§6.1.** The fragment `T = AND(G, Q)` with a private input XOR `Q` is
impossible: the same pair as `G`, one shared input (`cut_false6`) or none
(`disjoint_false6`). -/
theorem final_false6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : InputAnd6 C G x y Sx Sy T) {Q : Nat} (hQ : Q < C.length)
    {sQ : Bool} (hfQ : (C.getD Q GATE_DEFAULT).fn = .xorLike sQ) {a b : Nat}
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b) (ha : a < 6) (hb : b < 6)
    (hab : a ≠ b)
    (honlyQ : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = T)
    {αT βT γT : Bool} (hfT : (C.getD T GATE_DEFAULT).fn = .andLike αT βT γT)
    (hops : ((C.getD T GATE_DEFAULT).lhs = .gate Q ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) ∨
      ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .gate Q)) :
    False := by
  obtain ⟨α, β, γ, hfG⟩ := h.andG
  have hQG : Q ≠ G := fun he => by
    rw [he, hfG] at hfQ
    cases hfQ
  by_cases hsame : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  · refine KnuthSix.six_pair_readers_false r hδ C hmin hlen h.hx h.hy h.hxy h.hG hQ
      (Ne.symm hQG) (by rw [← getD_ops h.hG]; exact Or.inl ⟨h.lhsG, h.rhsG⟩) ?_
    rw [← getD_ops hQ]
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hQr
      exact hQr
    · rw [h1, h2] at hQr
      exact hQr.symm
  by_cases hax : a = x
  · rw [hax] at hQr
    exact h.cut_false6 r hδ hmin hlen hQ hfQ (Or.inl ⟨rfl, rfl⟩) hQr hb
      (fun he => hab (hax.trans he.symm)) (fun he => hsame (Or.inl ⟨hax, he⟩)) honlyQ hfT hops
  by_cases hay : a = y
  · rw [hay] at hQr
    exact h.cut_false6 r hδ hmin hlen hQ hfQ (Or.inr ⟨rfl, rfl⟩) hQr hb
      (fun he => hsame (Or.inr ⟨hay, he⟩)) (fun he => hab (hay.trans he.symm)) honlyQ hfT hops
  by_cases hbx : b = x
  · rw [hbx] at hQr
    exact h.cut_false6 r hδ hmin hlen hQ hfQ (Or.inl ⟨rfl, rfl⟩) hQr.symm ha hax hay honlyQ
      hfT hops
  by_cases hby : b = y
  · rw [hby] at hQr
    exact h.cut_false6 r hδ hmin hlen hQ hfQ (Or.inr ⟨rfl, rfl⟩) hQr.symm ha hax hay honlyQ
      hfT hops
  exact h.disjoint_false6 r hδ hmin hlen hQ hfQ hQr ha hb hab hax hay hbx hby honlyQ hfT hops

/-- An AND gate reading an input is `G`: `T` reads the gate `G`. -/
theorem input_and_eq6 (h : InputAnd6 C G x y Sx Sy T) {g : Nat} (hg : g < C.length)
    {a b cc : Bool} (hfg : (C.getD g GATE_DEFAULT).fn = .andLike a b cc) {i j : Nat}
    (hl : (C.getD g GATE_DEFAULT).lhs = .inp i) (hr : (C.getD g GATE_DEFAULT).rhs = .inp j) :
    g = G := by
  rcases h.and_input g hg a b cc hfg i (Or.inl hl) with he | he
  · exact he
  · exfalso
    rw [he] at hl hr
    rcases reads_of_refsGateB h.readT with h1 | h1
    · rw [h1] at hl
      cases hl
    · rw [h1] at hr
      cases hr

def ProfileI (C : Circuit) (G T : Nat) : Prop :=
  ∀ (s : Bool) (z : Nat), (C.getD T GATE_DEFAULT).fn = .xorLike s →
    (((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .inp z) ∨
      ((C.getD T GATE_DEFAULT).lhs = .inp z ∧ (C.getD T GATE_DEFAULT).rhs = .gate G)) →
    (∀ q, q < C.length → KnuthHeight.height C q ≤ KnuthHeight.height C G) →
    (∀ q, q < C.length → KnuthHeight.height C q = KnuthHeight.height C G →
      KnuthHeight.IsXorAt C q → KnuthHeight.IsXorAt C G) → False

def ProfileII (C : Circuit) (G T : Nat) : Prop :=
  ∀ (Q : Nat) (s sQ : Bool) (a b : Nat), Q < C.length →
    (C.getD Q GATE_DEFAULT).fn = .xorLike sQ →
    KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b → a < 6 → b < 6 → a ≠ b →
    (∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = T) →
    (C.getD T GATE_DEFAULT).fn = .xorLike s →
    (((C.getD T GATE_DEFAULT).lhs = .gate Q ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) ∨
      ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .gate Q)) → False

/-- If `G` is the farthest gate, the other operand of `T` is primary: a gate
operand would be an input gate of the same height, an XOR preferred on ties or
a second input AND. A nonlinear `T` reads no input (`T_second6`); a XOR `T`
is profile (i). -/
theorem not_farthest6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : InputAnd6 C G x y Sx Sy T) (hprofI : ProfileI C G T) :
    ∀ g, g < C.length → ∀ (a b cc : Bool) (i j : Nat),
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      (C.getD g GATE_DEFAULT).lhs = .inp i → (C.getD g GATE_DEFAULT).rhs = .inp j →
      (∀ q, q < C.length → KnuthHeight.height C q ≤ KnuthHeight.height C g) →
      (∀ q, q < C.length → KnuthHeight.height C q = KnuthHeight.height C g →
        KnuthHeight.IsXorAt C q → KnuthHeight.IsXorAt C g) → False := by
  intro g hg a b cc i j hfg hl hr hmax hpref
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
  have hgG := h.input_and_eq6 hg hfg hl hr
  rw [hgG] at hmax hpref
  have hT := h.hT
  have hTc := no_const_operand_of_lengthMinimal hmin hprof hT
  have hTnd := no_duplicate_operand_of_lengthMinimal hmin hprof hT
  rw [← getD_ops hT] at hTc hTnd
  obtain ⟨W, hW⟩ : ∃ W, ((C.getD T GATE_DEFAULT).lhs = .gate G ∧
      (C.getD T GATE_DEFAULT).rhs = W) ∨
      ((C.getD T GATE_DEFAULT).lhs = W ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) := by
    rcases reads_of_refsGateB h.readT with h1 | h1
    · exact ⟨_, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨rfl, h1⟩⟩
  cases W with
  | const b0 =>
      rcases hW with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hTc (Or.inr ⟨b0, h2⟩)
      · exact hTc (Or.inl ⟨b0, h1⟩)
  | gate U =>
      have hUG : U ≠ G := fun he => hTnd (by
        rcases hW with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, he])
      have hTU : refsGateB (C.getD T GATE_DEFAULT) U = true := by
        rcases hW with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact KnuthCritical.refsGateB_of_rhs h2
        · exact KnuthCritical.refsGateB_of_lhs h1
      have hUT : U < T := gate_operand_lt hwf hT (reads_of_refsGateB hTU)
      have hU : U < C.length := by omega
      obtain ⟨_, hnog, hxor⟩ := KnuthHeight.farthest_sibling hwf hmax hpref h.outDeg_G
        (List.mem_filter.mpr ⟨List.mem_range.mpr hT, h.readT⟩)
        (List.mem_filter.mpr ⟨List.mem_range.mpr hT, hTU⟩) hU
      obtain ⟨_, _, _, _, _, hlU, hrU⟩ := KnuthSix.input_operands r hmin hU hnog
      obtain ⟨fU, hfU⟩ : ∃ f, (C.getD U GATE_DEFAULT).fn = f := ⟨_, rfl⟩
      cases fU with
      | andLike a' b' c' => exact hUG (h.input_and_eq6 hU hfU hlU hrU)
      | xorLike s =>
          obtain ⟨s', hs'⟩ := hxor ⟨s, hfU⟩
          obtain ⟨α, β, γ, hfG⟩ := h.andG
          rw [hfG] at hs'
          cases hs'
  | inp z =>
      obtain ⟨fT, hfT⟩ : ∃ f, (C.getD T GATE_DEFAULT).fn = f := ⟨_, rfl⟩
      cases fT with
      | andLike αT βT γT =>
          obtain ⟨U, _, hU⟩ := h.T_second6 r hδ hmin hlen hfT
          rcases hW with ⟨_, h2⟩ | ⟨h1, _⟩ <;> rcases hU with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · rw [h2] at h4
            cases h4
          · rw [h2] at h4
            cases h4
          · rw [h1] at h3
            cases h3
          · rw [h1] at h3
            cases h3
      | xorLike s => exact hprofI s z hfT hW hmax hpref

/-- The input AND `G` is not the second operand of the reader of the farthest
input XOR `Q`: that reader is `T`; a nonlinear `T` is excluded by §6.1
(`final_false6`), a XOR `T` is profile (ii). -/
theorem not_sibling6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hlen : C.length ≤ 12) (h : InputAnd6 C G x y Sx Sy T) (hprofII : ProfileII C G T) :
    ∀ Q R H : Nat, ∀ (s a' b' cc : Bool) (a b i j : Nat),
      Q < C.length → R < C.length → H < C.length →
      (C.getD Q GATE_DEFAULT).fn = .xorLike s →
      KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b → a < 6 → b < 6 → a ≠ b →
      (∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = H) →
      (C.getD R GATE_DEFAULT).fn = .andLike a' b' cc →
      (C.getD R GATE_DEFAULT).lhs = .inp i → (C.getD R GATE_DEFAULT).rhs = .inp j →
      (((C.getD H GATE_DEFAULT).lhs = .gate Q ∧ (C.getD H GATE_DEFAULT).rhs = .gate R) ∨
        ((C.getD H GATE_DEFAULT).lhs = .gate R ∧ (C.getD H GATE_DEFAULT).rhs = .gate Q)) →
      False := by
  intro Q R H s a' b' cc a b i j hQ hR hH hfQ hQr ha hb hab honlyQ hfR hlR hrR hops
  have hRG := h.input_and_eq6 hR hfR hlR hrR
  rw [hRG] at hops
  have hHT : H = T := h.onlyT H hH (by
    rcases hops with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact KnuthCritical.refsGateB_of_rhs h2
    · exact KnuthCritical.refsGateB_of_lhs h1)
  rw [hHT] at hops honlyQ
  obtain ⟨fT, hfT⟩ : ∃ f, (C.getD T GATE_DEFAULT).fn = f := ⟨_, rfl⟩
  cases fT with
  | andLike αT βT γT => exact h.final_false6 r hδ hmin hlen hQ hfQ hQr ha hb hab honlyQ hfT hops
  | xorLike sT => exact hprofII Q sT s a b hQ hfQ hQr ha hb hab honlyQ hfT hops

end InputAnd6

theorem branch_Ia6_of (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) {G x y Sx Sy T : Nat}
    (h : InputAnd6 C G x y Sx Sy T) (hprofI : InputAnd6.ProfileI C G T)
    (hprofII : InputAnd6.ProfileII C G T) : False :=
  KnuthSix.height_lemma_of r hδ hmin hlen (h.not_farthest6 r hδ hmin hlen hprofI)
    (h.not_sibling6 r hδ hmin hlen hprofII) (h.no_chain6 r hδ hmin hlen)
    (h.no_pair6 r hδ hmin hlen)

end KnuthSixInputAnd
