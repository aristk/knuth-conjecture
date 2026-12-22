import KnuthConjecture.Small.KnuthHeightLemma

set_option autoImplicit false
namespace KnuthInputAndBranch
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- A gate with exactly one reader has out-degree one. -/
theorem outDeg_eq_one {C : Circuit} {g t : Nat} (ht : t < C.length)
    (hread : refsGateB (C.getD t GATE_DEFAULT) g = true)
    (honly : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) g = true → q = t) :
    gateOutDeg C g = 1 := by
  have hmem : t ∈ gateReaders C g := List.mem_filter.mpr ⟨List.mem_range.mpr ht, hread⟩
  have hle := L4R9ListCore.nodup_subset_length_le (gateReaders C g) [t]
    (List.nodup_range.filter _) (fun q hq => by
      obtain ⟨hq, hr⟩ := List.mem_filter.mp hq
      rw [honly q (List.mem_range.mp hq) hr]
      exact List.mem_singleton_self t)
  have hpos := List.length_pos_of_mem hmem
  rw [gateReaders_length] at hle hpos
  simp only [List.length_cons, List.length_nil] at hle
  omega

/-- The readers of an input read twice are its two known readers. -/
theorem readers_of_deg_two {C : Circuit} {i g h : Nat} (hdeg : inpOutDeg C i = 2)
    (hg : g < C.length) (hh : h < C.length) (hgh : g ≠ h)
    (hgi : refsInpB (C.getD g GATE_DEFAULT) i = true)
    (hhi : refsInpB (C.getD h GATE_DEFAULT) i = true) :
    ∀ q, q < C.length → refsInpB (C.getD q GATE_DEFAULT) i = true → q = g ∨ q = h := by
  intro q hq hqi
  apply Classical.byContradiction
  intro hne
  have hsub := L4R9ListCore.nodup_subset_length_le [q, g, h] (inpReaders C i)
    (by simp; omega) (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact List.mem_filter.mpr ⟨List.mem_range.mpr hq, hqi⟩
      · exact List.mem_filter.mpr ⟨List.mem_range.mpr hg, hgi⟩
      · exact List.mem_filter.mpr ⟨List.mem_range.mpr hh, hhi⟩)
  rw [inpReaders_length] at hsub
  simp at hsub
  omega

/-- An input read by a gate reading the pair `a, b` is `a` or `b`. -/
theorem reads_mem_pair {gd : GateDef} {a b i : Nat} (hp : KnuthMixedReaders.ReadsPair gd a b)
    (hi : gd.lhs = .inp i ∨ gd.rhs = .inp i) : i = a ∨ i = b := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hi with h | h
  · rw [h1] at h; cases h; exact Or.inl rfl
  · rw [h2] at h; cases h; exact Or.inr rfl
  · rw [h1] at h; cases h; exact Or.inr rfl
  · rw [h2] at h; cases h; exact Or.inl rfl

/-- A gate reading the pair `a, b` in `C` reads the pair `σ a, σ b` in a
relabelled copy. -/
theorem readsPair_of_gates {C D : Circuit} {σ : Nat → Nat}
    (hget : ∀ p, p < C.length → D.getD p GATE_DEFAULT = relabelGate σ (C.getD p GATE_DEFAULT))
    {q a b : Nat} (hq : q < C.length) (h : KnuthMixedReaders.ReadsPair (C.getD q GATE_DEFAULT) a b) :
    KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) (σ a) (σ b) := by
  rw [hget q hq]
  exact h.relabel σ

/-- The gate values of the merged circuit are those of the original circuit at
the merged assignment. -/
theorem run_mergeLast (k : Nat) (y : Nat → Bool) (D : Circuit) :
    runCircuitAux y [] (mergeLast (k + 1) D) =
      runCircuitAux (fun t => flipAt k y (mergeMap (k + 1) t)) [] D := by
  unfold mergeLast
  rw [runCircuitAux_negateInput, runCircuitAux_relabel]
  rfl

theorem mergeLast_getD {D : Circuit} {t : Nat} (ht : t < D.length) :
    (mergeLast (3 + 1) D).getD t GATE_DEFAULT =
      negGate 3 (relabelGate (mergeMap (3 + 1)) (D.getD t GATE_DEFAULT)) := by
  show ((D.map (relabelGate (mergeMap (3 + 1)))).map (negGate 3)).getD t GATE_DEFAULT = _
  rw [getD_map_gate _ _ (by simpa using ht), getD_map_gate _ D ht]

theorem merged_inp (y : Nat → Bool) {t : Nat} (ht : t = 3 ∨ t = 4) :
    flipAt 3 y (mergeMap (3 + 1) t) = !y 3 := by
  rcases ht with rfl | rfl <;> simp [flipAt, mergeMap]

theorem merged_other (y : Nat → Bool) {t : Nat} (h3 : t ≠ 3) (h4 : t ≠ 4) :
    flipAt 3 y (mergeMap (3 + 1) t) = y t := by
  simp [flipAt, mergeMap, h3, h4]

/-- **Branch (I.a).** The AND gate `G` reads the inputs `x, y`; both are read
twice, their second readers are the XOR gates `Sx ≠ Sy`, and the only reader of
`G` is the AND gate `T`. -/
structure InputAnd (C : Circuit) (G x y Sx Sy T : Nat) : Prop where
  hG : G < C.length
  hx : x < 5
  hy : y < 5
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
  mx : MixedAt C x Sx G T
  my : MixedAt C y Sy G T

theorem inputAnd_exists (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) {G x y : Nat}
    (hG : G < C.length) {α β γ : Bool} (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ)
    (hl : (C.getD G GATE_DEFAULT).lhs = .inp x) (hr : (C.getD G GATE_DEFAULT).rhs = .inp y) :
    ∃ Sx Sy T, InputAnd C G x y Sx Sy T := by
  have hprof := MOD3_profile r 5 (by omega)
  have hops := no_extra_input_operand_of_lengthMinimal hmin hprof hG
  have hnd := no_duplicate_operand_of_lengthMinimal hmin hprof hG
  rw [← getD_ops hG] at hops hnd
  have hx : x < 5 := hops.1 x hl
  have hy : y < 5 := hops.2 y hr
  have hxy : x ≠ y := fun h => hnd (by rw [hl, hr, h])
  obtain ⟨hdx, hdy, _, _⟩ :=
    KnuthInputAND.five_direct_and_structure r hδ C hmin hlen hG hx hy hxy α β γ hfG hl hr
  have hfG' : (C.get ⟨G, hG⟩).fn = .andLike α β γ := by rw [← getD_ops hG]; exact hfG
  obtain ⟨Sx, hSx, hSxG, hSxr, sx, hfSx⟩ :=
    KnuthInputAND.five_input_and_second_reader_xor r hδ C hmin hlen hG hx (by omega) α β γ hfG'
      (by rw [← getD_ops hG]; exact Or.inl hl)
  obtain ⟨Sy, hSy, hSyG, hSyr, sy, hfSy⟩ :=
    KnuthInputAND.five_input_and_second_reader_xor r hδ C hmin hlen hG hy (by omega) α β γ hfG'
      (by rw [← getD_ops hG]; exact Or.inr hr)
  rw [← getD_ops hSx] at hSxr hfSx
  rw [← getD_ops hSy] at hSyr hfSy
  have hSxy : Sx ≠ Sy := by
    intro he
    rw [← he] at hSyr
    have hpair : KnuthMixedReaders.ReadsPair (C.getD Sx GATE_DEFAULT) x y := by
      rcases hSxr with h1 | h1 <;> rcases hSyr with h2 | h2
      · rw [h1] at h2; cases h2; exact absurd rfl hxy
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · rw [h1] at h2; cases h2; exact absurd rfl hxy
    exact KnuthMixedReaders.five_pair_readers_false r hδ C hmin hlen hx hy hxy hG hSx
      (Ne.symm hSxG) (by rw [← getD_ops hG]; exact Or.inl ⟨hl, hr⟩)
      (by rw [← getD_ops hSx]; exact hpair)
  obtain ⟨T, hmx⟩ := mixedAt_exists r hδ hmin hlen hx hdx hSx hG hfSx (refsInpB_of_reads hSxr)
    hfG (refsInpB_of_reads (Or.inl hl))
  obtain ⟨T', hmy⟩ := mixedAt_exists r hδ hmin hlen hy hdy hSy hG hfSy (refsInpB_of_reads hSyr)
    hfG (refsInpB_of_reads (Or.inr hr))
  have hTT : T' = T := hmx.tv_only T' hmy.tv_lt hmy.tv_reads
  rw [hTT] at hmy
  exact ⟨Sx, Sy, T, hG, hx, hy, hxy, ⟨α, β, γ, hfG⟩, hl, hr, hdx, hdy, hSx, hSy, ⟨sx, hfSx⟩,
    ⟨sy, hfSy⟩, hSxr, hSyr, hSxy, hmx, hmy⟩

namespace InputAnd
variable {C : Circuit} {G x y Sx Sy T : Nat}

theorem G_lt_T (hwf : WFFrom 0 C) (h : InputAnd C G x y Sx Sy T) : G < T :=
  gate_operand_lt hwf h.mx.tv_lt (reads_of_refsGateB h.mx.tv_reads)

theorem outDeg_G (h : InputAnd C G x y Sx Sy T) : gateOutDeg C G = 1 :=
  outDeg_eq_one h.mx.tv_lt h.mx.tv_reads h.mx.tv_only

/-- **§7.1.** The other operand of `T` is a gate: `x` or `y` would be a
triangle; another input read once is blocked by `G`, since `MOD₃` takes the
value 1 at either value of `G`; read twice, it makes `G` branch
(`five_and_reader_operand_branching`). -/
theorem T_second (r : Nat) (hδ : (5 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 5) C)
    (hlen : C.length ≤ 9) (h : InputAnd C G x y Sx Sy T) :
    ∃ U, U ≠ G ∧ (((C.getD T GATE_DEFAULT).lhs = .gate G ∧
      (C.getD T GATE_DEFAULT).rhs = .gate U) ∨
      ((C.getD T GATE_DEFAULT).lhs = .gate U ∧ (C.getD T GATE_DEFAULT).rhs = .gate G)) := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 5 (by omega)
  have hT := h.mx.tv_lt
  obtain ⟨αT, βT, γT, hfT⟩ := h.mx.tv_and
  obtain ⟨α, β, γ, hfG⟩ := h.andG
  have hTc := no_const_operand_of_lengthMinimal hmin hprof hT
  have hTops := no_extra_input_operand_of_lengthMinimal hmin hprof hT
  have hTnd := no_duplicate_operand_of_lengthMinimal hmin hprof hT
  rw [← getD_ops hT] at hTc hTops hTnd
  have hGT := h.G_lt_T hwf
  obtain ⟨W, hW⟩ : ∃ W, ((C.getD T GATE_DEFAULT).lhs = .gate G ∧
      (C.getD T GATE_DEFAULT).rhs = W) ∨
      ((C.getD T GATE_DEFAULT).lhs = W ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) := by
    rcases reads_of_refsGateB h.mx.tv_reads with h1 | h1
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
      have hi : i < 5 := by
        rcases hTi with h1 | h1
        · exact hTops.1 i h1
        · exact hTops.2 i h1
      by_cases hix : i = x
      · rw [hix] at hW
        exact triangle_impossible hmin hT hGT h.mx.tv_only hW (Or.inl ⟨h.lhsG, h.rhsG⟩)
      by_cases hiy : i = y
      · rw [hiy] at hW
        exact triangle_impossible hmin hT hGT h.mx.tv_only hW (Or.inr ⟨h.lhsG, h.rhsG⟩)
      rcases (KnuthFiveLower.counterexample_structure r hδ C hmin hlen).2.2.2.2.1 i hi with
        hdeg | hdeg
      · obtain ⟨bG, hbG⟩ : ∃ bG, ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ bG = αT) ∨
            ((C.getD T GATE_DEFAULT).rhs = .gate G ∧ bG = βT) := by
          rcases hW with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ⟨αT, Or.inl ⟨h1, rfl⟩⟩
          · exact ⟨βT, Or.inr ⟨h2, rfl⟩⟩
        obtain ⟨vx, vy, hv⟩ := and_attains α β γ bG
        exact input_blocker_false r hwf hmin.computes i hi (fun _ => False) T hT αT βT γT bG hfT
          G hbG (fun q hq hread => by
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
      · have hb := KnuthDeadOperand.five_and_reader_operand_branching r hδ C hmin hlen i hi
          (by omega) T hT αT βT γT (by rw [← getD_ops hT]; exact hfT)
          (by rw [← getD_ops hT]; exact hTi) G h.hG
          (by rw [← getD_ops hT]; exact reads_of_refsGateB h.mx.tv_reads)
        have := h.outDeg_G
        omega

/-- `G` is the only AND gate reading an input on the left, once `T` reads
two gates. -/
theorem input_and_eq (h : InputAnd C G x y Sx Sy T) {U : Nat}
    (hTops : ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .gate U) ∨
      ((C.getD T GATE_DEFAULT).lhs = .gate U ∧ (C.getD T GATE_DEFAULT).rhs = .gate G))
    {g : Nat} (hg : g < C.length) {a b cc : Bool}
    (hfg : (C.getD g GATE_DEFAULT).fn = .andLike a b cc) {i : Nat}
    (hl : (C.getD g GATE_DEFAULT).lhs = .inp i) : g = G := by
  rcases h.mx.and_input g hg a b cc hfg i (Or.inl hl) with he | he
  · exact he
  · exfalso
    rw [he] at hl
    rcases hTops with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hl <;> cases hl

end InputAnd

/-- In the merge of inputs 3, 4 with the gate `p` replaced, gates other than
`p` read the same gates as in the original circuit. -/
theorem merged_refs {D : Circuit} {p : Nat} (p' : GateDef) {t : Nat} (ht : t < D.length)
    (htp : t ≠ p) (k : Nat) :
    refsGateB ((L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (3 + 1) D)).getD t
      GATE_DEFAULT) k = refsGateB (D.getD t GATE_DEFAULT) k := by
  rw [replaceGateAt_getD _ p p' t (by simpa using ht), ite_eq_right htp, mergeLast_getD ht,
    KnuthMenuLemmas.refsGateB_negGate, refsGateB_relabelGate]

/-- Gates read only by `p` die when `p` is replaced by a gate on inputs. -/
theorem merged_dead {D : Circuit} {p : Nat} (p' : GateDef) (hp'l : ∀ k, p'.lhs ≠ .gate k)
    (hp'r : ∀ k, p'.rhs ≠ .gate k) (P : List Nat) (val : Nat → Bool)
    (hdead : ∀ q ∈ P, ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q = true → t = p) :
    KnuthConstify.Admissible P val (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (3 + 1) D)) := by
  intro q0 hq0
  right
  intro t ht hread
  exfalso
  have htD : t < D.length := by
    have h := ht
    rw [L4R3ReplaceGateAt.replaceGateAt_length, mergeLast_length] at h
    exact h
  have hr : refsGateB ((L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (3 + 1) D)).getD t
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
  · rw [merged_refs p' htD htp] at hr
    exact htp (hdead q0 hq0 t htD hr)

/-- An AND gate reading inputs 3 and 4 reads the merged input twice. -/
theorem merged_G_degen {D : Circuit} (hwf : WFFrom 0 D) {G p : Nat} (hG : G < D.length)
    (hGl : (D.getD G GATE_DEFAULT).lhs = .inp 3) (hGr : (D.getD G GATE_DEFAULT).rhs = .inp 4)
    (hpG : p ≠ G) (p' : GateDef) (hwl : wireRefOk p p'.lhs) (hwr : wireRefOk p p'.rhs)
    (P : List Nat) (val : Nat → Bool) (hGP : G ∉ P) :
    DegenAllX (KnuthConstify.constify P val
      (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (3 + 1) D))) G := by
  have hwf3 : WFFrom 0 (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (3 + 1) D)) :=
    L4R3ReplaceGateAt.WF_replaceGateAt _ (WFFrom_mergeLast (3 + 1) D hwf) p p' hwl hwr
  have hG3 : G < (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (3 + 1) D)).length := by
    rw [L4R3ReplaceGateAt.replaceGateAt_length, mergeLast_length]
    exact hG
  have hG4 : G < (KnuthConstify.constify P val
      (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (3 + 1) D))).length := by
    rw [KnuthConstify.constify_length]
    exact hG3
  have hget : (KnuthConstify.constify P val
      (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (3 + 1) D))).get ⟨G, hG4⟩ =
      negGate 3 (relabelGate (mergeMap (3 + 1)) (D.getD G GATE_DEFAULT)) := by
    rw [KnuthConstify.constify_get_not_mem val _ hG3 hGP, ← getD_eq_get_of_lt _ G hG3,
      replaceGateAt_getD _ p p' G (by simpa using hG), ite_eq_right (Ne.symm hpG), mergeLast_getD hG]
  apply KnuthMixedReaders.degen_of_same_input (KnuthConstify.WFFrom_constify P val _ hwf3)
    hG4 (i := 3)
  · rw [hget]
    show relabelWire (mergeMap (3 + 1)) (D.getD G GATE_DEFAULT).lhs = _
    rw [hGl]
    simp [relabelWire, mergeMap]
  · rw [hget]
    show relabelWire (mergeMap (3 + 1)) (D.getD G GATE_DEFAULT).rhs = _
    rw [hGr]
    simp [relabelWire, mergeMap]

/-- **Merge with a replaced gate.** Merge inputs 3, 4 and replace `p` by an
equivalent gate `p'`; with `P` constified and `S` degenerate, `|P| + |S| ≥ 3`
deletions are a menu witness against the merge threshold 3. -/
theorem merge_finish (r : Nat) {D : Circuit} (hmin : LengthMinimalFor (MOD 3 r 5) D)
    (hno : ¬ MenuWitness 5 r D) {p : Nat} (hp : p < D.length) (p' : GateDef)
    (hwl : wireRefOk p p'.lhs) (hwr : wireRefOk p p'.rhs)
    (hval : ∀ y : Nat → Bool,
      evalGate p'.fn (getWire y (runCircuitAux y [] (mergeLast (3 + 1) D)) p'.lhs)
          (getWire y (runCircuitAux y [] (mergeLast (3 + 1) D)) p'.rhs) =
        (runCircuitAux y [] (mergeLast (3 + 1) D)).getD p false)
    (P : List Nat) (val : Nat → Bool)
    (hP : KnuthConstify.Admissible P val
      (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (3 + 1) D)))
    (hPlt : ∀ q ∈ P, q < D.length)
    (hlast : KnuthConstify.Keep P val
      (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (3 + 1) D)) (D.length - 1))
    (S : List Nat) (hnd : (P ++ S).Nodup)
    (hS : ∀ q ∈ S, q < D.length ∧ DegenAllX (KnuthConstify.constify P val
      (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (3 + 1) D))) q)
    (h3 : 3 ≤ P.length + S.length) : False := by
  have hwf := hmin.wf
  have hwf2 : WFFrom 0 (mergeLast (3 + 1) D) := WFFrom_mergeLast _ D hwf
  have hlen2 : (mergeLast (3 + 1) D).length = D.length := mergeLast_length _ D
  have hp2 : p < (mergeLast (3 + 1) D).length := by rw [hlen2]; exact hp
  have hcomp2 : ∀ y, circuitOutput (mergeLast (3 + 1) D) y = MOD 3 (r + 1) 4 y := by
    intro y
    rw [circuitOutput_mergeLast, hmin.computes]
    exact MOD_mergeLast r 3 y
  have hwf3 := L4R3ReplaceGateAt.WF_replaceGateAt _ hwf2 p p' hwl hwr
  have hlen3 : (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (3 + 1) D)).length =
      D.length := by
    rw [L4R3ReplaceGateAt.replaceGateAt_length, hlen2]
  have hcomp3 : ∀ y, circuitOutput (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (3 + 1) D)) y =
      MOD 3 (r + 1) 4 y := by
    intro y
    rw [L4R3ReplaceGateAt.circuitOutput_replaceGateAt _ hwf2 p hp2 p' hwl hwr
      (fun z => (hval z).trans (gate_value hwf2 hp2 z)) y, hcomp2]
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ := KnuthConstify.shorten_constify
    (MOD3_not_const _ 4 (by omega)) (MOD3_not_proj _ 4 (by omega)) hwf3 hcomp3 P val hP
    (fun q hq => by rw [hlen3]; exact hPlt q hq) (by rw [hlen3]; omega)
    (by rw [hlen3]; exact hlast) S hnd (fun q hq => ⟨by rw [hlen3]; exact (hS q hq).1, (hS q hq).2⟩)
  rw [hlen3] at hdlen
  exact hno (menu_merge (k := 3) (by omega) hmin.computes d hdwf
    (fun y => by rw [hdcomp, hcomp2]) (by omega))

/-- The third leaf of an input XOR on a merged input is not merged: it would
repeat the operand or read the pair of `G`. -/
theorem other_leaf_free (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {D : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) D) (hlen : D.length ≤ 9) {G q i j b : Nat}
    (hG : G < D.length) {α β γ : Bool} (hfG : (D.getD G GATE_DEFAULT).fn = .andLike α β γ)
    (hGl : (D.getD G GATE_DEFAULT).lhs = .inp 3) (hGr : (D.getD G GATE_DEFAULT).rhs = .inp 4)
    (hij : (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3))
    (hq : q < D.length) {sq : Bool} (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike sq)
    (hqr : KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) i b) : b ≠ 3 ∧ b ≠ 4 := by
  have hprof := MOD3_profile r 5 (by omega)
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
    have hq34 : KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) 3 4 := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hqr
      · exact hqr.symm
    exact KnuthMixedReaders.five_pair_readers_false r hδ D hmin hlen (i := 3) (j := 4)
      (by omega) (by omega) (by omega) hG hq (Ne.symm hqG)
      (by rw [← getD_ops hG]; exact Or.inl ⟨hGl, hGr⟩) (by rw [← getD_ops hq]; exact hq34)
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- **A private chain through `x` and `y`** (§7.1) at inputs 3, 4: `q` reads
input `i` and a third input `b`, its only reader `p` reads `q` and input `j`,
where `{i, j} = {3, 4}`, and the AND `G` reads 3, 4. After the merge `p` equals
`x_b` up to a constant; replaced by a gate on `x_b` alone, it degenerates and
`q` dies, and `G` reads the merged input twice. -/
theorem chain_merge_false (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {D : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) D) (hlen : D.length ≤ 9) {G q p i j b : Nat}
    (hG : G < D.length) {α β γ : Bool} (hfG : (D.getD G GATE_DEFAULT).fn = .andLike α β γ)
    (hGl : (D.getD G GATE_DEFAULT).lhs = .inp 3) (hGr : (D.getD G GATE_DEFAULT).rhs = .inp 4)
    (hij : (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3))
    (hq : q < D.length) {sq : Bool} (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike sq)
    (hqr : KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) i b)
    (hp : p < D.length) {sp : Bool} (hfp : (D.getD p GATE_DEFAULT).fn = .xorLike sp)
    (hpq : ((D.getD p GATE_DEFAULT).lhs = .gate q ∧ (D.getD p GATE_DEFAULT).rhs = .inp j) ∨
      ((D.getD p GATE_DEFAULT).lhs = .inp j ∧ (D.getD p GATE_DEFAULT).rhs = .gate q))
    (honly : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q = true → t = p) : False := by
  have hwf := hmin.wf
  have hno := KnuthMixedReaders.five_no_menu r hδ hlen
  obtain ⟨hb3, hb4⟩ := other_leaf_free r hδ hmin hlen hG hfG hGl hGr hij hq hfq hqr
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
      (runCircuitAux y [] (mergeLast (3 + 1) D)).getD p false := by
    intro y
    have hqv : (runCircuitAux (fun t => flipAt 3 y (mergeMap (3 + 1) t)) [] D).getD q false =
        xor (xor (flipAt 3 y (mergeMap (3 + 1) i)) (flipAt 3 y (mergeMap (3 + 1) b))) sq :=
      xor_value hwf hq hfq hqr _
    have hi' : flipAt 3 y (mergeMap (3 + 1) i) = !y 3 := merged_inp y (by
      rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1)
    have hj' : flipAt 3 y (mergeMap (3 + 1) j) = !y 3 := merged_inp y (by
      rcases hij with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2)
    have hb' : flipAt 3 y (mergeMap (3 + 1) b) = y b := merged_other y hb3 hb4
    rw [run_mergeLast 3 y D, gate_value hwf hp, hfp]
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [getWire] <;>
      rw [hqv, hi', hj', hb'] <;> cases y 3 <;> cases y b <;> cases sq <;> cases sp <;> rfl
  let p' : GateDef := { fn := .xorLike (xor sq sp), lhs := .inp b, rhs := .const false }
  have hp3 : p < (L4R3ReplaceGateAt.replaceGateAt p p' (mergeLast (3 + 1) D)).length := by
    rw [L4R3ReplaceGateAt.replaceGateAt_length, mergeLast_length]
    exact hp
  have hPdead := merged_dead (D := D) p' (fun k h => by cases h) (fun k h => by cases h) [q]
    (fun _ => false) (fun q0 hq0 t ht hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
      rw [hq0] at hr
      exact honly t ht hr)
  refine merge_finish r hmin hno hp p' trivial trivial hval [q] (fun _ => false) hPdead
    (fun q0 hq0 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
      omega)
    (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) [p, G]
    (by simp; omega) (fun q0 hq0 => ?_) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
  rcases hq0 with hq0 | hq0 <;> rw [hq0]
  · refine ⟨hp, KnuthConstify.constify_degen_const _ ?_ hp3
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) ?_⟩
    · exact L4R3ReplaceGateAt.WF_replaceGateAt _ (WFFrom_mergeLast (3 + 1) D hwf) p p' trivial
        trivial
    · right
      refine ⟨false, ?_⟩
      rw [← getD_eq_get_of_lt _ p hp3, replaceGateAt_getD _ p p' p (by simpa using hp), ite_eq_left rfl]
  · exact ⟨hG, merged_G_degen hwf hG hGl hGr hpG p' trivial trivial [q] _
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)⟩

/-- **A private pair through `x` and `y`** (§7.1) at inputs 3, 4: `q` reads
input `i` and `a`, `q'` reads input `j` and `b`, both are read only by the XOR
`p` on `q, q'`, where `{i, j} = {3, 4}`, and the AND `G` reads 3, 4. After the
merge `p` equals `x_a ⊕ x_b` up to a constant; replaced by one gate on these
inputs, it kills `q, q'`, and `G` reads the merged input twice. -/
theorem pair_merge_false (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {D : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) D) (hlen : D.length ≤ 9) {G q q' p i j a b : Nat}
    (hG : G < D.length) {α β γ : Bool} (hfG : (D.getD G GATE_DEFAULT).fn = .andLike α β γ)
    (hGl : (D.getD G GATE_DEFAULT).lhs = .inp 3) (hGr : (D.getD G GATE_DEFAULT).rhs = .inp 4)
    (hij : (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3))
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
  have hprof := MOD3_profile r 5 (by omega)
  have hno := KnuthMixedReaders.five_no_menu r hδ hlen
  obtain ⟨ha3, ha4⟩ := other_leaf_free r hδ hmin hlen hG hfG hGl hGr hij hq hfq hqr
  obtain ⟨hb3, hb4⟩ := other_leaf_free r hδ hmin hlen hG hfG hGl hGr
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
      (runCircuitAux y [] (mergeLast (3 + 1) D)).getD p false := by
    intro y
    have hqv : (runCircuitAux (fun t => flipAt 3 y (mergeMap (3 + 1) t)) [] D).getD q false =
        xor (xor (flipAt 3 y (mergeMap (3 + 1) i)) (flipAt 3 y (mergeMap (3 + 1) a))) sq :=
      xor_value hwf hq hfq hqr _
    have hq'v : (runCircuitAux (fun t => flipAt 3 y (mergeMap (3 + 1) t)) [] D).getD q' false =
        xor (xor (flipAt 3 y (mergeMap (3 + 1) j)) (flipAt 3 y (mergeMap (3 + 1) b))) sq' :=
      xor_value hwf hq' hfq' hq'r _
    have hi' : flipAt 3 y (mergeMap (3 + 1) i) = !y 3 := merged_inp y (by
      rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1)
    have hj' : flipAt 3 y (mergeMap (3 + 1) j) = !y 3 := merged_inp y (by
      rcases hij with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2)
    have ha' : flipAt 3 y (mergeMap (3 + 1) a) = y a := merged_other y ha3 ha4
    have hb' : flipAt 3 y (mergeMap (3 + 1) b) = y b := merged_other y hb3 hb4
    rw [run_mergeLast 3 y D, gate_value hwf hp, hfp, hpl, hpr]
    simp only [getWire]
    rw [hqv, hq'v, hi', hj', ha', hb']
    cases y 3 <;> cases y a <;> cases y b <;> cases sq <;> cases sq' <;> cases sp <;> rfl
  let p' : GateDef := { fn := .xorLike (xor (xor sq sq') sp), lhs := .inp a, rhs := .inp b }
  have hPdead := merged_dead (D := D) p' (fun k h => by cases h) (fun k h => by cases h)
    [q, q'] (fun _ => false) (fun q0 hq0 t ht hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
      rcases hq0 with hq0 | hq0 <;> rw [hq0] at hr
      · exact honly t ht hr
      · exact honly' t ht hr)
  refine merge_finish r hmin hno hp p' trivial trivial hval [q, q'] (fun _ => false) hPdead
    (fun q0 hq0 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
      omega)
    (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) [G]
    (by simp; omega) (fun q0 hq0 => ?_) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
  rw [hq0]
  exact ⟨hG, merged_G_degen hwf hG hGl hGr hpG p' trivial trivial [q, q'] _
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)⟩

theorem ReadsPair.of_mem {gd : GateDef} {a b i : Nat} (hp : KnuthMixedReaders.ReadsPair gd a b)
    (hi : i = a ∨ i = b) : ∃ b', KnuthMixedReaders.ReadsPair gd i b' := by
  rcases hi with rfl | rfl
  · exact ⟨b, hp⟩
  · exact ⟨a, hp.symm⟩

namespace InputAnd
variable {C : Circuit} {G x y Sx Sy T : Nat}

/-- Move `x, y` onto inputs 3, 4. -/
theorem relabel_xy (r : Nat) (hmin : LengthMinimalFor (MOD 3 r 5) C)
    (h : InputAnd C G x y Sx Sy T) :
    ∃ (σ : Nat → Nat) (D : Circuit), LengthMinimalFor (MOD 3 r 5) D ∧ D.length = C.length ∧
      σ x = 3 ∧ σ y = 4 ∧
      ∀ p, p < C.length → D.getD p GATE_DEFAULT = relabelGate σ (C.getD p GATE_DEFAULT) := by
  obtain ⟨σ, D, dmin, dlen, _, hσx, hσy, dget⟩ :=
    KnuthMixedReaders.exists_pair_last (k := 3) hmin (by have := h.hx; omega : x < 3 + 2)
      (by have := h.hy; omega : y < 3 + 2) h.hxy
  refine ⟨σ, D, dmin, dlen, hσx, hσy, fun p hp => ?_⟩
  rw [getD_eq_get_of_lt D p (by omega), getD_eq_get_of_lt C p hp, dget p hp (by omega)]

/-- The AND gate `G` reads inputs 3, 4 after `relabel_xy`. -/
theorem relabel_G {D : Circuit} {σ : Nat → Nat} (h : InputAnd C G x y Sx Sy T)
    (hσx : σ x = 3) (hσy : σ y = 4)
    (hget : ∀ p, p < C.length → D.getD p GATE_DEFAULT = relabelGate σ (C.getD p GATE_DEFAULT)) :
    (D.getD G GATE_DEFAULT).lhs = .inp 3 ∧ (D.getD G GATE_DEFAULT).rhs = .inp 4 := by
  rw [hget G h.hG]
  constructor
  · show relabelWire σ (C.getD G GATE_DEFAULT).lhs = _
    rw [h.lhsG]
    exact congrArg Wire.inp hσx
  · show relabelWire σ (C.getD G GATE_DEFAULT).rhs = _
    rw [h.rhsG]
    exact congrArg Wire.inp hσy

/-- **No private chain** (§7.1). By `MixedAt` at `x` and at `y` its leaves
contain both; the lower XOR reading both is a second reader of the pair of `G`,
otherwise the merge `x = y` applies (`chain_merge_false`). -/
theorem no_chain (r : Nat) (hδ : (5 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 5) C)
    (hlen : C.length ≤ 9) (h : InputAnd C G x y Sx Sy T) :
    ∀ q p a b c, ¬ ChainAt C q p a b c := by
  intro q p a b c hch
  have hx3 := h.mx.chain q p a b c hch
  have hy3 := h.my.chain q p a b c hch
  obtain ⟨hq, hp, ⟨sq, hfq⟩, hlq, hrq, ⟨sp, hfp⟩, hpq, honly⟩ := id hch
  obtain ⟨α, β, γ, hfG⟩ := h.andG
  have hqG : q ≠ G := fun he => by
    rw [he, hfG] at hfq
    cases hfq
  have hxy := h.hxy
  obtain ⟨σ, D, dmin, dlen, hσx, hσy, hget⟩ := h.relabel_xy r hmin
  obtain ⟨hGlD, hGrD⟩ := h.relabel_G hσx hσy hget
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
  have merge : ∀ i j b', (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) →
      KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) i b' → σ c = j → False := by
    intro i j b' hij hqr hcj
    rw [hcj] at hpqD
    exact chain_merge_false r hδ dmin (by omega) (by have := h.hG; omega) hfGD hGlD hGrD hij
      (by omega) hfqD hqr (by omega) hfpD hpqD honlyD
  have same : (a = x ∧ b = y) ∨ (a = y ∧ b = x) → False := by
    intro hab
    refine KnuthMixedReaders.five_pair_readers_false r hδ C hmin hlen h.hx h.hy hxy h.hG hq
      (Ne.symm hqG) (by rw [← getD_ops h.hG]; exact Or.inl ⟨h.lhsG, h.rhsG⟩) ?_
    rw [← getD_ops hq]
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨by rw [hlq, ha], by rw [hrq, hb]⟩
    · exact Or.inr ⟨by rw [hlq, ha], by rw [hrq, hb]⟩
  by_cases hcx : c = x
  · have hcj : σ c = 3 := by rw [hcx, hσx]
    rcases hy3 with hay | hby | hcy
    · have hqr := hqrD
      rw [hay, hσy] at hqr
      exact merge 4 3 (σ b) (Or.inr ⟨rfl, rfl⟩) hqr hcj
    · have hqr := hqrD
      rw [hby, hσy] at hqr
      exact merge 4 3 (σ a) (Or.inr ⟨rfl, rfl⟩) hqr.symm hcj
    · exact hxy (hcx.symm.trans hcy)
  · by_cases hcy : c = y
    · have hcj : σ c = 4 := by rw [hcy, hσy]
      rcases hx3 with hax | hbx | hcx'
      · have hqr := hqrD
        rw [hax, hσx] at hqr
        exact merge 3 4 (σ b) (Or.inl ⟨rfl, rfl⟩) hqr hcj
      · have hqr := hqrD
        rw [hbx, hσx] at hqr
        exact merge 3 4 (σ a) (Or.inl ⟨rfl, rfl⟩) hqr.symm hcj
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

/-- **No private pair of input XORs** (§7.1). By `MixedAt` its two XOR gates
are `Sx, Sy`; the merge `x = y` applies (`pair_merge_false`). -/
theorem no_pair (r : Nat) (hδ : (5 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 5) C)
    (hlen : C.length ≤ 9) (h : InputAnd C G x y Sx Sy T) :
    ∀ p q q' a b c d, PairAt C p q q' →
      KnuthMixedReaders.ReadsPair (C.getD q GATE_DEFAULT) a b →
      KnuthMixedReaders.ReadsPair (C.getD q' GATE_DEFAULT) c d → False := by
  intro p q q' a b c d hpr hqr hq'r
  have hx2 := h.mx.pair p q q' hpr
  have hy2 := h.my.pair p q q' hpr
  obtain ⟨hp, ⟨sp, hfp⟩, hl, hr, ⟨sq, hfq⟩, ⟨sq', hfq'⟩, honly, honly'⟩ := id hpr
  have hwf := hmin.wf
  have hq : q < C.length := by
    have := gate_operand_lt hwf hp (Or.inl hl)
    omega
  have hq' : q' < C.length := by
    have := gate_operand_lt hwf hp (Or.inr hr)
    omega
  obtain ⟨α, β, γ, hfG⟩ := h.andG
  obtain ⟨σ, D, dmin, dlen, hσx, hσy, hget⟩ := h.relabel_xy r hmin
  obtain ⟨hGlD, hGrD⟩ := h.relabel_G hσx hσy hget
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
  have core : ∀ i j a' b', (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) →
      KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) i a' →
      KnuthMixedReaders.ReadsPair (D.getD q' GATE_DEFAULT) j b' → False :=
    fun i j a' b' hij hqr' hq'r' => pair_merge_false r hδ dmin (by omega)
      (by have := h.hG; omega) hfGD hGlD hGrD hij (by omega) hfqD hqr' (by omega) hfq'D hq'r'
      (by omega) hfpD hlD hrD (honlyD q (Or.inl rfl)) (honlyD q' (Or.inr rfl))
  have leaf : ∀ (k : Nat) (u v w : Nat), KnuthMixedReaders.ReadsPair (C.getD k GATE_DEFAULT) u v →
      k < C.length → ((C.getD k GATE_DEFAULT).lhs = .inp w ∨ (C.getD k GATE_DEFAULT).rhs = .inp w) →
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
    exact core 3 4 a' b' (Or.inl ⟨rfl, rfl⟩) ha' hb'
  · obtain ⟨a', ha'⟩ := leaf q a b y hqr hq (by rw [hqy]; exact h.readSy)
    obtain ⟨b', hb'⟩ := leaf q' c d x hq'r hq' (by rw [hq'x]; exact h.readSx)
    rw [hσy] at ha'
    rw [hσx] at hb'
    exact core 4 3 a' b' (Or.inr ⟨rfl, rfl⟩) ha' hb'
  · exact h.hSxy (hq'x.symm.trans hq'y)

/-- `G` is not the farthest gate: the other operand of `T` would be an input
gate of the same height, hence an XOR, preferred on ties. -/
theorem not_farthest (r : Nat) (hδ : (5 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 5) C)
    (hlen : C.length ≤ 9) (h : InputAnd C G x y Sx Sy T) :
    ∀ g, g < C.length → ∀ (a b cc : Bool) (i j : Nat),
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      (C.getD g GATE_DEFAULT).lhs = .inp i → (C.getD g GATE_DEFAULT).rhs = .inp j →
      (∀ q, q < C.length → KnuthHeight.height C q ≤ KnuthHeight.height C g) →
      (∀ q, q < C.length → KnuthHeight.height C q = KnuthHeight.height C g →
        KnuthHeight.IsXorAt C q → KnuthHeight.IsXorAt C g) → False := by
  intro g hg a b cc i j hfg hl _ hmax hpref
  have hwf := hmin.wf
  obtain ⟨U, hUG, hTops⟩ := h.T_second r hδ hmin hlen
  have hgG := h.input_and_eq hTops hg hfg hl
  rw [hgG] at hmax hpref
  have hT := h.mx.tv_lt
  have hTU : refsGateB (C.getD T GATE_DEFAULT) U = true := by
    rcases hTops with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact KnuthCritical.refsGateB_of_rhs h2
    · exact KnuthCritical.refsGateB_of_lhs h1
  have hUT : U < T := gate_operand_lt hwf hT (reads_of_refsGateB hTU)
  have hU : U < C.length := by omega
  obtain ⟨_, hnog, hxor⟩ := KnuthHeight.farthest_sibling hwf hmax hpref h.outDeg_G
    (List.mem_filter.mpr ⟨List.mem_range.mpr hT, h.mx.tv_reads⟩)
    (List.mem_filter.mpr ⟨List.mem_range.mpr hT, hTU⟩) hU
  obtain ⟨_, _, _, _, _, hlU, _⟩ := input_operands r hmin hU hnog
  obtain ⟨fU, hfU⟩ : ∃ f, (C.getD U GATE_DEFAULT).fn = f := ⟨_, rfl⟩
  cases fU with
  | andLike a' b' c' => exact hUG (h.input_and_eq hTops hU hfU hlU)
  | xorLike s =>
      obtain ⟨s', hs'⟩ := hxor ⟨s, hfU⟩
      obtain ⟨α, β, γ, hfG⟩ := h.andG
      rw [hfG] at hs'
      cases hs'

/-- The blocking bits of `T` at `G` and at `Q`, and the value of `T`. -/
theorem T_bits (hwf : WFFrom 0 C) (h : InputAnd C G x y Sx Sy T) {Q : Nat} {αT βT γT : Bool}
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
  have hT := h.mx.tv_lt
  rcases hops with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨βT, αT, Or.inr ⟨h2, rfl⟩, Or.inl ⟨h1, rfl⟩, fun v => ?_⟩
    rw [gate_value hwf hT v, hfT, h1, h2]
    simp only [getWire, evalGate]
    rw [Bool.and_comm]
  · refine ⟨αT, βT, Or.inl ⟨h1, rfl⟩, Or.inr ⟨h2, rfl⟩, fun v => ?_⟩
    rw [gate_value hwf hT v, hfT, h1, h2]
    simp only [getWire, evalGate]

/-- **§7.3, one shared input.** `Q` reads the input `w` of `G` and an outside
input `z`. With the other input of `G` and `z` fixed so that `G` blocks `T`
exactly when `Q` does not (neither blocks at its own constant:
`blocked_cascade_witness_at`, `input_xor_reader_not_blocked`), `T` is constant
in `x_w`; all paths from `w` pass `G` or `Q` into `T` (`output_eq_of_cut`), but
`MOD₃` depends on `x_w`. -/
theorem cut_false (r : Nat) (hδ : (5 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 5) C)
    (hlen : C.length ≤ 9) (h : InputAnd C G x y Sx Sy T) {Q : Nat} (hQ : Q < C.length)
    {sQ : Bool} (hfQ : (C.getD Q GATE_DEFAULT).fn = .xorLike sQ) {w w' z : Nat}
    (hw : (w = x ∧ w' = y) ∨ (w = y ∧ w' = x))
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) w z) (hz : z < 5)
    (hzx : z ≠ x) (hzy : z ≠ y)
    (honlyQ : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = T)
    (hops : ((C.getD T GATE_DEFAULT).lhs = .gate Q ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) ∨
      ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .gate Q)) :
    False := by
  have hwf := hmin.wf
  have hno := KnuthMixedReaders.five_no_menu r hδ hlen
  obtain ⟨α, β, γ, hfG⟩ := h.andG
  obtain ⟨αT, βT, γT, hfT⟩ := h.mx.tv_and
  have hT := h.mx.tv_lt
  have hGT := h.G_lt_T hwf
  have hQT : Q < T := gate_operand_lt hwf hT (by
    rcases hops with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2)
  have hQG : Q ≠ G := fun he => by
    rw [he, hfG] at hfQ
    cases hfQ
  have hxy := h.hxy
  have hw5 : w < 5 := by
    rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    · exact h.hx
    · exact h.hy
  have hw'5 : w' < 5 := by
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
  obtain ⟨bG, bQ, hbG, hbQ, hTv⟩ := h.T_bits hwf hfT hops
  have hbGγ : bG = !γ := by
    have hne : bG ≠ γ := by
      intro he
      apply hno
      refine KnuthMixedReaders.blocked_cascade_witness_at (m := 4) (by omega) hmin x
        (by have := h.hx; omega) (by have := h.degx; omega) G h.hG α β γ α
        (by rw [← getD_ops h.hG]; exact hfG) (by rw [← getD_ops h.hG]; exact Or.inl ⟨h.lhsG, rfl⟩)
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
      refine KnuthMixedReaders.input_xor_reader_not_blocked (k := 3) (by omega) hmin hno
        (i := w) (j := z) (by omega) (by omega) hwz hQ sQ (by rw [← getD_ops hQ]; exact hfQ)
        (by rw [← getD_ops hQ]; exact hQr) T hT αT βT γT (by rw [← getD_ops hT]; exact hfT) ?_
      rw [← getD_ops hT]
      rcases hbQ with ⟨h1, hb⟩ | ⟨h1, hb⟩
      · exact Or.inl ⟨h1, he.symm.trans hb⟩
      · exact Or.inr ⟨h1, he.symm.trans hb⟩
    revert hne
    cases bQ <;> cases sQ <;> simp
  -- `G` on the side of `w`, with `w'` at its non-blocking value.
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
  -- `T` is constant in `x_w`.
  have hTc : ∀ v : Nat → Bool, v w' = nw' → v z = !bw →
      (runCircuitAux v [] C).getD T false = γT := by
    intro v hv hvz
    rw [hTv v, hGv v hv, xor_value hwf hQ hfQ hQr v, hvz, hbGγ, hbQs]
    cases v w <;> cases bw <;> cases γ <;> cases sQ <;> cases γT <;> rfl
  obtain ⟨x0, hx0w', hx0z, hmod⟩ := MOD35_true_at r hw'5 hz hw'z nw' (!bw)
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
      · exact h.mx.tv_only q hq hr
      · exact honlyQ q hq hr)
    (by omega) (by show ¬ (C.length - 1 = G ∨ C.length - 1 = Q); omega) x0
    (upd x0 w (!x0 w)) hx1 (by
      show (runCircuitAux x0 [] C).getD T false =
        (runCircuitAux (upd x0 w (!x0 w)) [] C).getD T false
      rw [hTc x0 hx0w' hx0z, hTc _ (by rw [← hx1 w' (Ne.symm hww')]; exact hx0w')
        (by rw [← hx1 z (Ne.symm hwz)]; exact hx0z)])
  rw [hmin.computes, hmin.computes] at hcut
  have := KnuthOutputGuard.MOD3_flip_both_false 5 r w hw5 x0 hcut
  rw [hmod] at this
  cases this

/-- **§7.3, disjoint pairs.** The leaves of `Q` are read twice (a leaf read
once is blocked by `G`, `input_blocker_false`); their second readers differ and
are not `G`. Move the pair of `Q` onto inputs 3, 4 and fix it
(`disjoint_fix_last` with `R = G`). -/
theorem disjoint_false (r : Nat) (hδ : (5 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 5) C)
    (hlen : C.length ≤ 9) (h : InputAnd C G x y Sx Sy T) {Q : Nat} (hQ : Q < C.length)
    {sQ : Bool} (hfQ : (C.getD Q GATE_DEFAULT).fn = .xorLike sQ) {a b : Nat}
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b) (ha : a < 5) (hb : b < 5)
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (honlyQ : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = T)
    (hops : ((C.getD T GATE_DEFAULT).lhs = .gate Q ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) ∨
      ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .gate Q)) :
    False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 5 (by omega)
  obtain ⟨α, β, γ, hfG⟩ := h.andG
  obtain ⟨αT, βT, γT, hfT⟩ := h.mx.tv_and
  have hT := h.mx.tv_lt
  have hQT : Q < T := gate_operand_lt hwf hT (by
    rcases hops with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2)
  have hQG : Q ≠ G := fun he => by
    rw [he, hfG] at hfQ
    cases hfQ
  obtain ⟨bG, _, hbG, _, _⟩ := h.T_bits hwf hfT hops
  obtain ⟨vx, vy, hv⟩ := and_attains α β γ bG
  have hGval : ∀ v : Nat → Bool, v x = vx → v y = vy →
      (runCircuitAux v [] C).getD G false = bG := by
    intro v hvx hvy
    rw [gate_value hwf h.hG v, hfG, h.lhsG, h.rhsG]
    show evalGate _ (v x) (v y) = _
    rw [hvx, hvy]
    exact hv
  have deg2 : ∀ e e', KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) e e' → e < 5 →
      2 ≤ inpOutDeg C e := by
    intro e e' hQe he
    apply Classical.byContradiction
    intro h2
    have h1 : inpOutDeg C e = 1 := by
      have := inputs_live_of_lengthMinimal hmin hprof e he
      omega
    exact input_blocker_false r hwf hmin.computes e he (fun q => q = Q) T hT αT βT γT bG hfT G
      hbG (fun q hq hread => by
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
    exact KnuthMixedReaders.five_pair_readers_false r hδ C hmin hlen ha hb hab hQ hSa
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
    KnuthMixedReaders.exists_pair_last (k := 3) hmin (by omega : a < 3 + 2)
      (by omega : b < 3 + 2) hab
  have hσb4 : σ b = 4 := hσb
  have hgetD : ∀ p, p < C.length →
      D.getD p GATE_DEFAULT = relabelGate σ (C.getD p GATE_DEFAULT) := by
    intro p hp
    rw [getD_eq_get_of_lt D p (by omega), getD_eq_get_of_lt C p hp, dget p hp (by omega)]
  have hQD : KnuthMixedReaders.ReadsPair (D.getD Q GATE_DEFAULT) 3 4 := by
    rw [hgetD Q hQ]
    have := hQr.relabel σ
    rwa [hσa, hσb4] at this
  have hcfg : AndOverPair C Q G T :=
    ⟨hQ, h.hG, hT, ⟨sQ, hfQ⟩, ⟨αT, βT, γT, hfT⟩, hops, h.mx.tv_only⟩
  exact disjoint_fix_last r dmin (fun hw => KnuthMixedReaders.five_no_menu r hδ hlen (dback hw))
    (hcfg.transport σ dlen hgetD) hQD hQG (by omega)
    (by rw [hgetD Sa hSa]; exact KnuthMixedReaders.relabel_reads_inp hσa hSar) (by omega)
    (by rw [hgetD Sb hSb]; exact KnuthMixedReaders.relabel_reads_inp hσb4 hSbr)
    hSaQ hSbQ hSab hSaG hSbG

/-- **§7.3.** The fragment `T = AND(G, Q)` with a private input XOR `Q` is
impossible: the same pair as `G`, one shared input (`cut_false`) or none
(`disjoint_false`). -/
theorem final_false (r : Nat) (hδ : (5 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 5) C)
    (hlen : C.length ≤ 9) (h : InputAnd C G x y Sx Sy T) {Q : Nat} (hQ : Q < C.length)
    {sQ : Bool} (hfQ : (C.getD Q GATE_DEFAULT).fn = .xorLike sQ) {a b : Nat}
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b) (ha : a < 5) (hb : b < 5)
    (hab : a ≠ b)
    (honlyQ : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = T)
    (hops : ((C.getD T GATE_DEFAULT).lhs = .gate Q ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) ∨
      ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .gate Q)) :
    False := by
  obtain ⟨α, β, γ, hfG⟩ := h.andG
  have hQG : Q ≠ G := fun he => by
    rw [he, hfG] at hfQ
    cases hfQ
  by_cases hsame : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  · refine KnuthMixedReaders.five_pair_readers_false r hδ C hmin hlen h.hx h.hy h.hxy h.hG hQ
      (Ne.symm hQG) (by rw [← getD_ops h.hG]; exact Or.inl ⟨h.lhsG, h.rhsG⟩) ?_
    rw [← getD_ops hQ]
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hQr
      exact hQr
    · rw [h1, h2] at hQr
      exact hQr.symm
  by_cases hax : a = x
  · rw [hax] at hQr
    exact h.cut_false r hδ hmin hlen hQ hfQ (Or.inl ⟨rfl, rfl⟩) hQr hb
      (fun he => hab (hax.trans he.symm)) (fun he => hsame (Or.inl ⟨hax, he⟩)) honlyQ hops
  by_cases hay : a = y
  · rw [hay] at hQr
    exact h.cut_false r hδ hmin hlen hQ hfQ (Or.inr ⟨rfl, rfl⟩) hQr hb
      (fun he => hsame (Or.inr ⟨hay, he⟩)) (fun he => hab (hay.trans he.symm)) honlyQ hops
  by_cases hbx : b = x
  · rw [hbx] at hQr
    exact h.cut_false r hδ hmin hlen hQ hfQ (Or.inl ⟨rfl, rfl⟩) hQr.symm ha hax hay honlyQ hops
  by_cases hby : b = y
  · rw [hby] at hQr
    exact h.cut_false r hδ hmin hlen hQ hfQ (Or.inr ⟨rfl, rfl⟩) hQr.symm ha hax hay honlyQ hops
  exact h.disjoint_false r hδ hmin hlen hQ hfQ hQr ha hb hab hax hay hbx hby honlyQ hops

/-- The input AND `G` is not the second operand of the reader of the farthest
input XOR: that reader is `T`, and the fragment `T = AND(G, Q)` is impossible. -/
theorem not_sibling (r : Nat) (hδ : (5 + r) % 3 ≠ 0) (hmin : LengthMinimalFor (MOD 3 r 5) C)
    (hlen : C.length ≤ 9) (h : InputAnd C G x y Sx Sy T) :
    ∀ Q R H : Nat, ∀ (s a' b' cc : Bool) (a b i j : Nat),
      Q < C.length → R < C.length → H < C.length →
      (C.getD Q GATE_DEFAULT).fn = .xorLike s →
      KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b → a < 5 → b < 5 → a ≠ b →
      (∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = H) →
      (C.getD R GATE_DEFAULT).fn = .andLike a' b' cc →
      (C.getD R GATE_DEFAULT).lhs = .inp i → (C.getD R GATE_DEFAULT).rhs = .inp j →
      (((C.getD H GATE_DEFAULT).lhs = .gate Q ∧ (C.getD H GATE_DEFAULT).rhs = .gate R) ∨
        ((C.getD H GATE_DEFAULT).lhs = .gate R ∧ (C.getD H GATE_DEFAULT).rhs = .gate Q)) →
      False := by
  intro Q R H s a' b' cc a b i j hQ hR hH hfQ hQr ha hb hab honlyQ hfR hlR _ hops
  obtain ⟨U, _, hTops⟩ := h.T_second r hδ hmin hlen
  have hRG := h.input_and_eq hTops hR hfR hlR
  rw [hRG] at hops
  have hHT : H = T := h.mx.tv_only H hH (by
    rcases hops with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact KnuthCritical.refsGateB_of_rhs h2
    · exact KnuthCritical.refsGateB_of_lhs h1)
  rw [hHT] at hops honlyQ
  exact h.final_false r hδ hmin hlen hQ hfQ hQr ha hb hab honlyQ hops

end InputAnd

theorem branch_Ia (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) {G x y : Nat}
    (hG : G < C.length) {α β γ : Bool} (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ)
    (hl : (C.getD G GATE_DEFAULT).lhs = .inp x) (hr : (C.getD G GATE_DEFAULT).rhs = .inp y) :
    False := by
  obtain ⟨Sx, Sy, T, h⟩ := inputAnd_exists r hδ hmin hlen hG hfG hl hr
  exact height_lemma_of r hδ hmin hlen (h.not_farthest r hδ hmin hlen)
    (h.not_sibling r hδ hmin hlen) (h.no_chain r hδ hmin hlen) (h.no_pair r hδ hmin hlen)
    (fun _ _ _ _ _ _ hcfg hQr hRr hz ha hb hza hzb hab =>
      no_intersecting_pair r hδ hmin hlen hcfg hQr hRr hz ha hb hza hzb hab)
    (fun _ _ _ _ _ _ _ hcfg hQr hRr ha hb hc hd hab hcd hac had hbc hbd =>
      no_disjoint_pair r hδ hmin hlen hcfg hQr hRr ha hb hc hd hab hcd hac had hbc hbd)

end KnuthInputAndBranch
