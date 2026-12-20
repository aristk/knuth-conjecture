import KnuthConjecture.Small.KnuthSixHeight

set_option autoImplicit false
namespace KnuthSix
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

theorem gateOutDeg_fix5 (C : Circuit) (bb : Bool) (k : Nat) :
    gateOutDeg (fixInput 5 bb C) k = gateOutDeg C k := by
  rw [← gateReaders_length, ← gateReaders_length]
  exact congrArg List.length (gateReaders_map C k _ (fun gd => refsGateB_fixInputGate 5 bb gd k))

/-- **Exact remainder.** Fixing input 5 of `C` at `bb` and deleting the
positions `S` leaves the critical nine-gate circuit `d` (`CritAt 4 1`); `π`
maps the survivors (`GraphTracked`), and the kinds are counted exactly. -/
structure ExactRem (C : Circuit) (bb : Bool) (S : List Nat) (d : Circuit)
    (π : Nat → Nat) : Prop where
  wfC : WFFrom 0 C
  S_lt : ∀ q ∈ S, q < C.length
  crit : KnuthCritGeneral.CritAt 4 1 d
  graph : GraphTracked (fixInput 5 bb C) S d π
  acount : Acount d + kin true C S = Acount C
  xcount : Xcount d + kin false C S = Xcount C

/-- **Exact remainder through an intermediate circuit**, the six-input form of
`KnuthCritTransfer.critRemainder_of_intermediate`. At threshold 4, three
positions of `S` that are `LocalDegen` in `c0` are deleted exactly. The
remainder computes `MOD₃^{5,r+2b}` in nine gates, and `K(5, r + 2b) = 9`
forces the residue 1. -/
theorem exactRem_of_intermediate (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) (bb : Bool)
    (hthr : fixThr 6 r bb = 4) {c0 : Circuit} (hwf0 : WFFrom 0 c0)
    (hcomp0 : ∀ x, circuitOutput c0 x = MOD 3 (r + 2 * bn bb) 5 x)
    (hlen0 : c0.length = C.length) {S : List Nat}
    (hsame : ∀ q, q < C.length → q ∉ S →
      c0.getD q GATE_DEFAULT = fixInputGate 5 bb (C.getD q GATE_DEFAULT))
    (hrefs : ∀ p ∈ S, ∀ k, refsGateB (c0.getD p GATE_DEFAULT) k = true →
      refsGateB (C.getD p GATE_DEFAULT) k = true)
    (hnd : S.Nodup) (hS3 : 3 ≤ S.length) (hS : ∀ q ∈ S, q < C.length ∧ LocalDegen c0 q) :
    S.length = 3 ∧ ∃ d π, ExactRem C bb S d π := by
  have hC12 := six_length_eq r hδ hmin hlen
  obtain ⟨d, hdwf, hdcomp, hdlen, _, _, hexact⟩ :=
    shorten_graph_exact (MOD3_not_const _ 5 (by omega)) (MOD3_not_proj _ 5 (by omega))
      hwf0 hcomp0 hnd (fun q hq => ⟨by rw [hlen0]; exact (hS q hq).1, (hS q hq).2⟩)
  have hK6 : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  have hK : knuthK 5 (r + 2 * bn bb) + 4 = 13 := by
    have h := knuthK_fix 5 r bb (by omega)
    simp only [Nat.reduceAdd] at h
    rw [hthr, hK6] at h
    exact h
  have hlow := KnuthFiveExact.kLower_five (r + 2 * bn bb) d hdwf hdcomp
  rw [hlen0] at hdlen
  have hd9 : d.length = 9 := by omega
  have hS3' : S.length = 3 := by omega
  obtain ⟨hA', hX', π, hG⟩ := hexact (by rw [hlen0]; omega)
  have hres : (r + 2 * bn bb) % 3 = 1 := by
    have h9 : knuthK 5 (r + 2 * bn bb) = 9 := by omega
    unfold knuthK knuthDelta at h9
    split at h9 <;> omega
  have hSlt : ∀ q ∈ S, q < C.length := fun q hq => (hS q hq).1
  have hcnt := fun b => kcount_add_kin b hlen0 hnd hSlt (fun q hq hqS => by
    rw [hsame q hq hqS]
    rfl)
  have hK51 : knuthK 5 1 = 9 := rfl
  have hdmin : LengthMinimalFor (MOD 3 1 5) d :=
    ⟨hdwf, fun x => by rw [hdcomp, MOD_mod_residue, hres], fun E hEw hEc => by
      have hb := KnuthFiveExact.kLower_five 1 E hEw hEc
      omega⟩
  refine ⟨hS3', d, π, ⟨hmin.wf, hSlt,
    ⟨by omega, by omega, hdmin, by omega, KnuthMenu.kLower_four⟩,
    graphTracked_congr hG (by rw [hlen0, fixInput_length])
      (fun q hq hqS => by
        rw [fixInput_length] at hq
        rw [hsame q hq hqS, fix5_getD bb hq])
      (fun p hp k hk => by
        rw [fix5_getD bb (hSlt p hp), KnuthMenuLemmas.refsGateB_fixInputGate]
        exact hrefs p hp k hk), ?_, ?_⟩⟩
  · have h1 := hcnt true
    rw [kcount_true, kcount_true] at h1
    omega
  · have h1 := hcnt false
    rw [kcount_false, kcount_false] at h1
    omega

namespace ExactRem
variable {C : Circuit} {bb : Bool} {S : List Nat} {d : Circuit} {π : Nat → Nat}

theorem lt (h : ExactRem C bb S d π) {q : Nat} (hq : q < C.length) (hqS : q ∉ S) :
    π q < d.length :=
  h.graph.1 q (by rw [fixInput_length]; exact hq) hqS

theorem mono (h : ExactRem C bb S d π) {q q' : Nat} (hqS : q ∉ S) (hq'S : q' ∉ S)
    (hlt : q < q') (hq' : q' < C.length) : π q < π q' :=
  h.graph.2.1 q q' hqS hq'S hlt (by rw [fixInput_length]; exact hq')

theorem inj (h : ExactRem C bb S d π) {q q' : Nat} (hq : q < C.length)
    (hq' : q' < C.length) (hqS : q ∉ S) (hq'S : q' ∉ S) (he : π q = π q') : q = q' := by
  rcases Nat.lt_trichotomy q q' with hlt | heq | hgt
  · have := h.mono hqS hq'S hlt hq'
    omega
  · exact heq
  · have := h.mono hq'S hqS hgt hq
    omega

theorem survives (h : ExactRem C bb S d π) {q : Nat} (hq : q < C.length) (hqS : q ∉ S) :
    Survives (fixInputGate 5 bb (C.getD q GATE_DEFAULT)) (d.getD (π q) GATE_DEFAULT) := by
  have := h.graph.2.2.1 q (by rw [fixInput_length]; exact hq) hqS
  rwa [fix5_getD bb hq] at this

/-- A survivor keeps its kind. -/
theorem kind (h : ExactRem C bb S d π) {q : Nat} (hq : q < C.length) (hqS : q ∉ S) :
    isAndFn (d.getD (π q) GATE_DEFAULT).fn = isAndFn (C.getD q GATE_DEFAULT).fn :=
  (h.survives hq hqS).1

theorem xor_at (h : ExactRem C bb S d π) {q : Nat} (hq : q < C.length) (hqS : q ∉ S)
    {s : Bool} (hfq : (C.getD q GATE_DEFAULT).fn = .xorLike s) :
    ∃ s', (d.getD (π q) GATE_DEFAULT).fn = .xorLike s' := by
  have hk := h.kind hq hqS
  rw [hfq] at hk
  exact xor_of_isAndFn hk

theorem inp_lhs (h : ExactRem C bb S d π) {q : Nat} (hq : q < C.length) (hqS : q ∉ S)
    {i : Nat} (hi : i ≠ 5) (hl : (C.getD q GATE_DEFAULT).lhs = .inp i) :
    (d.getD (π q) GATE_DEFAULT).lhs = .inp i := by
  apply (h.survives hq hqS).2.1 i
  show fixInputWire 5 bb (C.getD q GATE_DEFAULT).lhs = .inp i
  rw [hl]
  simp [fixInputWire, hi]

theorem inp_rhs (h : ExactRem C bb S d π) {q : Nat} (hq : q < C.length) (hqS : q ∉ S)
    {i : Nat} (hi : i ≠ 5) (hr : (C.getD q GATE_DEFAULT).rhs = .inp i) :
    (d.getD (π q) GATE_DEFAULT).rhs = .inp i := by
  apply (h.survives hq hqS).2.2 i
  show fixInputWire 5 bb (C.getD q GATE_DEFAULT).rhs = .inp i
  rw [hr]
  simp [fixInputWire, hi]

theorem gate_lhs (h : ExactRem C bb S d π) {q k : Nat} (hq : q < C.length) (hqS : q ∉ S)
    (hkS : k ∉ S) (hl : (C.getD q GATE_DEFAULT).lhs = .gate k) :
    (d.getD (π q) GATE_DEFAULT).lhs = .gate (π k) := by
  have := (h.graph.2.2.2.1 q k (by rw [fixInput_length]; exact hq) hqS hkS).1
  rw [fix5_getD bb hq] at this
  exact this (by show fixInputWire 5 bb _ = _; rw [hl]; rfl)

theorem gate_rhs (h : ExactRem C bb S d π) {q k : Nat} (hq : q < C.length) (hqS : q ∉ S)
    (hkS : k ∉ S) (hr : (C.getD q GATE_DEFAULT).rhs = .gate k) :
    (d.getD (π q) GATE_DEFAULT).rhs = .gate (π k) := by
  have := (h.graph.2.2.2.1 q k (by rw [fixInput_length]; exact hq) hqS hkS).2
  rw [fix5_getD bb hq] at this
  exact this (by show fixInputWire 5 bb _ = _; rw [hr]; rfl)

theorem refs (h : ExactRem C bb S d π) {q k : Nat} (hq : q < C.length) (hqS : q ∉ S)
    (hkS : k ∉ S) (hr : refsGateB (C.getD q GATE_DEFAULT) k = true) :
    refsGateB (d.getD (π q) GATE_DEFAULT) (π k) = true := by
  rcases reads_of_refsGateB hr with hl | hr'
  · exact KnuthCritical.refsGateB_of_lhs (h.gate_lhs hq hqS hkS hl)
  · exact KnuthCritical.refsGateB_of_rhs (h.gate_rhs hq hqS hkS hr')

/-- A survivor read by no deleted position keeps its number of readers. -/
theorem outDeg (h : ExactRem C bb S d π) {k : Nat} (hk : k < C.length) (hkS : k ∉ S)
    (hno : ∀ p ∈ S, refsGateB (C.getD p GATE_DEFAULT) k = false) :
    gateOutDeg d (π k) = gateOutDeg C k := by
  rw [h.graph.2.2.2.2 k (by rw [fixInput_length]; exact hk) hkS (fun p hp => by
    rw [fix5_getD bb (h.S_lt p hp), KnuthMenuLemmas.refsGateB_fixInputGate]
    exact hno p hp), gateOutDeg_fix5]

/-- **Readers of an image.** If no deleted position reads `k`, every reader of
`π k` in `d` is the image of a reader of `k` in `C`. -/
theorem reader_image (h : ExactRem C bb S d π) {k : Nat} (hk : k < C.length)
    (hkS : k ∉ S) (hno : ∀ p ∈ S, refsGateB (C.getD p GATE_DEFAULT) k = false)
    {t' : Nat} (ht' : t' < d.length)
    (hread : refsGateB (d.getD t' GATE_DEFAULT) (π k) = true) :
    ∃ t, t < C.length ∧ t ∉ S ∧ t' = π t ∧ refsGateB (C.getD t GATE_DEFAULT) k = true := by
  apply Classical.byContradiction
  intro hne
  have hsurv : ∀ t ∈ gateReaders C k,
      t < C.length ∧ t ∉ S ∧ refsGateB (C.getD t GATE_DEFAULT) k = true := by
    intro t ht
    obtain ⟨htl, hr⟩ := List.mem_filter.mp ht
    refine ⟨List.mem_range.mp htl, fun htS => ?_, hr⟩
    rw [hno t htS] at hr
    cases hr
  have hsub : ∀ z ∈ t' :: (gateReaders C k).map π, z ∈ gateReaders d (π k) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr ht', hread⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
      obtain ⟨htl, htS, hr⟩ := hsurv t ht
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (h.lt htl htS), h.refs htl htS hkS hr⟩
  have hnd : (t' :: (gateReaders C k).map π).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hz
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
      obtain ⟨htl, htS, hr⟩ := hsurv t ht
      exact hne ⟨t, htl, htS, rfl, hr⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem (R := fun a b : Nat => a ≠ b) _
        (List.nodup_range.filter _)
      intro x y hx hy hxy hπ
      exact hxy (h.inj (hsurv x hx).1 (hsurv y hy).1 (hsurv x hx).2.1 (hsurv y hy).2.1 hπ)
  have hle := L4R9ListCore.nodup_subset_length_le _ _ hnd hsub
  rw [List.length_cons, List.length_map, gateReaders_length, gateReaders_length,
    h.outDeg hk hkS hno] at hle
  omega

/-- A gate read only by the survivor `p` has image read only by `π p`. -/
theorem only_reader_image (h : ExactRem C bb S d π) {q p : Nat} (hq : q < C.length)
    (hqS : q ∉ S) (hpS : p ∉ S)
    (honly : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) q = true → t = p) :
    ∀ t', t' < d.length → refsGateB (d.getD t' GATE_DEFAULT) (π q) = true → t' = π p := by
  intro t' ht' hr
  have hno : ∀ s ∈ S, refsGateB (C.getD s GATE_DEFAULT) q = false := by
    intro s hs
    cases hsq : refsGateB (C.getD s GATE_DEFAULT) q
    · rfl
    · have := honly s (h.S_lt s hs) hsq
      subst this
      exact absurd hs hpS
  obtain ⟨t, ht, _, rfl, hrt⟩ := h.reader_image hq hqS hno ht' hr
  rw [honly t ht hrt]

/-- **F2 transferred, chain.** A private chain of `C` on leaves other than 5
that avoids `S` survives into the critical remainder. -/
theorem no_chain (h : ExactRem C bb S d π) {q p a b c : Nat} (hch : ChainAt C q p a b c)
    (hqS : q ∉ S) (hpS : p ∉ S) (ha : a ≠ 5) (hb : b ≠ 5) (hc : c ≠ 5) : False := by
  obtain ⟨hq, hp, ⟨s, hfq⟩, hlq, hrq, ⟨s', hfp⟩, hpq, honly⟩ := hch
  obtain ⟨t, hft⟩ := h.xor_at hq hqS hfq
  obtain ⟨t', hft'⟩ := h.xor_at hp hpS hfp
  refine KnuthF2Six.chain_false_crit (c := c) h.crit (h.lt hp hpS) hft (h.inp_lhs hq hqS ha hlq)
    (h.inp_rhs hq hqS hb hrq) hft' ?_ (h.only_reader_image hq hqS hpS honly)
  rcases hpq with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact Or.inl ⟨h.gate_lhs hp hpS hqS hl, h.inp_rhs hp hpS hc hr⟩
  · exact Or.inr ⟨h.inp_lhs hp hpS hc hl, h.gate_rhs hp hpS hqS hr⟩

/-- An input XOR on leaves other than 5 keeps its leaves in the remainder. -/
theorem input_leaves (h : ExactRem C bb S d π) {q a b : Nat} (hq : q < C.length)
    (hqS : q ∉ S) (ha : a ≠ 5) (hb : b ≠ 5)
    (hqr : KnuthMixedReaders.ReadsPair (C.getD q GATE_DEFAULT) a b) :
    ∃ a' b', (d.getD (π q) GATE_DEFAULT).lhs = .inp a' ∧
      (d.getD (π q) GATE_DEFAULT).rhs = .inp b' := by
  rcases hqr with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact ⟨a, b, h.inp_lhs hq hqS ha hl, h.inp_rhs hq hqS hb hr⟩
  · exact ⟨b, a, h.inp_lhs hq hqS hb hl, h.inp_rhs hq hqS ha hr⟩

/-- **F2 transferred, pair.** A private pair of input XORs of `C` on leaves
other than 5 that avoids `S` survives into the critical remainder. -/
theorem no_pair (h : ExactRem C bb S d π) {p q q' a b c e : Nat} (hpr : PairAt C p q q')
    (hqr : KnuthMixedReaders.ReadsPair (C.getD q GATE_DEFAULT) a b)
    (hq'r : KnuthMixedReaders.ReadsPair (C.getD q' GATE_DEFAULT) c e)
    (hpS : p ∉ S) (hqS : q ∉ S) (hq'S : q' ∉ S)
    (ha : a ≠ 5) (hb : b ≠ 5) (hc : c ≠ 5) (he : e ≠ 5) : False := by
  obtain ⟨hp, ⟨s, hfp⟩, hl, hr, ⟨sq, hfq⟩, ⟨sq', hfq'⟩, honly, honly'⟩ := hpr
  have hq : q < C.length := by
    have := gate_operand_lt h.wfC hp (Or.inl hl)
    omega
  have hq' : q' < C.length := by
    have := gate_operand_lt h.wfC hp (Or.inr hr)
    omega
  obtain ⟨t, hft⟩ := h.xor_at hp hpS hfp
  obtain ⟨tq, hftq⟩ := h.xor_at hq hqS hfq
  obtain ⟨tq', hftq'⟩ := h.xor_at hq' hq'S hfq'
  obtain ⟨a', b', hla, hrb⟩ := h.input_leaves hq hqS ha hb hqr
  obtain ⟨c', e', hlc, hre⟩ := h.input_leaves hq' hq'S hc he hq'r
  exact KnuthF2Six.pair_false_crit h.crit (h.lt hp hpS) hft (h.gate_lhs hp hpS hqS hl)
    (h.gate_rhs hp hpS hq'S hr) hftq hla hrb hftq' hlc hre
    (h.only_reader_image hq hqS hpS honly) (h.only_reader_image hq' hq'S hpS honly')

end ExactRem

/-- **Branch (III) at input 5.** Input 5 is read once, by the AND `M`, whose
other operand is the gate `U`, and no AND gate reads two inputs. `U` is
private, so the blocking bit is the expensive one and `M` is private; with its
reader `T`, fixing input 5 and constifying `M, U` leaves an exact remainder
without `U, M, T`. A private chain or pair of input XORs avoids `U, M, T` and
input 5: its root is not `U`, since then one of its children dies with `U`
(four deletions). F2 then excludes it, and the height lemma applies. -/
theorem branch_III_at5 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {D : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) D) (hlen : D.length ≤ 12)
    (hnoAND : ∀ g, g < D.length → ∀ (a b cc : Bool) (i j : Nat),
      (D.getD g GATE_DEFAULT).fn = .andLike a b cc →
      (D.getD g GATE_DEFAULT).lhs = .inp i → (D.getD g GATE_DEFAULT).rhs = .inp j → False)
    (hdeg5 : inpOutDeg D 5 = 1) {M U : Nat} (hM : M < D.length) {α β γ bb bU : Bool}
    (hfM : (D.getD M GATE_DEFAULT).fn = .andLike α β γ)
    (hbb : ((D.getD M GATE_DEFAULT).lhs = .inp 5 ∧ bb = α) ∨
      ((D.getD M GATE_DEFAULT).rhs = .inp 5 ∧ bb = β))
    (hMU : ((D.getD M GATE_DEFAULT).lhs = .gate U ∧ bU = α) ∨
      ((D.getD M GATE_DEFAULT).rhs = .gate U ∧ bU = β)) : False := by
  have hwf := hmin.wf
  have hno := six_no_menu r hδ hlen
  have hM5 : (D.getD M GATE_DEFAULT).lhs = .inp 5 ∨ (D.getD M GATE_DEFAULT).rhs = .inp 5 := by
    rcases hbb with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hMUr : (D.getD M GATE_DEFAULT).lhs = .gate U ∨ (D.getD M GATE_DEFAULT).rhs = .gate U := by
    rcases hMU with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hUM : U < M := gate_operand_lt hwf hM hMUr
  have hU : U < D.length := by omega
  have refs_of_get : ∀ q (hq : q < D.length) k,
      ((D.get ⟨q, hq⟩).lhs = .gate k ∨ (D.get ⟨q, hq⟩).rhs = .gate k) →
      refsGateB (D.getD q GATE_DEFAULT) k = true := by
    intro q hq k h
    rw [getD_ops hq]
    rcases h with h | h
    · exact KnuthCritical.refsGateB_of_lhs h
    · exact KnuthCritical.refsGateB_of_rhs h
  have hfM' : (D.get ⟨M, hM⟩).fn = .andLike α β γ := by rw [← getD_ops hM]; exact hfM
  have hbb' : ((D.get ⟨M, hM⟩).lhs = .inp 5 ∧ bb = α) ∨
      ((D.get ⟨M, hM⟩).rhs = .inp 5 ∧ bb = β) := by rw [← getD_ops hM]; exact hbb
  have hMU' : (D.get ⟨M, hM⟩).lhs = .gate U ∨ (D.get ⟨M, hM⟩).rhs = .gate U := by
    rw [← getD_ops hM]; exact hMUr
  -- `U` is private; the blocking bit is the expensive one; `M` is private.
  have hUdeg : gateOutDeg D U = 1 := by
    have h1 := KnuthOutputGuard.deg_one_and_operand_private 6 r (by omega) hmin 5 (by omega)
      hdeg5 M hM α β γ hfM U bU hM5 hMU
    have h2 := gates_live_of_lengthMinimal hmin U (by omega)
    omega
  have hthr : fixThr 6 r bb = 4 := by
    have h34 : fixThr 6 r bb = 3 ∨ fixThr 6 r bb = 4 := by
      have hd : knuthDelta 6 r = 0 := by simp [knuthDelta, hδ]
      unfold fixThr
      rw [hd]
      split <;> omega
    rcases h34 with h3 | h4
    · exact (hno (KnuthDeadOperand.cheap_blocked_private_operand_witness (m := 5) (by omega)
        hmin M hM α β γ bb hfM' hbb' (by show fixThr 6 r bb ≤ 3; omega) U hU hMU' hUdeg)).elim
    · exact h4
  obtain ⟨hP, hkeep, _, hMint⟩ := KnuthDeadOperand.blocked_private_setup (m := 5) hmin
    (by omega) M hM α β γ bb hfM' hbb' U hU hMU' hUdeg
  have hMdeg : gateOutDeg D M = 1 := by
    have h1 := gates_live_of_lengthMinimal hmin M hMint
    by_cases h2 : 2 ≤ gateOutDeg D M
    · exact (hno (KnuthDeadOperand.branching_blocked_private_operand_witness (m := 5) (by omega)
        hmin M hM α β γ bb hfM' hbb' h2 U hU hMU' hUdeg)).elim
    · omega
  obtain ⟨T, hT, hTM⟩ := exists_reader_of_pos (by omega : 0 < gateOutDeg D M)
  have hMT : M < T := gate_operand_lt hwf hT (reads_of_refsGateB hTM)
  have honlyU := KnuthCritical.only_reader (Nat.le_of_eq hUdeg) hM (by
    rcases hMUr with h | h
    · exact KnuthCritical.refsGateB_of_lhs h
    · exact KnuthCritical.refsGateB_of_rhs h)
  have h5only : ∀ q, q < D.length →
      ((D.getD q GATE_DEFAULT).lhs = .inp 5 ∨ (D.getD q GATE_DEFAULT).rhs = .inp 5) → q = M := by
    intro q hq hread
    apply Classical.byContradiction
    intro hqM
    have := KnuthInputAND.only_reader_getD hdeg5 hM hM5 q hq hqM
    rw [refsInpB_of_reads hread] at this
    cases this
  -- Fixing input 5 at `bb` makes `M` constant.
  have hwf1 : WFFrom 0 (fixInput 5 bb D) := WFFrom_fixInput 0 5 bb D hwf
  let val : Nat → Bool := fun q => if q = M then γ else false
  have hP' : KnuthConstify.Admissible [M, U] val (fixInput 5 bb D) := hP
  have hkeep' : KnuthConstify.Keep [M, U] val (fixInput 5 bb D) (D.length - 1) := hkeep
  have cM : ∀ x, (runCircuitAux x [] (fixInput 5 bb D)).getD M false = γ :=
    blocked_const hwf M hM α β γ hfM' (by
      rcases hbb' with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl ⟨h, trivial⟩
      · exact Or.inr h) bb hbb'
  -- A private child of `U` would die with it: four deletions.
  have deadChild : ∀ g, g < D.length →
      ((D.getD U GATE_DEFAULT).lhs = .gate g ∨ (D.getD U GATE_DEFAULT).rhs = .gate g) →
      (∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) g = true → t = U) → False := by
    intro g hg hUg honlyg
    have hgU : g < U := gate_operand_lt hwf hU hUg
    apply hno
    refine KnuthDeadOperand.fix_constify_witness (m := 5) (by omega) hwf hmin.computes bb
      [M, U, g] val ?_ ?_ (by omega) ?_ [T] ?_ ?_ ?_
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp | hp
      · left
        intro x
        rw [hp, cM x]
        simp [val]
      · right
        intro q hq hread
        have hq' : q < D.length := by simpa using hq
        rw [hp] at hread
        rw [honlyU q hq' (refs_of_get q hq' U (KnuthDeadOperand.reads_gate_of_fix bb hq' hread))]
        simp
      · right
        intro q hq hread
        have hq' : q < D.length := by simpa using hq
        rw [hp] at hread
        rw [honlyg q hq' (refs_of_get q hq' g (KnuthDeadOperand.reads_gate_of_fix bb hq' hread))]
        simp
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      omega
    · left
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp
      omega
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [hq]
      exact ⟨hT, KnuthConstify.constify_degen_reader val hwf1 (by simpa using hM) (by simp)
        (by simpa using hT) (by simp; omega)
        (KnuthMixedReaders.fix_reads_gate bb hT (KnuthMixedReaders.reads_gate_of_refs hT hTM))⟩
    · show fixThr 6 r bb ≤ _
      simp only [List.length_cons, List.length_nil]
      omega
  -- The exact remainder without `U, M, T`.
  have hwf0 : WFFrom 0 (KnuthConstify.constify [M, U] val (fixInput 5 bb D)) :=
    KnuthConstify.WFFrom_constify _ _ _ hwf1
  have hcomp0 : ∀ x, circuitOutput (KnuthConstify.constify [M, U] val (fixInput 5 bb D)) x =
      MOD 3 (r + 2 * bn bb) 5 x := by
    intro x
    rw [KnuthConstify.constify_output hwf1 hP' (by rw [fixInput_length]; omega)
      (by rw [fixInput_length]; exact hkeep') x, circuitOutput_fixInput, hmin.computes,
      MOD_fixLast]
  have hTP : T ∉ [M, U] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  obtain ⟨_, d, π, hR⟩ := exactRem_of_intermediate r hδ hmin hlen bb hthr hwf0 hcomp0
    (by rw [KnuthConstify.constify_length, fixInput_length]) (S := [U, M, T])
    (fun q hq hqS => by
      rw [constify_getD_not_mem val _ (by rw [fixInput_length]; exact hq) (fun h => hqS (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        omega)), fix5_getD bb hq])
    (fun p hp k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      by_cases hpP : p ∈ [M, U]
      · have hpl : p < D.length := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpP
          omega
        rw [constify_getD_mem val _ (by rw [fixInput_length]; exact hpl) hpP] at hk
        simp [KnuthConstify.constGate, refsGateB] at hk
      · have hpl : p < D.length := by omega
        rwa [constify_getD_not_mem val _ (by rw [fixInput_length]; exact hpl) hpP,
          fix5_getD bb hpl, KnuthMenuLemmas.refsGateB_fixInputGate] at hk)
    (by simp; omega) (by simp)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with hq | hq | hq <;> rw [hq]
      · exact ⟨hU, Or.inl ⟨val U, KnuthConstify.constify_value_mem val hwf1 (by simpa using hU)
          (by simp)⟩⟩
      · exact ⟨hM, Or.inl ⟨val M, KnuthConstify.constify_value_mem val hwf1 (by simpa using hM)
          (by simp)⟩⟩
      · refine ⟨hT, localDegen_of_reads_const hwf0 (by simpa using hT) (val M)
          (KnuthConstify.constify_value_mem val hwf1 (by simpa using hM) (by simp)) ?_⟩
        rw [constify_getD_not_mem val _ (by rw [fixInput_length]; exact hT) hTP, fix5_getD bb hT]
        rcases reads_of_refsGateB hTM with h | h
        · left
          show fixInputWire 5 bb _ = _
          rw [h]
          rfl
        · right
          show fixInputWire 5 bb _ = _
          rw [h]
          rfl)
  -- Private chains and pairs of input XORs avoid `U, M, T` and input 5.
  have hSnot : ∀ q, q ≠ U → q ≠ M → q ≠ T → q ∉ [U, M, T] := by
    intro q h1 h2 h3
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h1, h2, h3⟩
  have xor_ne_M : ∀ q s, (D.getD q GATE_DEFAULT).fn = .xorLike s → q ≠ M := by
    intro q s hq he
    rw [he, hfM] at hq
    cases hq
  have ne_T_of_inputs : ∀ q a b, KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) a b →
      q ≠ T := by
    intro q a b hq he
    rw [he] at hq
    rcases reads_of_refsGateB hTM with h | h <;> rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
    · rw [h2] at h; cases h
  have leaves_ne5 : ∀ q s a b, q < D.length → (D.getD q GATE_DEFAULT).fn = .xorLike s →
      KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) a b → a ≠ 5 ∧ b ≠ 5 := by
    intro q s a b hq hfq hqr
    have hqM := xor_ne_M q s hfq
    refine ⟨fun h => hqM (h5only q hq ?_), fun h => hqM (h5only q hq ?_)⟩
    · rcases hqr with ⟨hl, _⟩ | ⟨_, hr⟩
      · exact Or.inl (by rw [hl, h])
      · exact Or.inr (by rw [hr, h])
    · rcases hqr with ⟨_, hr⟩ | ⟨hl, _⟩
      · exact Or.inr (by rw [hr, h])
      · exact Or.inl (by rw [hl, h])
  have hnoChain : ∀ q p a b c, ¬ ChainAt D q p a b c := by
    intro q p a b c hch
    obtain ⟨hq, hp, ⟨s, hfq⟩, hlq, hrq, ⟨s', hfp⟩, hpq, honly⟩ := id hch
    have hqM := xor_ne_M q s hfq
    have hpM := xor_ne_M p s' hfp
    have ha5 : a ≠ 5 := fun h => hqM (h5only q hq (Or.inl (by rw [hlq, h])))
    have hb5 : b ≠ 5 := fun h => hqM (h5only q hq (Or.inr (by rw [hrq, h])))
    have hc5 : c ≠ 5 := by
      intro h
      apply hpM
      apply h5only p hp
      rcases hpq with ⟨_, hr⟩ | ⟨hl, _⟩
      · exact Or.inr (by rw [hr, h])
      · exact Or.inl (by rw [hl, h])
    have hpq' : (D.getD p GATE_DEFAULT).lhs = .gate q ∨ (D.getD p GATE_DEFAULT).rhs = .gate q := by
      rcases hpq with ⟨hl, _⟩ | ⟨_, hr⟩
      · exact Or.inl hl
      · exact Or.inr hr
    have hqU : q ≠ U := by
      intro he
      apply hpM
      apply honlyU p hp
      rw [← he]
      rcases hpq' with h | h
      · exact KnuthCritical.refsGateB_of_lhs h
      · exact KnuthCritical.refsGateB_of_rhs h
    have hpT : p ≠ T := by
      intro he
      rw [he] at hpq
      rcases reads_of_refsGateB hTM with h | h <;> rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at h
        injection h with h
        exact hqM h
      · rw [h1] at h
        cases h
      · rw [h2] at h
        cases h
      · rw [h2] at h
        injection h with h
        exact hqM h
    have hpU : p ≠ U := fun he =>
      deadChild q hq (by rw [← he]; exact hpq') (fun t ht htq => (honly t ht htq).trans he)
    exact hR.no_chain hch (hSnot q hqU hqM (ne_T_of_inputs q a b (Or.inl ⟨hlq, hrq⟩)))
      (hSnot p hpU hpM hpT) ha5 hb5 hc5
  have hnoPair : ∀ p q q' a b c e, PairAt D p q q' →
      KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) a b →
      KnuthMixedReaders.ReadsPair (D.getD q' GATE_DEFAULT) c e → False := by
    intro p q q' a b c e hpr hqr hq'r
    obtain ⟨hp, ⟨s, hfp⟩, hl, hr, ⟨sq, hfq⟩, ⟨sq', hfq'⟩, honly, _⟩ := id hpr
    have hq : q < D.length := by
      have := gate_operand_lt hwf hp (Or.inl hl)
      omega
    have hq' : q' < D.length := by
      have := gate_operand_lt hwf hp (Or.inr hr)
      omega
    have hpM := xor_ne_M p s hfp
    have hqM := xor_ne_M q sq hfq
    have hq'M := xor_ne_M q' sq' hfq'
    have hpT : p ≠ T := by
      intro he
      rw [he] at hl hr
      rcases reads_of_refsGateB hTM with h | h
      · rw [hl] at h
        injection h with h
        exact hqM h
      · rw [hr] at h
        injection h with h
        exact hq'M h
    have hqU : q ≠ U := fun he =>
      hpM (honlyU p hp (by rw [← he]; exact KnuthCritical.refsGateB_of_lhs hl))
    have hq'U : q' ≠ U := fun he =>
      hpM (honlyU p hp (by rw [← he]; exact KnuthCritical.refsGateB_of_rhs hr))
    have hpU : p ≠ U := fun he =>
      deadChild q hq (by rw [← he]; exact Or.inl hl) (fun t ht htq => (honly t ht htq).trans he)
    obtain ⟨ha5, hb5⟩ := leaves_ne5 q sq a b hq hfq hqr
    obtain ⟨hc5, he5⟩ := leaves_ne5 q' sq' c e hq' hfq' hq'r
    exact hR.no_pair hpr hqr hq'r (hSnot p hpU hpM hpT)
      (hSnot q hqU hqM (ne_T_of_inputs q a b hqr))
      (hSnot q' hq'U hq'M (ne_T_of_inputs q' c e hq'r)) ha5 hb5 hc5 he5
  exact height_lemma r hδ hmin hlen hnoAND hnoChain hnoPair

theorem branch_III (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    (hnomix : ∀ v q q', q < C.length → q' < C.length →
      (∃ s, (C.getD q GATE_DEFAULT).fn = .xorLike s) →
      ((C.getD q GATE_DEFAULT).lhs = .inp v ∨ (C.getD q GATE_DEFAULT).rhs = .inp v) →
      (∃ a b cc, (C.getD q' GATE_DEFAULT).fn = .andLike a b cc) →
      ((C.getD q' GATE_DEFAULT).lhs = .inp v ∨ (C.getD q' GATE_DEFAULT).rhs = .inp v) → False)
    {z M : Nat} (hM : M < C.length) {α β γ : Bool}
    (hfM : (C.getD M GATE_DEFAULT).fn = .andLike α β γ)
    (hzM : (C.getD M GATE_DEFAULT).lhs = .inp z ∨ (C.getD M GATE_DEFAULT).rhs = .inp z) :
    False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
  have hno := six_no_menu r hδ hlen
  have hK : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  have hstr := KnuthGeneral.counterexample_structure_ih (n := 6) (r := r) (by omega) (by omega)
    KnuthGeneral.kBelow_six hmin (by omega)
  have once : ∀ i g, i < 6 → g < C.length →
      (∃ a b cc, (C.getD g GATE_DEFAULT).fn = .andLike a b cc) →
      ((C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) →
      inpOutDeg C i = 1 := by
    intro i g hi hg hand hgi
    rcases hstr.2.2.2.2.1 i hi with h | h
    · exact h
    exfalso
    obtain ⟨a, b, cc, hfg⟩ := hand
    obtain ⟨q, hq, hqg, hqr⟩ :=
      KnuthInputAND.other_input_reader (p := g) (by omega : 2 ≤ inpOutDeg C i)
    rw [← getD_ops hq] at hqr
    obtain ⟨fq, hfq⟩ : ∃ f, (C.getD q GATE_DEFAULT).fn = f := ⟨_, rfl⟩
    cases fq with
    | xorLike s => exact hnomix i q g hq hg ⟨s, hfq⟩ hqr ⟨a, b, cc, hfg⟩ hgi
    | andLike a' b' c' =>
        exact hno (KnuthDoubleBlocked.two_and_readers_witness_at (m := 5) (by omega) hmin i hi
          hq hg hqg (by rw [← getD_ops hq]; exact hqr) (by rw [← getD_ops hg]; exact hgi)
          a' b' c' a b cc (by rw [← getD_ops hq]; exact hfq) (by rw [← getD_ops hg]; exact hfg))
  have hnoAND : ∀ g, g < C.length → ∀ (a b cc : Bool) (i j : Nat),
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      (C.getD g GATE_DEFAULT).lhs = .inp i → (C.getD g GATE_DEFAULT).rhs = .inp j → False := by
    intro g hg a b cc i j hfg hl hr
    have hops := no_extra_input_operand_of_lengthMinimal hmin hprof hg
    have hnd := no_duplicate_operand_of_lengthMinimal hmin hprof hg
    rw [← getD_ops hg] at hops hnd
    have hi : i < 6 := hops.1 i hl
    have hj : j < 6 := hops.2 j hr
    have hij : i ≠ j := fun h => hnd (by rw [hl, hr, h])
    have h1 := once i g hi hg ⟨a, b, cc, hfg⟩ (Or.inl hl)
    have h2 := (KnuthInputAND.direct_and_degrees 6 r (by omega) C hmin hg hi hj hij a b cc hfg
      hl hr).1
    omega
  have hMops := no_extra_input_operand_of_lengthMinimal hmin hprof hM
  have hMc := no_const_operand_of_lengthMinimal hmin hprof hM
  rw [← getD_ops hM] at hMops hMc
  have hz : z < 6 := by
    rcases hzM with h | h
    · exact hMops.1 z h
    · exact hMops.2 z h
  have hz1 := once z M hz hM ⟨α, β, γ, hfM⟩ hzM
  obtain ⟨U, bU, hMU⟩ : ∃ U bU, ((C.getD M GATE_DEFAULT).lhs = .gate U ∧ bU = α) ∨
      ((C.getD M GATE_DEFAULT).rhs = .gate U ∧ bU = β) := by
    rcases hzM with hl | hr
    · obtain ⟨w, hw⟩ : ∃ w, (C.getD M GATE_DEFAULT).rhs = w := ⟨_, rfl⟩
      cases w with
      | const b0 => exact (hMc (Or.inr ⟨b0, hw⟩)).elim
      | inp j => exact (hnoAND M hM α β γ z j hfM hl hw).elim
      | gate k => exact ⟨k, β, Or.inr ⟨hw, rfl⟩⟩
    · obtain ⟨w, hw⟩ : ∃ w, (C.getD M GATE_DEFAULT).lhs = w := ⟨_, rfl⟩
      cases w with
      | const b0 => exact (hMc (Or.inl ⟨b0, hw⟩)).elim
      | inp j => exact (hnoAND M hM α β γ j z hfM hw hr).elim
      | gate k => exact ⟨k, α, Or.inl ⟨hw, rfl⟩⟩
  -- Move `z` onto input 5.
  let σ := swapIdx z 5
  have dmin : LengthMinimalFor (MOD 3 r 6) (relabel σ C) :=
    lengthMinimalFor_of_same_length hmin (WFFrom_relabel σ 0 C hwf)
      (computes_swap r 6 z 5 hz (by omega) C hmin.computes) (relabel_length σ C)
  have hDlen : (relabel σ C).length = C.length := relabel_length σ C
  have hσz : σ z = 5 := swapIdx_self z 5
  have hgetM := relabel_getD σ hM
  obtain ⟨bb, hbbD⟩ : ∃ bb, (((relabel σ C).getD M GATE_DEFAULT).lhs = .inp 5 ∧ bb = α) ∨
      (((relabel σ C).getD M GATE_DEFAULT).rhs = .inp 5 ∧ bb = β) := by
    rw [hgetM]
    rcases hzM with h | h
    · exact ⟨α, Or.inl ⟨by show relabelWire σ _ = _; rw [h]; exact congrArg Wire.inp hσz, rfl⟩⟩
    · exact ⟨β, Or.inr ⟨by show relabelWire σ _ = _; rw [h]; exact congrArg Wire.inp hσz, rfl⟩⟩
  have hMUD : (((relabel σ C).getD M GATE_DEFAULT).lhs = .gate U ∧ bU = α) ∨
      (((relabel σ C).getD M GATE_DEFAULT).rhs = .gate U ∧ bU = β) := by
    rw [hgetM]
    rcases hMU with ⟨h, hb⟩ | ⟨h, hb⟩
    · exact Or.inl ⟨by show relabelWire σ _ = _; rw [h]; rfl, hb⟩
    · exact Or.inr ⟨by show relabelWire σ _ = _; rw [h]; rfl, hb⟩
  refine branch_III_at5 r hδ dmin (by omega) ?_ (by rw [inpOutDeg_swap]; exact hz1)
    (by omega) (by rw [hgetM]; exact hfM) hbbD hMUD
  intro g hg a b cc i j hfg hl hr
  have hgC : g < C.length := by omega
  rw [relabel_getD σ hgC] at hfg hl hr
  obtain ⟨i', hi', _⟩ := relabel_inp_of hl
  obtain ⟨j', hj', _⟩ := relabel_inp_of hr
  exact hnoAND g hgC a b cc i' j' hfg hi' hj'

end KnuthSix
