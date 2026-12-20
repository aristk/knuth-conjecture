import KnuthConjecture.Small.KnuthCritGeneral

set_option autoImplicit false
namespace KnuthMixedGeneral
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritTransfer KnuthGeneral KnuthCritGeneral
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

theorem refsInpB_relabel_swap_to (v k : Nat) (gd : GateDef) :
    refsInpB (relabelGate (swapIdx v k) gd) k = refsInpB gd v := by
  have hw : ∀ w : Wire, (relabelWire (swapIdx v k) w == Wire.inp k) = (w == Wire.inp v) := by
    intro w
    cases w with
    | inp j =>
        simp only [relabelWire]
        by_cases h : j = v
        · simp [h, (swapIdx_eq_right v k v).2 rfl]
        · have : swapIdx v k j ≠ k := fun he => h ((swapIdx_eq_right v k j).1 he)
          rw [Bool.eq_iff_iff]
          simp [beq_iff_eq, h, this]
    | gate q => rfl
    | const b => rfl
  simp only [refsInpB, relabelGate, hw]

/-- **The mixed fixation at the last input** of a counterexample on `m + 2`
inputs. The XOR `sv` and the AND `mv` read input `m + 1`, `tv` is the only
reader of `mv`, and fixing input `m + 1` at the blocking bit `bb` of `mv`
deletes exactly `sv, mv, tv`: the remainder `d` is a critical optimum. -/
structure MixedFixAt (m r : Nat) (C : Circuit) (sv mv tv : Nat) (bb : Bool) (d : Circuit)
    (π : Nat → Nat) : Prop where
  sv_lt : sv < C.length
  mv_lt : mv < C.length
  tv_lt : tv < C.length
  sv_xor : ∃ s, (C.getD sv GATE_DEFAULT).fn = .xorLike s
  mv_and : ∃ a b cc, (C.getD mv GATE_DEFAULT).fn = .andLike a b cc
  sv_reads : refsInpB (C.getD sv GATE_DEFAULT) (m + 1) = true
  mv_reads : refsInpB (C.getD mv GATE_DEFAULT) (m + 1) = true
  readers : ∀ q, q < C.length → refsInpB (C.getD q GATE_DEFAULT) (m + 1) = true →
    q = sv ∨ q = mv
  tv_reads : refsGateB (C.getD tv GATE_DEFAULT) mv = true
  tv_only : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) mv = true → q = tv
  thr : fixThr (m + 2) r bb = 4
  crit : CritAt m (r + 2 * bn bb) d
  graph : GraphTracked (fixInput (m + 1) bb C) [sv, mv, tv] d π

theorem mixedFixAt_exists {m r : Nat} (hm : 3 ≤ m) (hδ : (m + 2 + r) % 3 ≠ 0)
    (hIH : KBelow (m + 2)) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r (m + 2)) C)
    (hlen : C.length < knuthK (m + 2) r) (hdeg : inpOutDeg C (m + 1) = 2)
    {sv mv : Nat} (hsv : sv < C.length) (hmv : mv < C.length)
    {s : Bool} (hfs : (C.getD sv GATE_DEFAULT).fn = .xorLike s)
    (hrs : refsInpB (C.getD sv GATE_DEFAULT) (m + 1) = true) {a b cc : Bool}
    (hfm : (C.getD mv GATE_DEFAULT).fn = .andLike a b cc)
    (hrm : refsInpB (C.getD mv GATE_DEFAULT) (m + 1) = true) :
    ∃ tv bb d π, MixedFixAt m r C sv mv tv bb d π := by
  have hno : ¬ MenuWitness (m + 2) r C := no_menu_ih hIH hlen
  have hstr := counterexample_structure_ih (by omega) hδ hIH hmin hlen
  have hsm : sv ≠ mv := by
    intro he
    rw [he, hfm] at hfs
    cases hfs
  have hreaders : ∀ q, q < C.length → refsInpB (C.getD q GATE_DEFAULT) (m + 1) = true →
      q = sv ∨ q = mv := by
    intro q hq hr
    apply Classical.byContradiction
    intro hne
    have hsub := L4R9ListCore.nodup_subset_length_le [q, sv, mv] (inpReaders C (m + 1))
      (by simp; omega) (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact List.mem_filter.mpr ⟨List.mem_range.mpr hq, hr⟩
        · exact List.mem_filter.mpr ⟨List.mem_range.mpr hsv, hrs⟩
        · exact List.mem_filter.mpr ⟨List.mem_range.mpr hmv, hrm⟩)
    rw [inpReaders_length] at hsub
    simp at hsub
    omega
  have hget := getD_eq_get_of_lt C mv hmv GATE_DEFAULT
  have hfm' : (C.get ⟨mv, hmv⟩).fn = .andLike a b cc := by rw [← hget]; exact hfm
  have hrm' : (C.get ⟨mv, hmv⟩).lhs = .inp (m + 1) ∨ (C.get ⟨mv, hmv⟩).rhs = .inp (m + 1) := by
    rw [← hget]
    exact reads_of_refsInpB hrm
  have hmv1 : gateOutDeg C mv = 1 :=
    KnuthMixedReaders.and_reader_private_at (m := m + 1) (by omega) hmin hno (m + 1) (by omega)
      (by omega) mv hmv a b cc hfm' hrm'
  obtain ⟨tv, htv, htr⟩ := exists_reader_of_pos (by omega : 0 < gateOutDeg C mv)
  have htonly := KnuthCritical.only_reader (Nat.le_of_eq hmv1) htv htr
  obtain ⟨bb, hbb⟩ : ∃ bb, ((C.get ⟨mv, hmv⟩).lhs = .inp (m + 1) ∧ bb = a) ∨
      ((C.get ⟨mv, hmv⟩).rhs = .inp (m + 1) ∧ bb = b) := by
    rcases hrm' with h | h
    · exact ⟨a, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨b, Or.inr ⟨h, rfl⟩⟩
  have hthr : fixThr (m + 2) r bb = 4 := by
    have hd : knuthDelta (m + 2) r = 0 := by simp [knuthDelta, hδ]
    have h34 : fixThr (m + 2) r bb = 3 ∨ fixThr (m + 2) r bb = 4 := by
      unfold fixThr
      rw [hd]
      split <;> omega
    rcases h34 with h3 | h4
    · exact (hno (KnuthBlockedReaders.blocked_two_readers_witness (m := m + 1) (by omega) hmin
        (by omega) mv hmv a b cc bb hfm' hbb (by show fixThr (m + 2) r bb ≤ 3; omega))).elim
    · exact h4
  have hconst := blocked_const hmin.wf mv hmv a b cc hfm'
    (by rcases hbb with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl ⟨h, trivial⟩; exact Or.inr h) bb hbb
  have hwf1 := WFFrom_fixInput 0 (m + 1) bb C hmin.wf
  have htvi : refsInpB (C.getD tv GATE_DEFAULT) (m + 1) = false :=
    KnuthBlockedReaders.private_reader_no_shared_input hmin htv hmv1 htr hrm
  have hmt : mv < tv := gate_operand_lt hmin.wf htv (reads_of_refsGateB htr)
  have hst : sv ≠ tv := by
    intro he
    rw [he, htvi] at hrs
    cases hrs
  have hnd : [sv, mv, tv].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]
    omega
  have hget1 : ∀ q, q < C.length →
      (fixInput (m + 1) bb C).getD q GATE_DEFAULT = fixInputGate (m + 1) bb (C.getD q GATE_DEFAULT) :=
    fun q hq => getD_map_gate _ C hq
  have hS : ∀ q ∈ [sv, mv, tv], q < (fixInput (m + 1) bb C).length ∧
      LocalDegen (fixInput (m + 1) bb C) q := by
    intro q hq
    rw [fixInput_length]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨hsv, localDegen_fixInput bb hmin.wf hsv (reads_of_refsInpB hrs)⟩
    · exact ⟨hmv, localDegen_fixInput bb hmin.wf hmv (reads_of_refsInpB hrm)⟩
    · refine ⟨htv, localDegen_of_reads_const hwf1 (by rw [fixInput_length]; exact htv) cc
        hconst ?_⟩
      rw [hget1 q htv]
      rcases reads_of_refsGateB htr with h | h
      · left
        show fixInputWire (m + 1) bb _ = _
        rw [h]
        rfl
      · right
        show fixInputWire (m + 1) bb _ = _
        rw [h]
        rfl
  have hcomp1 : ∀ x, circuitOutput (fixInput (m + 1) bb C) x = MOD 3 (r + 2 * bn bb) (m + 1) x := by
    intro x
    rw [circuitOutput_fixInput, hmin.computes, MOD_fixLast]
  obtain ⟨d, hdwf, hdcomp, hdlen, _, _, hexact⟩ :=
    shorten_graph_exact (MOD3_not_const _ (m + 1) (by omega)) (MOD3_not_proj _ (m + 1) (by omega))
      hwf1 hcomp1 hnd hS
  rw [fixInput_length] at hdlen
  have hKK := knuthK_fix (m + 1) r bb (by omega)
  rw [hthr] at hKK
  have hK : knuthK (m + 1 + 1) r = 3 * m + 1 := by
    unfold knuthK knuthDelta
    split <;> omega
  have hK1 : knuthK (m + 1) (r + 2 * bn bb) = 3 * m - 3 := by omega
  have hKL := hIH (m + 1) (by omega) (by omega)
  have hlow := hKL (r + 2 * bn bb) d hdwf hdcomp
  have hC := hstr.1
  simp only [List.length_cons, List.length_nil] at hdlen
  have hd : d.length = 3 * m - 3 := by omega
  have hex : d.length + [sv, mv, tv].length = (fixInput (m + 1) bb C).length := by
    simp only [List.length_cons, List.length_nil, fixInput_length]
    omega
  obtain ⟨_, _, π, hG⟩ := hexact hex
  have hδ1 : (m + 1 + (r + 2 * bn bb)) % 3 = 0 := by
    have h := hK1
    unfold knuthK knuthDelta at h
    split at h <;> omega
  refine ⟨tv, bb, d, π, hsv, hmv, htv, ⟨s, hfs⟩, ⟨a, b, cc, hfm⟩, hrs, hrm, hreaders, htr, htonly,
    hthr, ⟨hm, hδ1, ⟨hdwf, hdcomp, fun d' hw hc => ?_⟩, by omega,
      hIH m (by omega) (by omega)⟩, hG⟩
  have := hKL (r + 2 * bn bb) d' hw hc
  omega

namespace MixedFixAt
variable {m r : Nat} {C : Circuit} {sv mv tv : Nat} {bb : Bool} {d : Circuit} {π : Nat → Nat}

/-- **K1 in `C`.** Every AND gate reading a primary input is `mv` or `tv`: a
surviving AND gate keeps its primary arguments in the critical remainder,
where `CritAt.K1` forbids them. -/
theorem and_input (h : MixedFixAt m r C sv mv tv bb d π) {g : Nat} (hg : g < C.length)
    {a b cc : Bool} (hfg : (C.getD g GATE_DEFAULT).fn = .andLike a b cc) {i : Nat}
    (hread : (C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) :
    g = mv ∨ g = tv := by
  have hgsv : g ≠ sv := by
    intro he
    obtain ⟨s, hs⟩ := h.sv_xor
    rw [← he, hfg] at hs
    cases hs
  by_cases hi : i = m + 1
  · subst hi
    rcases h.readers g hg (refsInpB_of_reads hread) with hgs | hgm
    · exact (hgsv hgs).elim
    · exact Or.inl hgm
  by_cases hgS : g ∈ [sv, mv, tv]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgS
    rcases hgS with hgs | hgm | hgt
    · exact (hgsv hgs).elim
    · exact Or.inl hgm
    · exact Or.inr hgt
  exfalso
  have hg1 : g < (fixInput (m + 1) bb C).length := by rw [fixInput_length]; exact hg
  have hsurv := h.graph.2.2.1 g hg1 hgS
  have hlt := h.graph.1 g hg1 hgS
  have e : (fixInput (m + 1) bb C).getD g GATE_DEFAULT =
      fixInputGate (m + 1) bb (C.getD g GATE_DEFAULT) := getD_map_gate _ C hg
  rw [e] at hsurv
  have hkind := hsurv.1
  change isAndFn (d.getD (π g) GATE_DEFAULT).fn = isAndFn (C.getD g GATE_DEFAULT).fn at hkind
  rw [hfg] at hkind
  obtain ⟨a', b', c', hfd⟩ := and_of_isAndFn hkind
  refine h.crit.K1 (π g) hlt a' b' c' hfd i ?_
  rcases hread with hl | hr
  · left
    apply hsurv.2.1 i
    show fixInputWire (m + 1) bb (C.getD g GATE_DEFAULT).lhs = .inp i
    rw [hl]
    simp [fixInputWire, hi]
  · right
    apply hsurv.2.2 i
    show fixInputWire (m + 1) bb (C.getD g GATE_DEFAULT).rhs = .inp i
    rw [hr]
    simp [fixInputWire, hi]

end MixedFixAt

/-- **K1 in a counterexample at any mixed input `v`** (`n = m + 2 ≥ 5`): the
only reader `tv` of the AND reader `mv` of `v`, and every AND gate reading a
primary input is `mv` or `tv`. Move `v` onto the last input and apply
`MixedFixAt.and_input`; positions do not move. -/
theorem mixed_and_input {m r : Nat} (hm : 3 ≤ m) (hδ : (m + 2 + r) % 3 ≠ 0)
    (hIH : KBelow (m + 2)) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r (m + 2)) C)
    (hlen : C.length < knuthK (m + 2) r) {v : Nat} (hv : v < m + 2)
    {sv mv : Nat} (hsv : sv < C.length) (hmv : mv < C.length)
    {s : Bool} (hfs : (C.getD sv GATE_DEFAULT).fn = .xorLike s)
    (hrs : refsInpB (C.getD sv GATE_DEFAULT) v = true) {a b cc : Bool}
    (hfm : (C.getD mv GATE_DEFAULT).fn = .andLike a b cc)
    (hrm : refsInpB (C.getD mv GATE_DEFAULT) v = true) :
    ∃ tv, tv < C.length ∧ refsGateB (C.getD tv GATE_DEFAULT) mv = true ∧
      (∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) mv = true → q = tv) ∧
      ∀ g, g < C.length → ∀ a' b' c' : Bool, (C.getD g GATE_DEFAULT).fn = .andLike a' b' c' →
        ∀ i, ((C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) →
          g = mv ∨ g = tv := by
  have hstr := counterexample_structure_ih (by omega) hδ hIH hmin hlen
  have hdeg : inpOutDeg C v = 2 := by
    rcases hstr.2.2.2.2.1 v hv with h1 | h2
    · exfalso
      have := KnuthInputAND.only_reader_getD h1 hmv (reads_of_refsInpB hrm) sv hsv (by
        intro he
        rw [he, hfm] at hfs
        cases hfs)
      rw [hrs] at this
      cases this
    · exact h2
  let σ := swapIdx v (m + 1)
  have hlen' : (relabel σ C).length = C.length := relabel_length σ C
  have hmin' : LengthMinimalFor (MOD 3 r (m + 2)) (relabel σ C) :=
    lengthMinimalFor_of_same_length hmin (WFFrom_relabel σ 0 C hmin.wf)
      (computes_swap r (m + 2) v (m + 1) hv (by omega) C hmin.computes) hlen'
  have hfn : ∀ q, q < C.length →
      ((relabel σ C).getD q GATE_DEFAULT).fn = (C.getD q GATE_DEFAULT).fn :=
    fun q hq => by rw [relabel_getD σ hq]; rfl
  have hinp : ∀ q, q < C.length →
      refsInpB ((relabel σ C).getD q GATE_DEFAULT) (m + 1) = refsInpB (C.getD q GATE_DEFAULT) v :=
    fun q hq => by rw [relabel_getD σ hq, refsInpB_relabel_swap_to]
  obtain ⟨tv, bb, d, π, h⟩ := mixedFixAt_exists hm hδ hIH hmin' (by rw [hlen']; exact hlen)
    (by rw [inpOutDeg_swap]; exact hdeg) (by rw [hlen']; exact hsv) (by rw [hlen']; exact hmv)
    (by rw [hfn sv hsv]; exact hfs) (by rw [hinp sv hsv]; exact hrs)
    (by rw [hfn mv hmv]; exact hfm) (by rw [hinp mv hmv]; exact hrm)
  have htv : tv < C.length := by have := h.tv_lt; omega
  refine ⟨tv, htv, ?_, ?_, ?_⟩
  · rw [← relabel_refsGateB σ htv]
    exact h.tv_reads
  · intro q hq hr
    exact h.tv_only q (by omega) (by rw [relabel_refsGateB σ hq]; exact hr)
  · intro g hg a' b' c' hfg i hread
    refine h.and_input (by omega : g < _) (by rw [hfn g hg]; exact hfg) (i := σ i) ?_
    rw [relabel_getD σ hg]
    rcases hread with hl | hr
    · left
      show relabelWire σ _ = _
      rw [hl]
      rfl
    · right
      show relabelWire σ _ = _
      rw [hr]
      rfl

/-- A gate reading two distinct inputs has them as its two operands. -/
theorem reads_two_inputs {gd : GateDef} {v w : Nat} (hvw : v ≠ w)
    (hv : refsInpB gd v = true) (hw : refsInpB gd w = true) :
    (gd.lhs = .inp v ∧ gd.rhs = .inp w) ∨ (gd.lhs = .inp w ∧ gd.rhs = .inp v) := by
  rcases reads_of_refsInpB hv with hl | hr <;> rcases reads_of_refsInpB hw with hl' | hr'
  · rw [hl] at hl'
    cases hl'
    exact absurd rfl hvw
  · exact Or.inl ⟨hl, hr'⟩
  · exact Or.inr ⟨hl', hr⟩
  · rw [hr] at hr'
    cases hr'
    exact absurd rfl hvw

theorem two_mixed_false {m r : Nat} (hm : 3 ≤ m) (hδ : (m + 2 + r) % 3 ≠ 0)
    (hIH : KBelow (m + 2)) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r (m + 2)) C)
    (hlen : C.length < knuthK (m + 2) r)
    (hnoAND : ∀ g, g < C.length → ∀ (a b cc : Bool) (i j : Nat),
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      (C.getD g GATE_DEFAULT).lhs = .inp i → (C.getD g GATE_DEFAULT).rhs = .inp j → False)
    {v w : Nat} (hv : v < m + 2) (hw : w < m + 2) (hvw : v ≠ w)
    {sv mv sw mw : Nat} (hsv : sv < C.length) (hmv : mv < C.length)
    (hsw : sw < C.length) (hmw : mw < C.length) {s s' : Bool}
    (hfsv : (C.getD sv GATE_DEFAULT).fn = .xorLike s)
    (hrsv : refsInpB (C.getD sv GATE_DEFAULT) v = true) {a b cc : Bool}
    (hfmv : (C.getD mv GATE_DEFAULT).fn = .andLike a b cc)
    (hrmv : refsInpB (C.getD mv GATE_DEFAULT) v = true)
    (hfsw : (C.getD sw GATE_DEFAULT).fn = .xorLike s')
    (hrsw : refsInpB (C.getD sw GATE_DEFAULT) w = true) {a' b' c' : Bool}
    (hfmw : (C.getD mw GATE_DEFAULT).fn = .andLike a' b' c')
    (hrmw : refsInpB (C.getD mw GATE_DEFAULT) w = true) : False := by
  have hwf := hmin.wf
  obtain ⟨tv, htv, htvr, _, hAv⟩ :=
    mixed_and_input hm hδ hIH hmin hlen hv hsv hmv hfsv hrsv hfmv hrmv
  obtain ⟨tw, htw, htwr, _, hAw⟩ :=
    mixed_and_input hm hδ hIH hmin hlen hw hsw hmw hfsw hrsw hfmw hrmw
  have same : ∀ {g : Nat} {α β γ : Bool}, g < C.length →
      (C.getD g GATE_DEFAULT).fn = .andLike α β γ →
      refsInpB (C.getD g GATE_DEFAULT) v = true → refsInpB (C.getD g GATE_DEFAULT) w = true →
      False := by
    intro g α β γ hg hfg hgv hgw
    rcases reads_two_inputs hvw hgv hgw with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact hnoAND g hg α β γ v w hfg hl hr
    · exact hnoAND g hg α β γ w v hfg hl hr
  rcases hAv mw hmw a' b' c' hfmw w (reads_of_refsInpB hrmw) with he | he
  · rw [he] at hrmw
    exact same hmv hfmv hrmv hrmw
  rcases hAw mv hmv a b cc hfmv v (reads_of_refsInpB hrmv) with he' | he'
  · rw [he'] at hrmv
    exact same hmw hfmw hrmv hrmw
  have h1 : mv < tv := gate_operand_lt hwf htv (reads_of_refsGateB htvr)
  have h2 : mw < tw := gate_operand_lt hwf htw (reads_of_refsGateB htwr)
  omega

end KnuthMixedGeneral
