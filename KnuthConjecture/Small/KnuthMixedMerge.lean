import KnuthConjecture.Small.KnuthMixedChain

set_option autoImplicit false
namespace KnuthMixedMerge
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma KnuthInputAndBranch KnuthMixedBranch KnuthMixedChain
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- A deletion budget at a three-input cofactor of a four-input circuit. -/
theorem fix_budget {r : Nat} {C : Circuit} (hwf : WFFrom 0 C)
    (hcomp : ∀ x, circuitOutput C x = MOD 3 r 4 x) (b : Bool)
    (S : List Nat) (hnd : S.Nodup)
    (hS : ∀ q ∈ S, q < C.length ∧ DegenAllX (fixInput 3 b C) q) :
    knuthK 3 (r + 2 * bn b) + S.length ≤ C.length := by
  have hcomp' : ∀ x, circuitOutput (fixInput 3 b C) x = MOD 3 (r + 2 * bn b) 3 x := by
    intro x
    rw [circuitOutput_fixInput, hcomp, MOD_fixLast]
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ := CircuitShortenMany.shorten_many
    (MOD3_not_const _ 3 (by omega)) (MOD3_not_proj _ 3 (by omega))
    C.length (fixInput 3 b C) S (WFFrom_fixInput 0 3 b C hwf) hcomp' hnd
    (fun q hq => ⟨(hS q hq).1, by simpa using (hS q hq).1, (hS q hq).2⟩)
  have hlow := kLower_three (r + 2 * bn b) d hdwf hdcomp
  rw [fixInput_length] at hdlen
  omega

/-- An AND reader has a blocking value of the last input. -/
theorem and_blocking {C : Circuit} (hwf : WFFrom 0 C) {g : Nat} (hg : g < C.length)
    (hA : isAndFn (C.getD g GATE_DEFAULT).fn = true)
    (hr : refsInpB (C.getD g GATE_DEFAULT) 3 = true) :
    ∃ b, KnuthPlusTwo.ConstAt 3 b C g := by
  obtain ⟨a, b, cc, hf⟩ := and_of_isAndFn hA
  rcases reads_of_refsInpB hr with hl | hr
  · refine ⟨a, cc, fun x => ?_⟩
    rw [runCircuitAux_fixInput, gate_value hwf hg, hf, hl]
    simp [getWire, upd, evalGate]
  · refine ⟨b, cc, fun x => ?_⟩
    rw [runCircuitAux_fixInput, gate_value hwf hg, hf, hr]
    simp [getWire, upd, evalGate]

/-- The cheap cofactor cannot block a reader when the input has degree three. -/
theorem cheap_not_const {r : Nat} {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 4) C) (hlen : C.length ≤ 7)
    (hdeg : 3 ≤ inpOutDeg C 3) (b : Bool) (hb : knuthK 3 (r + 2 * bn b) = 4)
    {g : Nat} (hg : g < C.length) (hc : KnuthPlusTwo.ConstAt 3 b C g) : False := by
  obtain ⟨t, _, ht, htN, htd⟩ := KnuthPlusTwo.exit_of_const (by omega) hmin b
    C.length g (by omega) hg hc
  have h := fix_budget hmin.wf hmin.computes b (t :: inpReaders C 3)
    (List.nodup_cons.mpr ⟨htN, inpReaders_nodup C 3⟩) (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨ht, htd⟩
      · obtain ⟨hql, hqr⟩ := mem_inpReaders hq
        exact ⟨hql, fixInput_degenAllX 3 b C hmin.wf q hql hqr⟩)
  rw [hb, List.length_cons, inpReaders_length] at h
  omega

/-- In an optimal four-input MOD circuit of size at most seven, an input of
degree at least three cannot have two AND readers. -/
theorem seven_three_two_last {r : Nat} {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 4) C) (hlen : C.length ≤ 7)
    (hdeg : 3 ≤ inpOutDeg C 3) {g h : Nat} (hg : g < C.length) (hh : h < C.length)
    (hgh : g ≠ h) (hgA : isAndFn (C.getD g GATE_DEFAULT).fn = true)
    (hhA : isAndFn (C.getD h GATE_DEFAULT).fn = true)
    (hgr : refsInpB (C.getD g GATE_DEFAULT) 3 = true)
    (hhr : refsInpB (C.getD h GATE_DEFAULT) 3 = true) : False := by
  obtain ⟨b, hb⟩ : ∃ b, knuthK 3 (r + 2 * bn b) = 4 := by
    by_cases hr : r % 3 = 0
    · refine ⟨true, ?_⟩
      change 4 - (if (3 + (r + 2)) % 3 = 0 then 1 else 0) = 4
      split <;> omega
    · refine ⟨false, ?_⟩
      change 4 - (if (3 + r) % 3 = 0 then 1 else 0) = 4
      split <;> omega
  obtain ⟨bg, hcg⟩ := and_blocking hmin.wf hg hgA hgr
  obtain ⟨bh, hch⟩ := and_blocking hmin.wf hh hhA hhr
  have hgb : bg ≠ b := fun he => cheap_not_const hmin hlen hdeg b hb hg (he ▸ hcg)
  have hhb : bh ≠ b := fun he => cheap_not_const hmin hlen hdeg b hb hh (he ▸ hch)
  have he : bg = bh := by cases b <;> cases bg <;> cases bh <;> simp_all
  subst bh
  obtain ⟨S, hnd, hSl, hS⟩ := KnuthPlusTwo.readers_plus_two (by omega) hmin bg
    hg hh hgh hgr hhr hcg hch
  have h := fix_budget hmin.wf hmin.computes bg S hnd hS
  have hlow : 3 ≤ knuthK 3 (r + 2 * bn bg) := by
    unfold knuthK knuthDelta
    split <;> omega
  omega

theorem seven_three_two_at {r i : Nat} {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 4) C) (hlen : C.length ≤ 7) (hi : i < 4)
    (hdeg : 3 ≤ inpOutDeg C i) {g h : Nat} (hg : g < C.length) (hh : h < C.length)
    (hgh : g ≠ h) (hgA : isAndFn (C.getD g GATE_DEFAULT).fn = true)
    (hhA : isAndFn (C.getD h GATE_DEFAULT).fn = true)
    (hgr : refsInpB (C.getD g GATE_DEFAULT) i = true)
    (hhr : refsInpB (C.getD h GATE_DEFAULT) i = true) : False := by
  let σ := swapIdx i 3
  have hdmin : LengthMinimalFor (MOD 3 r 4) (relabel σ C) :=
    lengthMinimalFor_of_same_length hmin (WFFrom_relabel σ 0 C hmin.wf)
      (computes_swap r 4 i 3 hi (by omega) C hmin.computes) (relabel_length σ C)
  have hin : ∀ t, t < C.length → refsInpB (C.getD t GATE_DEFAULT) i = true →
      refsInpB ((relabel σ C).getD t GATE_DEFAULT) 3 = true := by
    intro t ht hr
    apply refsInpB_of_reads
    rw [relabel_getD σ ht]
    rcases reads_of_refsInpB hr with hl | hr
    · left
      change relabelWire σ _ = _
      rw [hl]
      exact congrArg Wire.inp (swapIdx_self i 3)
    · right
      change relabelWire σ _ = _
      rw [hr]
      exact congrArg Wire.inp (swapIdx_self i 3)
  exact seven_three_two_last hdmin (by simpa using hlen) (by simpa [σ, inpOutDeg_swap] using hdeg)
    (by simpa using hg) (by simpa using hh) hgh
    (by rw [relabel_getD σ hg]; exact hgA) (by rw [relabel_getD σ hh]; exact hhA)
    (hin g hg hgr) (hin h hh hhr)

def mergedRewire (C : Circuit) (p : Nat) (s : Bool) : Circuit :=
  rewireCircuit p (.inp 2) s (mergeLast 4 C)

theorem mergedRewire_length (C : Circuit) (p : Nat) (s : Bool) :
    (mergedRewire C p s).length = C.length := by simp [mergedRewire]

theorem mergedRewire_getD {C : Circuit} {t : Nat} (ht : t < C.length) (p : Nat) (s : Bool) :
    (mergedRewire C p s).getD t GATE_DEFAULT =
      rewireGate p (.inp 2) s (negGate 3 (relabelGate (mergeMap 4) (C.getD t GATE_DEFAULT))) := by
  rw [mergedRewire, rewireCircuit, getD_map_gate _ _ (by simpa using ht), mergeLast_getD ht]

theorem rewire_input_gate_iff (p j : Nat) (w : Wire) :
    rewireWire p (.inp 2) w = .gate j ↔ w = .gate j ∧ j ≠ p := by
  cases w with
  | inp i => simp [rewireWire]
  | const b => simp [rewireWire]
  | gate k =>
      by_cases h : k = p
      · subst h
        simp [rewireWire, eq_comm]
      · simp [rewireWire, h]
        intro hkj
        subst hkj
        exact h

theorem mergedRewire_reads {C : Circuit} {t j : Nat} (ht : t < C.length) (p : Nat) (s : Bool)
    (hr : refsGateB ((mergedRewire C p s).getD t GATE_DEFAULT) j = true) :
    refsGateB (C.getD t GATE_DEFAULT) j = true ∧ j ≠ p := by
  rw [mergedRewire_getD ht] at hr
  rcases reads_of_refsGateB hr with hl | hr
  · change rewireWire p (.inp 2) (relabelWire (mergeMap 4) _) = .gate j at hl
    obtain ⟨hl, hne⟩ := (rewire_input_gate_iff p j _).mp hl
    exact ⟨refs_of_reads (Or.inl ((relabelWire_gate_iff _ _ _).mp hl)), hne⟩
  · change rewireWire p (.inp 2) (relabelWire (mergeMap 4) _) = .gate j at hr
    obtain ⟨hr, hne⟩ := (rewire_input_gate_iff p j _).mp hr
    exact ⟨refs_of_reads (Or.inr ((relabelWire_gate_iff _ _ _).mp hr)), hne⟩

/-- The input and root ports needed after merging the other two leaves. -/
structure MergeImage (C : Circuit) (q p : Nat) (d : Circuit) (π : Nat → Nat) : Prop where
  lt : ∀ t, t < C.length → t ≠ q → t ≠ p → π t < d.length
  inj : ∀ t u, t < C.length → u < C.length → t ≠ q → t ≠ p → u ≠ q → u ≠ p →
    π t = π u → t = u
  kind : ∀ t, t < C.length → t ≠ q → t ≠ p →
    isAndFn (d.getD (π t) GATE_DEFAULT).fn = isAndFn (C.getD t GATE_DEFAULT).fn
  lhs_input : ∀ t, t < C.length → t ≠ q → t ≠ p →
    (C.getD t GATE_DEFAULT).lhs = .inp 2 → (d.getD (π t) GATE_DEFAULT).lhs = .inp 2
  rhs_input : ∀ t, t < C.length → t ≠ q → t ≠ p →
    (C.getD t GATE_DEFAULT).rhs = .inp 2 → (d.getD (π t) GATE_DEFAULT).rhs = .inp 2
  lhs_root : ∀ t, t < C.length → t ≠ q → t ≠ p →
    (C.getD t GATE_DEFAULT).lhs = .gate p → (d.getD (π t) GATE_DEFAULT).lhs = .inp 2
  rhs_root : ∀ t, t < C.length → t ≠ q → t ≠ p →
    (C.getD t GATE_DEFAULT).rhs = .gate p → (d.getD (π t) GATE_DEFAULT).rhs = .inp 2

/-- Rewire the collapsed root first, then constify and delete its two private
nodes. Exact optimality makes the existing graph contract sufficient. -/
theorem merge_image (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9)
    {q p : Nat} (hqp : q < p) (hp : p + 1 < C.length)
    (hqonly : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) q = true → t = p)
    (s : Bool) (hval : ∀ x, (runCircuitAux x [] (mergeLast 4 C)).getD p false = xor (x 2) s) :
    ∃ d π, LengthMinimalFor (MOD 3 (r + 1) 4) d ∧ d.length = 7 ∧ MergeImage C q p d π := by
  let R := mergedRewire C p s
  let E := KnuthConstify.constify [q, p] (fun _ => false) R
  have hRl : R.length = C.length := mergedRewire_length C p s
  have hEl : E.length = C.length := by simp [E, hRl]
  have hRw : WFFrom 0 R := WFFrom_rewireCircuit 0 p (.inp 2) s
    (fun _ h => Wire.noConfusion h) _ (WFFrom_mergeLast 4 C hmin.wf)
  have hEw : WFFrom 0 E := KnuthConstify.WFFrom_constify _ _ _ hRw
  have hP : KnuthConstify.Admissible [q, p] (fun _ => false) R := by
    intro j hj
    right
    intro t ht hr
    have htC : t < C.length := by omega
    have hrr : refsGateB (R.getD t GATE_DEFAULT) j = true := by
      rw [getD_eq_get_of_lt R t ht]
      exact refs_of_reads hr
    obtain ⟨hread, hne⟩ := mergedRewire_reads htC p s hrr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    rcases hj with rfl | rfl
    · exact Or.inr (hqonly t htC hread)
    · exact (hne rfl).elim
  have hkeep : KnuthConstify.Keep [q, p] (fun _ => false) R (R.length - 1) := by
    left
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hEc : ∀ x, circuitOutput E x = MOD 3 (r + 1) 4 x := by
    intro x
    rw [KnuthConstify.constify_output hRw hP (by omega) hkeep]
    have he := rewireCircuit_correct p (.inp 2) s x (mergeLast 4 C)
      (WFFrom_mergeLast 4 C hmin.wf) (by simpa using (show p < C.length by omega))
      (fun _ h => Wire.noConfusion h) (hval x)
    change runCircuitAux x [] (mergeLast 4 C) = runCircuitAux x [] R at he
    change (runCircuitAux x [] R).getLastD false = _
    rw [← he]
    change circuitOutput (mergeLast 4 C) x = _
    rw [circuitOutput_mergeLast, hmin.computes, MOD_mergeLast]
  have hnd : ([q, p] : List Nat).Nodup := by simp [show q ≠ p by omega]
  have hS : ∀ t ∈ ([q, p] : List Nat), t < E.length ∧ LocalDegen E t := by
    intro t ht
    have htC : t < C.length := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      omega
    exact ⟨by omega, Or.inl ⟨false, KnuthConstify.constify_value_mem _ hRw (by omega) ht⟩⟩
  obtain ⟨d, hdw, hdc, hdl, _, _, hex⟩ := shorten_graph_exact
    (MOD3_not_const _ 4 (by omega)) (MOD3_not_proj _ 4 (by omega)) hEw hEc hnd hS
  have hK : knuthK 4 (r + 1) = 7 := by
    unfold knuthK knuthDelta
    split <;> omega
  have hlow := kLower_four (r + 1) d hdw hdc
  rw [hK] at hlow
  have hd7 : d.length = 7 := by simp only [List.length_cons, List.length_nil] at hdl; omega
  obtain ⟨_, _, π, hgraph⟩ := hex (by
    simp only [List.length_cons, List.length_nil] at hdl ⊢
    omega)
  have hdmin : LengthMinimalFor (MOD 3 (r + 1) 4) d := ⟨hdw, hdc, fun d' hw hc => by
    have h := kLower_four (r + 1) d' hw hc
    rw [hK] at h
    omega⟩
  have hnot : ∀ t, t ≠ q → t ≠ p → t ∉ ([q, p] : List Nat) := by
    intro t htq htp
    simpa using And.intro htq htp
  have hsurv : ∀ t, t < C.length → t ≠ q → t ≠ p →
      Survives ((mergedRewire C p s).getD t GATE_DEFAULT) (d.getD (π t) GATE_DEFAULT) := by
    intro t ht htq htp
    have h := hgraph.2.2.1 t (by omega) (hnot t htq htp)
    rw [constify_getD_not_mem _ R (by omega) (hnot t htq htp)] at h
    exact h
  refine ⟨d, π, hdmin, hd7, ?_⟩
  constructor
  · intro t ht htq htp
    exact hgraph.1 t (by omega) (hnot t htq htp)
  · intro t u ht hu htq htp huq hup he
    rcases Nat.lt_trichotomy t u with h | h | h
    · have := hgraph.2.1 t u (hnot t htq htp) (hnot u huq hup) h (by omega)
      omega
    · exact h
    · have := hgraph.2.1 u t (hnot u huq hup) (hnot t htq htp) h (by omega)
      omega
  · intro t ht htq htp
    have h := (hsurv t ht htq htp).1
    rw [mergedRewire_getD ht] at h
    rw [(survives_rewire p (.inp 2) s _).1] at h
    have hk : isAndFn (negGate 3 (relabelGate (mergeMap 4) (C.getD t GATE_DEFAULT))).fn =
        isAndFn (C.getD t GATE_DEFAULT).fn := by
      change isAndFn (KnuthMenu.negFn _ _ (C.getD t GATE_DEFAULT).fn) = _
      cases (C.getD t GATE_DEFAULT).fn <;> rfl
    exact h.trans hk
  · intro t ht htq htp hi
    apply (hsurv t ht htq htp).2.1 2
    rw [mergedRewire_getD ht]
    change rewireWire p (.inp 2) (relabelWire (mergeMap 4) _) = _
    rw [hi]
    rfl
  · intro t ht htq htp hi
    apply (hsurv t ht htq htp).2.2 2
    rw [mergedRewire_getD ht]
    change rewireWire p (.inp 2) (relabelWire (mergeMap 4) _) = _
    rw [hi]
    rfl
  · intro t ht htq htp hi
    apply (hsurv t ht htq htp).2.1 2
    rw [mergedRewire_getD ht]
    change rewireWire p (.inp 2) (relabelWire (mergeMap 4) _) = _
    rw [hi]
    simp [relabelWire, rewireWire]
  · intro t ht htq htp hi
    apply (hsurv t ht htq htp).2.2 2
    rw [mergedRewire_getD ht]
    change rewireWire p (.inp 2) (relabelWire (mergeMap 4) _) = _
    rw [hi]
    simp [relabelWire, rewireWire]

theorem degree_of_three {C : Circuit} {i g h t : Nat}
    (hg : g < C.length) (hh : h < C.length) (ht : t < C.length)
    (hgh : g ≠ h) (hgt : g ≠ t) (hht : h ≠ t)
    (hrg : refsInpB (C.getD g GATE_DEFAULT) i = true)
    (hrh : refsInpB (C.getD h GATE_DEFAULT) i = true)
    (hrt : refsInpB (C.getD t GATE_DEFAULT) i = true) : 3 ≤ inpOutDeg C i := by
  have h := L4R9ListCore.nodup_subset_length_le [g, h, t] (inpReaders C i)
    (by simp [hgh, hgt, hht]) (by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · exact KnuthPlusTwo.mem_inpReaders_iff.mpr ⟨hg, hrg⟩
      · exact KnuthPlusTwo.mem_inpReaders_iff.mpr ⟨hh, hrh⟩
      · exact KnuthPlusTwo.mem_inpReaders_iff.mpr ⟨ht, hrt⟩)
  simpa only [List.length_cons, List.length_nil, inpReaders_length] using h

/-- A branching private two-gate parity with the mixed input as a leaf is
impossible: its merge gives a degree-three input with two AND readers. -/
theorem merge_branch_false (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9)
    {q p mv : Nat} (hp : p < C.length) (hqp : q < p)
    (hqx : ∃ s, (C.getD q GATE_DEFAULT).fn = .xorLike s)
    (hpx : ∃ s, (C.getD p GATE_DEFAULT).fn = .xorLike s)
    (hqonly : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) q = true → t = p)
    (hbranch : 2 ≤ gateOutDeg C p) (hfeed : AndRead C p)
    (hmv : mv < C.length) (hmA : isAndFn (C.getD mv GATE_DEFAULT).fn = true)
    (hmi : refsInpB (C.getD mv GATE_DEFAULT) 2 = true)
    (s : Bool) (hval : ∀ x, (runCircuitAux x [] (mergeLast 4 C)).getD p false = xor (x 2) s) :
    False := by
  have hxq : isAndFn (C.getD q GATE_DEFAULT).fn = false := by
    obtain ⟨sq, hfq⟩ := hqx
    rw [hfq]
    rfl
  have hxp : isAndFn (C.getD p GATE_DEFAULT).fn = false := by
    obtain ⟨sp, hfp⟩ := hpx
    rw [hfp]
    rfl
  have hmq : mv ≠ q := fun he => by rw [he, hxq] at hmA; cases hmA
  have hmp : mv ≠ p := fun he => by rw [he, hxp] at hmA; cases hmA
  obtain ⟨t1, ht1, hr1⟩ := exists_reader_of_pos (by omega : 0 < gateOutDeg C p)
  obtain ⟨t2, ht2, hr2, ht21⟩ := KnuthDoubleBlocked.other_reader_of_branch (h := t1) hbranch
  have hpt1 := gate_operand_lt hmin.wf ht1 (reads_of_refsGateB hr1)
  have hpt2 := gate_operand_lt hmin.wf ht2 (reads_of_refsGateB hr2)
  obtain ⟨d, π, hdmin, hd7, him⟩ := merge_image r hδ hmin hlen hqp (by omega) hqonly s hval
  have hmD := him.lt mv hmv hmq hmp
  have hnotread : refsGateB (C.getD mv GATE_DEFAULT) p ≠ true := by
    intro hr
    have hdup := no_duplicate_operand_of_lengthMinimal hdmin (MOD3_profile (r + 1) 4 (by omega)) hmD
    rw [← getD_ops hmD] at hdup
    rcases reads_of_refsInpB hmi with hli | hri <;> rcases reads_of_refsGateB hr with hlg | hrg
    · rw [hli] at hlg
      cases hlg
    · exact hdup ((him.lhs_input mv hmv hmq hmp hli).trans
        (him.rhs_root mv hmv hmq hmp hrg).symm)
    · exact hdup ((him.lhs_root mv hmv hmq hmp hlg).trans
        (him.rhs_input mv hmv hmq hmp hri).symm)
    · rw [hri] at hrg
      cases hrg
  have hmt1 : mv ≠ t1 := fun he => hnotread (he ▸ hr1)
  have hmt2 : mv ≠ t2 := fun he => hnotread (he ▸ hr2)
  have mread : refsInpB (d.getD (π mv) GATE_DEFAULT) 2 = true := by
    apply refsInpB_of_reads
    rcases reads_of_refsInpB hmi with h | h
    · exact Or.inl (him.lhs_input mv hmv hmq hmp h)
    · exact Or.inr (him.rhs_input mv hmv hmq hmp h)
  have pread : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) p = true →
      t ≠ q ∧ t ≠ p ∧ π t < d.length ∧ refsInpB (d.getD (π t) GATE_DEFAULT) 2 = true := by
    intro t ht hr
    have hpt := gate_operand_lt hmin.wf ht (reads_of_refsGateB hr)
    have htq : t ≠ q := by omega
    have htp : t ≠ p := by omega
    refine ⟨htq, htp, him.lt t ht htq htp, refsInpB_of_reads ?_⟩
    rcases reads_of_refsGateB hr with h | h
    · exact Or.inl (him.lhs_root t ht htq htp h)
    · exact Or.inr (him.rhs_root t ht htq htp h)
  obtain ⟨ht1q, ht1p, ht1D, ht1i⟩ := pread t1 ht1 hr1
  obtain ⟨ht2q, ht2p, ht2D, ht2i⟩ := pread t2 ht2 hr2
  have hdeg : 3 ≤ inpOutDeg d 2 := degree_of_three hmD ht1D ht2D
    (fun he => hmt1 (him.inj mv t1 hmv ht1 hmq hmp ht1q ht1p he))
    (fun he => hmt2 (him.inj mv t2 hmv ht2 hmq hmp ht2q ht2p he))
    (fun he => ht21 ((him.inj t1 t2 ht1 ht2 ht1q ht1p ht2q ht2p he).symm))
    mread ht1i ht2i
  obtain ⟨H, hH, aH, bH, cH, hfH, hrH⟩ := hfeed
  obtain ⟨hHq, hHp, hHD, hHi⟩ := pread H hH (refs_of_reads hrH)
  have hmH : mv ≠ H := fun he => hnotread (he ▸ refs_of_reads hrH)
  exact seven_three_two_at hdmin (by omega) (by omega) hdeg hmD hHD
    (fun he => hmH (him.inj mv H hmv hH hmq hmp hHq hHp he))
    ((him.kind mv hmv hmq hmp).trans hmA)
    (by rw [him.kind H hH hHq hHp, hfH]; rfl) mread hHi

/-- `D` is `C` with its inputs renamed by `σ`, gate by gate. -/
structure Renamed (C D : Circuit) (σ : Nat → Nat) : Prop where
  len : D.length = C.length
  get : ∀ p, p < C.length → D.getD p GATE_DEFAULT = relabelGate σ (C.getD p GATE_DEFAULT)

namespace Renamed
variable {C D : Circuit} {σ : Nat → Nat}

theorem fn (h : Renamed C D σ) {p : Nat} (hp : p < C.length) :
    (D.getD p GATE_DEFAULT).fn = (C.getD p GATE_DEFAULT).fn := by
  rw [h.get p hp]
  rfl

theorem lhs (h : Renamed C D σ) {p : Nat} (hp : p < C.length) :
    (D.getD p GATE_DEFAULT).lhs = relabelWire σ (C.getD p GATE_DEFAULT).lhs := by
  rw [h.get p hp]
  rfl

theorem rhs (h : Renamed C D σ) {p : Nat} (hp : p < C.length) :
    (D.getD p GATE_DEFAULT).rhs = relabelWire σ (C.getD p GATE_DEFAULT).rhs := by
  rw [h.get p hp]
  rfl

theorem refs (h : Renamed C D σ) {t : Nat} (ht : t < C.length) (k : Nat) :
    refsGateB (D.getD t GATE_DEFAULT) k = refsGateB (C.getD t GATE_DEFAULT) k := by
  rw [h.get t ht, refsGateB_relabelGate]

theorem outDeg (h : Renamed C D σ) (k : Nat) : gateOutDeg D k = gateOutDeg C k := by
  rw [← gateReaders_length, ← gateReaders_length]
  unfold gateReaders
  rw [h.len]
  congr 1
  apply List.filter_congr
  intro t ht
  rw [h.refs (List.mem_range.mp ht) k]

theorem chainAt (h : Renamed C D σ) {q p a b c : Nat} (hc : ChainAt C q p a b c) :
    ChainAt D q p (σ a) (σ b) (σ c) := by
  obtain ⟨hq, hp, ⟨s, hfq⟩, hlq, hrq, ⟨s', hfp⟩, hpq, honly⟩ := hc
  refine ⟨by rw [h.len]; exact hq, by rw [h.len]; exact hp, ⟨s, by rw [h.fn hq]; exact hfq⟩,
    by rw [h.lhs hq, hlq]; rfl, by rw [h.rhs hq, hrq]; rfl, ⟨s', by rw [h.fn hp]; exact hfp⟩,
    ?_, fun t ht hr => honly t (by rw [← h.len]; exact ht) ?_⟩
  · rw [h.lhs hp, h.rhs hp]
    rcases hpq with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Or.inl ⟨by rw [hl]; rfl, by rw [hr]; rfl⟩
    · exact Or.inr ⟨by rw [hl]; rfl, by rw [hr]; rfl⟩
  · rw [← h.refs (by rw [← h.len]; exact ht)]
    exact hr

theorem andRead (h : Renamed C D σ) {k : Nat} (hk : AndRead C k) : AndRead D k := by
  obtain ⟨t, ht, a, b, cc, hft, hread⟩ := hk
  refine ⟨t, by rw [h.len]; exact ht, a, b, cc, by rw [h.fn ht]; exact hft, ?_⟩
  rw [h.lhs ht, h.rhs ht]
  rcases hread with hl | hr
  · left
    rw [hl]
    rfl
  · right
    rw [hr]
    rfl

theorem refsInp (h : Renamed C D σ) {t i : Nat} (ht : t < C.length)
    (hr : refsInpB (C.getD t GATE_DEFAULT) i = true) :
    refsInpB (D.getD t GATE_DEFAULT) (σ i) = true := by
  apply refsInpB_of_reads
  rw [h.lhs ht, h.rhs ht]
  rcases reads_of_refsInpB hr with hl | hr
  · left
    rw [hl]
    rfl
  · right
    rw [hr]
    rfl

end Renamed

/-- **Three inputs into place** as a renamed copy: `a ↦ 3`, `b ↦ 4`, `v ↦ 2`. -/
theorem exists_renamed {r : Nat} {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 5) C)
    {a b v : Nat} (ha : a < 5) (hb : b < 5) (hv : v < 5) (hab : a ≠ b) (hav : a ≠ v)
    (hbv : b ≠ v) :
    ∃ σ D, LengthMinimalFor (MOD 3 r 5) D ∧ Renamed C D σ ∧ σ a = 3 ∧ σ b = 4 ∧ σ v = 2 := by
  obtain ⟨σ, D, dmin, dlen, _, h3, h4, h2, dget⟩ :=
    KnuthPairRestrict.exists_triple_last (k := 2) hmin ha hb hv hab hav hbv
  refine ⟨σ, D, dmin, ⟨dlen, fun p hp => ?_⟩, h3, h4, h2⟩
  rw [getD_eq_get_of_lt D p (by omega), getD_eq_get_of_lt C p hp, dget p hp (by omega)]

/-- **The merged chain.** A branching, AND-read chain `q → G` on the leaves
`2, 3, 4` beside an AND gate reading input 2: merged, `G` is a signed copy of
`x₂` (`chain_merged_value`), and `merge_branch_false` applies. -/
theorem merged_chain_false (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {D : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) D) (hlen : D.length ≤ 9) {q G a b c mv : Nat}
    (hch : ChainAt D q G a b c) (ha : a = 2 ∨ a = 3 ∨ a = 4) (hb : b = 2 ∨ b = 3 ∨ b = 4)
    (hc : c = 2 ∨ c = 3 ∨ c = 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hbr : 2 ≤ gateOutDeg D G) (hfeed : AndRead D G) (hmv : mv < D.length)
    (hmA : isAndFn (D.getD mv GATE_DEFAULT).fn = true)
    (hmi : refsInpB (D.getD mv GATE_DEFAULT) 2 = true) : False := by
  obtain ⟨k, hk⟩ := chain_merged_value hmin.wf hch ha hb hc hab hac hbc
  obtain ⟨_, hG, hqx, _, _, hGx, hGq, hqonly⟩ := hch
  have hqG : q < G := by
    apply gate_operand_lt hmin.wf hG
    rcases hGq with ⟨h, _⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  refine merge_branch_false r hδ hmin hlen hG hqG hqx hGx hqonly hbr hfeed hmv hmA hmi k
    (fun x => ?_)
  have hrun : runCircuitAux x [] (mergeLast 4 D) =
      runCircuitAux (fun t => flipAt 3 x (mergeMap (3 + 1) t)) [] D := run_mergeLast 3 x D
  have h34 : flipAt 3 x (mergeMap (3 + 1) 3) = flipAt 3 x (mergeMap (3 + 1) 4) := by
    rw [merged_inp x (Or.inl rfl), merged_inp x (Or.inr rfl)]
  rw [hrun, hk _ h34]
  show xor (flipAt 3 x (mergeMap (3 + 1) 2)) k = _
  rw [merged_other x (by omega) (by omega)]

/-- **An XOR first gate** tops a branching, AND-read chain `q → G`; the mixed
input `v` is a leaf (`MixedAt.chain`). Move `v` onto input 2 and the other two
leaves onto 3, 4, and apply `merged_chain_false`. -/
theorem xor_first_false (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9)
    {v sv mv tv : Nat} (hv : v < 5) (hM : MixedAt C v sv mv tv) (hmv : mv < C.length)
    (hmA : isAndFn (C.getD mv GATE_DEFAULT).fn = true)
    (hrm : refsInpB (C.getD mv GATE_DEFAULT) v = true)
    {q G a b c : Nat} (hch : ChainAt C q G a b c) (hbr : 2 ≤ gateOutDeg C G)
    (hfeed : AndRead C G) : False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 5 (by omega)
  have hleaf := hM.chain q G a b c hch
  obtain ⟨hq, hG, ⟨sq, hfq⟩, hlq, hrq, ⟨sG, hfG⟩, hGq, _⟩ := id hch
  have hopsq := no_extra_input_operand_of_lengthMinimal hmin hprof hq
  have hopsG := no_extra_input_operand_of_lengthMinimal hmin hprof hG
  have hndq := no_duplicate_operand_of_lengthMinimal hmin hprof hq
  rw [← getD_ops hq] at hopsq hndq
  rw [← getD_ops hG] at hopsG
  have ha : a < 5 := hopsq.1 a hlq
  have hb : b < 5 := hopsq.2 b hrq
  have hc : c < 5 := by
    rcases hGq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hopsG.2 c h
    · exact hopsG.1 c h
  have hab : a ≠ b := fun h => hndq (by rw [hlq, hrq, h])
  have hGv : ∀ x, (runCircuitAux x [] C).getD G false =
      xor (xor (xor (xor (x a) (x b)) sq) (x c)) sG := by
    intro x
    have hqv := xor_value hwf hq hfq (Or.inl ⟨hlq, hrq⟩) x
    rw [gate_value hwf hG x, hfG]
    rcases hGq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [getWire] <;> rw [hqv]
    · rfl
    · show xor (xor (x c) _) sG = _
      rw [Bool.xor_comm (x c)]
  have hca : c ≠ a := by
    intro he
    apply no_DegenAllX_of_lengthMinimal hmin hprof hG
    refine Or.inr ⟨.inp b, xor sq sG, (fun k hk => by cases hk), (fun hk => by cases hk),
      fun x => ?_⟩
    rw [hGv x, he]
    show _ = xor (x b) (xor sq sG)
    cases x a <;> cases x b <;> cases sq <;> cases sG <;> rfl
  have hcb : c ≠ b := by
    intro he
    apply no_DegenAllX_of_lengthMinimal hmin hprof hG
    refine Or.inr ⟨.inp a, xor sq sG, (fun k hk => by cases hk), (fun hk => by cases hk),
      fun x => ?_⟩
    rw [hGv x, he]
    show _ = xor (x a) (xor sq sG)
    cases x a <;> cases x b <;> cases sq <;> cases sG <;> rfl
  have go : ∀ u1 u2, u1 < 5 → u2 < 5 → u1 ≠ u2 → u1 ≠ v → u2 ≠ v →
      (∀ σ : Nat → Nat, σ u1 = 3 → σ u2 = 4 → σ v = 2 →
        (σ a = 2 ∨ σ a = 3 ∨ σ a = 4) ∧ (σ b = 2 ∨ σ b = 3 ∨ σ b = 4) ∧
        (σ c = 2 ∨ σ c = 3 ∨ σ c = 4) ∧ σ a ≠ σ b ∧ σ a ≠ σ c ∧ σ b ≠ σ c) → False := by
    intro u1 u2 h1 h2 h12 h1v h2v himg
    obtain ⟨σ, D, dmin, hren, hσ1, hσ2, hσv⟩ := exists_renamed hmin h1 h2 hv h12 h1v h2v
    obtain ⟨ia, ib, ic, iab, iac, ibc⟩ := himg σ hσ1 hσ2 hσv
    exact merged_chain_false r hδ dmin (by rw [hren.len]; exact hlen) (hren.chainAt hch) ia ib
      ic iab iac ibc (by rw [hren.outDeg]; exact hbr) (hren.andRead hfeed)
      (by rw [hren.len]; exact hmv) (by rw [hren.fn hmv]; exact hmA)
      (by rw [← hσv]; exact hren.refsInp hmv hrm)
  rcases hleaf with h | h | h
  · refine go b c hb hc (Ne.symm hcb) (fun he => hab (h.trans he.symm))
      (fun he => hca (he.trans h.symm)) (fun σ h1 h2 hσv => ?_)
    have e : σ a = 2 := by rw [h]; exact hσv
    exact ⟨Or.inl e, Or.inr (Or.inl h1), Or.inr (Or.inr h2), by omega, by omega, by omega⟩
  · refine go a c ha hc (Ne.symm hca) (fun he => hab (he.trans h.symm))
      (fun he => hcb (he.trans h.symm)) (fun σ h1 h2 hσv => ?_)
    have e : σ b = 2 := by rw [h]; exact hσv
    exact ⟨Or.inr (Or.inl h1), Or.inl e, Or.inr (Or.inr h2), by omega, by omega, by omega⟩
  · refine go a b ha hb hab (fun he => hca (h.trans he.symm))
      (fun he => hcb (h.trans he.symm)) (fun σ h1 h2 hσv => ?_)
    have e : σ c = 2 := by rw [h]; exact hσv
    exact ⟨Or.inr (Or.inl h1), Or.inr (Or.inr h2), Or.inl e, by omega, by omega, by omega⟩

theorem branch_Ib (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) (hnoAND : NoInputAnd C)
    {v sv mv : Nat} (hsv : sv < C.length) (hmv : mv < C.length) {s : Bool}
    (hfs : (C.getD sv GATE_DEFAULT).fn = .xorLike s)
    (hrs : (C.getD sv GATE_DEFAULT).lhs = .inp v ∨ (C.getD sv GATE_DEFAULT).rhs = .inp v)
    {a0 b0 c0 : Bool} (hfm : (C.getD mv GATE_DEFAULT).fn = .andLike a0 b0 c0)
    (hrm : (C.getD mv GATE_DEFAULT).lhs = .inp v ∨ (C.getD mv GATE_DEFAULT).rhs = .inp v) :
    False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 5 (by omega)
  have hstr := KnuthFiveLower.counterexample_structure r hδ C hmin hlen
  have h9 := hstr.1
  have hopsm := no_extra_input_operand_of_lengthMinimal hmin hprof hmv
  rw [← getD_ops hmv] at hopsm
  have hv : v < 5 := by
    rcases hrm with h | h
    · exact hopsm.1 v h
    · exact hopsm.2 v h
  have hdeg : inpOutDeg C v = 2 := by
    rcases hstr.2.2.2.2.1 v hv with h1 | h2
    · exfalso
      have := KnuthInputAND.only_reader_getD h1 hmv hrm sv hsv (by
        intro he
        rw [he, hfm] at hfs
        cases hfs)
      rw [refsInpB_of_reads hrs] at this
      cases this
    · exact h2
  obtain ⟨tv, hM⟩ := mixedAt_exists r hδ hmin hlen hv hdeg hsv hmv hfs (refsInpB_of_reads hrs)
    hfm (refsInpB_of_reads hrm)
  have hport : ∀ g i, g < C.length → ∀ a b cc : Bool,
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      ((C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) →
      i = v ∧ g = mv :=
    fun g i hg a b cc hfg hgi => and_reads_input r hδ hmin hlen hnoAND hdeg hsv hmv hfs
      (refsInpB_of_reads hrs) hfm (refsInpB_of_reads hrm) hM hg hfg hgi
  have hone : OneNonfeeding C := fun q q' hq hq' hqq s s' hfq hfq' hh hh' =>
    one_nonfeeding r hδ hmin hM.xcount
      (fun g hg a b cc hfg i hgi => (hport g i hg a b cc hfg hgi).1) hq hq' hqq hfq hfq' hh hh'
  obtain ⟨G, hG, hnot, hfirst⟩ := exists_first hwf (by omega)
  obtain ⟨fG, hfG⟩ : ∃ f, (C.getD G GATE_DEFAULT).fn = f := ⟨_, rfl⟩
  cases fG with
  | andLike α β γ => exact first_and r hδ hmin hlen hnoAND hone hv hdeg hport hG hfirst hfG
  | xorLike sG =>
      obtain ⟨q, a, b, c, hch, hbr, hfeed⟩ := first_xor r hδ hmin hlen hone hG hnot hfirst hfG
      exact xor_first_false r hδ hmin hlen hv hM hmv (by rw [hfm]; rfl) (refsInpB_of_reads hrm)
        hch hbr hfeed

end KnuthMixedMerge
