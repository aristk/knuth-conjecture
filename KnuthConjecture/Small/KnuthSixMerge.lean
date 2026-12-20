import KnuthConjecture.Small.KnuthSixTight

set_option autoImplicit false
namespace KnuthSixMixed
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma KnuthInputAndBranch KnuthMixedBranch KnuthMixedChain KnuthMixedMerge
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

theorem fix_budget5 {r : Nat} {C : Circuit} (hwf : WFFrom 0 C)
    (hcomp : ∀ x, circuitOutput C x = MOD 3 r 5 x) (b : Bool)
    (S : List Nat) (hnd : S.Nodup)
    (hS : ∀ q ∈ S, q < C.length ∧ DegenAllX (fixInput 4 b C) q) :
    knuthK 4 (r + 2 * bn b) + S.length ≤ C.length := by
  have hcomp' : ∀ x, circuitOutput (fixInput 4 b C) x = MOD 3 (r + 2 * bn b) 4 x := by
    intro x
    rw [circuitOutput_fixInput, hcomp, MOD_fixLast]
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ := CircuitShortenMany.shorten_many
    (MOD3_not_const _ 4 (by omega)) (MOD3_not_proj _ 4 (by omega))
    C.length (fixInput 4 b C) S (WFFrom_fixInput 0 4 b C hwf) hcomp' hnd
    (fun q hq => ⟨(hS q hq).1, by simpa using (hS q hq).1, (hS q hq).2⟩)
  have hlow := kLower_four (r + 2 * bn b) d hdwf hdcomp
  rw [fixInput_length] at hdlen
  omega

theorem and_blocking5 {C : Circuit} (hwf : WFFrom 0 C) {g : Nat} (hg : g < C.length)
    (hA : isAndFn (C.getD g GATE_DEFAULT).fn = true)
    (hr : refsInpB (C.getD g GATE_DEFAULT) 4 = true) :
    ∃ b, KnuthPlusTwo.ConstAt 4 b C g := by
  obtain ⟨a, b, cc, hf⟩ := and_of_isAndFn hA
  rcases reads_of_refsInpB hr with hl | hr
  · refine ⟨a, cc, fun x => ?_⟩
    rw [runCircuitAux_fixInput, gate_value hwf hg, hf, hl]
    simp [getWire, upd, evalGate]
  · refine ⟨b, cc, fun x => ?_⟩
    rw [runCircuitAux_fixInput, gate_value hwf hg, hf, hr]
    simp [getWire, upd, evalGate]

theorem cheap_not_const5 {r : Nat} {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 10)
    (hdeg : 3 ≤ inpOutDeg C 4) (b : Bool) (hb : knuthK 4 (r + 2 * bn b) = 7)
    {g : Nat} (hg : g < C.length) (hc : KnuthPlusTwo.ConstAt 4 b C g) : False := by
  obtain ⟨t, _, ht, htN, htd⟩ := KnuthPlusTwo.exit_of_const (by omega) hmin b
    C.length g (by omega) hg hc
  have h := fix_budget5 hmin.wf hmin.computes b (t :: inpReaders C 4)
    (List.nodup_cons.mpr ⟨htN, inpReaders_nodup C 4⟩) (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨ht, htd⟩
      · obtain ⟨hql, hqr⟩ := mem_inpReaders hq
        exact ⟨hql, fixInput_degenAllX 4 b C hmin.wf q hql hqr⟩)
  rw [hb, List.length_cons, inpReaders_length] at h
  omega

/-- In an optimal five-input MOD circuit of size at most ten, an input of
degree at least three has at most one AND reader. -/
theorem ten_three_two_last {r : Nat} {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 10)
    (hdeg : 3 ≤ inpOutDeg C 4) {g h : Nat} (hg : g < C.length) (hh : h < C.length)
    (hgh : g ≠ h) (hgA : isAndFn (C.getD g GATE_DEFAULT).fn = true)
    (hhA : isAndFn (C.getD h GATE_DEFAULT).fn = true)
    (hgr : refsInpB (C.getD g GATE_DEFAULT) 4 = true)
    (hhr : refsInpB (C.getD h GATE_DEFAULT) 4 = true) : False := by
  obtain ⟨b, hb⟩ : ∃ b, knuthK 4 (r + 2 * bn b) = 7 := by
    by_cases hr : r % 3 = 2
    · refine ⟨true, ?_⟩
      change 7 - (if (4 + (r + 2)) % 3 = 0 then 1 else 0) = 7
      split <;> omega
    · refine ⟨false, ?_⟩
      change 7 - (if (4 + r) % 3 = 0 then 1 else 0) = 7
      split <;> omega
  obtain ⟨bg, hcg⟩ := and_blocking5 hmin.wf hg hgA hgr
  obtain ⟨bh, hch⟩ := and_blocking5 hmin.wf hh hhA hhr
  have hgb : bg ≠ b := fun he => cheap_not_const5 hmin hlen hdeg b hb hg (he ▸ hcg)
  have hhb : bh ≠ b := fun he => cheap_not_const5 hmin hlen hdeg b hb hh (he ▸ hch)
  have he : bg = bh := by cases b <;> cases bg <;> cases bh <;> simp_all
  subst bh
  obtain ⟨S, hnd, hSl, hS⟩ := KnuthPlusTwo.readers_plus_two (by omega) hmin bg
    hg hh hgh hgr hhr hcg hch
  have h := fix_budget5 hmin.wf hmin.computes bg S hnd hS
  have hlow : 6 ≤ knuthK 4 (r + 2 * bn bg) := by
    unfold knuthK knuthDelta
    split <;> omega
  omega

theorem ten_three_two_at {r i : Nat} {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 10) (hi : i < 5)
    (hdeg : 3 ≤ inpOutDeg C i) {g h : Nat} (hg : g < C.length) (hh : h < C.length)
    (hgh : g ≠ h) (hgA : isAndFn (C.getD g GATE_DEFAULT).fn = true)
    (hhA : isAndFn (C.getD h GATE_DEFAULT).fn = true)
    (hgr : refsInpB (C.getD g GATE_DEFAULT) i = true)
    (hhr : refsInpB (C.getD h GATE_DEFAULT) i = true) : False := by
  let σ := swapIdx i 4
  have hdmin : LengthMinimalFor (MOD 3 r 5) (relabel σ C) :=
    lengthMinimalFor_of_same_length hmin (WFFrom_relabel σ 0 C hmin.wf)
      (computes_swap r 5 i 4 hi (by omega) C hmin.computes) (relabel_length σ C)
  have hin : ∀ t, t < C.length → refsInpB (C.getD t GATE_DEFAULT) i = true →
      refsInpB ((relabel σ C).getD t GATE_DEFAULT) 4 = true := by
    intro t ht hr
    apply refsInpB_of_reads
    rw [relabel_getD σ ht]
    rcases reads_of_refsInpB hr with hl | hr
    · left
      change relabelWire σ _ = _
      rw [hl]
      exact congrArg Wire.inp (swapIdx_self i 4)
    · right
      change relabelWire σ _ = _
      rw [hr]
      exact congrArg Wire.inp (swapIdx_self i 4)
  exact ten_three_two_last hdmin (by simpa using hlen) (by simpa [σ, inpOutDeg_swap] using hdeg)
    (by simpa using hg) (by simpa using hh) hgh
    (by rw [relabel_getD σ hg]; exact hgA) (by rw [relabel_getD σ hh]; exact hhA)
    (hin g hg hgr) (hin h hh hhr)

/-- Merge input 5 into input 4 and rewire the readers of `p` to input 3. -/
def mergedRewire6 (C : Circuit) (p : Nat) (s : Bool) : Circuit :=
  rewireCircuit p (.inp 3) s (mergeLast 5 C)

theorem mergedRewire6_length (C : Circuit) (p : Nat) (s : Bool) :
    (mergedRewire6 C p s).length = C.length := by simp [mergedRewire6]

theorem mergeLast5_getD {D : Circuit} {t : Nat} (ht : t < D.length) :
    (mergeLast 5 D).getD t GATE_DEFAULT =
      negGate 4 (relabelGate (mergeMap 5) (D.getD t GATE_DEFAULT)) := by
  show ((D.map (relabelGate (mergeMap 5))).map (negGate 4)).getD t GATE_DEFAULT = _
  rw [getD_map_gate _ _ (by simpa using ht), getD_map_gate _ D ht]

theorem mergedRewire6_getD {C : Circuit} {t : Nat} (ht : t < C.length) (p : Nat) (s : Bool) :
    (mergedRewire6 C p s).getD t GATE_DEFAULT =
      rewireGate p (.inp 3) s (negGate 4 (relabelGate (mergeMap 5) (C.getD t GATE_DEFAULT))) := by
  rw [mergedRewire6, rewireCircuit, getD_map_gate _ _ (by simpa using ht), mergeLast5_getD ht]

theorem rewire3_gate_iff (p j : Nat) (w : Wire) :
    rewireWire p (.inp 3) w = .gate j ↔ w = .gate j ∧ j ≠ p := by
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

theorem mergedRewire6_reads {C : Circuit} {t j : Nat} (ht : t < C.length) (p : Nat) (s : Bool)
    (hr : refsGateB ((mergedRewire6 C p s).getD t GATE_DEFAULT) j = true) :
    refsGateB (C.getD t GATE_DEFAULT) j = true ∧ j ≠ p := by
  rw [mergedRewire6_getD ht] at hr
  rcases reads_of_refsGateB hr with hl | hr
  · change rewireWire p (.inp 3) (relabelWire (mergeMap 5) _) = .gate j at hl
    obtain ⟨hl, hne⟩ := (rewire3_gate_iff p j _).mp hl
    exact ⟨refs_of_reads (Or.inl ((relabelWire_gate_iff _ _ _).mp hl)), hne⟩
  · change rewireWire p (.inp 3) (relabelWire (mergeMap 5) _) = .gate j at hr
    obtain ⟨hr, hne⟩ := (rewire3_gate_iff p j _).mp hr
    exact ⟨refs_of_reads (Or.inr ((relabelWire_gate_iff _ _ _).mp hr)), hne⟩

/-- The input and root ports after merging at six inputs. -/
structure MergeImage3 (C : Circuit) (q p : Nat) (d : Circuit) (π : Nat → Nat) : Prop where
  lt : ∀ t, t < C.length → t ≠ q → t ≠ p → π t < d.length
  inj : ∀ t u, t < C.length → u < C.length → t ≠ q → t ≠ p → u ≠ q → u ≠ p →
    π t = π u → t = u
  kind : ∀ t, t < C.length → t ≠ q → t ≠ p →
    isAndFn (d.getD (π t) GATE_DEFAULT).fn = isAndFn (C.getD t GATE_DEFAULT).fn
  lhs_input : ∀ t, t < C.length → t ≠ q → t ≠ p →
    (C.getD t GATE_DEFAULT).lhs = .inp 3 → (d.getD (π t) GATE_DEFAULT).lhs = .inp 3
  rhs_input : ∀ t, t < C.length → t ≠ q → t ≠ p →
    (C.getD t GATE_DEFAULT).rhs = .inp 3 → (d.getD (π t) GATE_DEFAULT).rhs = .inp 3
  lhs_root : ∀ t, t < C.length → t ≠ q → t ≠ p →
    (C.getD t GATE_DEFAULT).lhs = .gate p → (d.getD (π t) GATE_DEFAULT).lhs = .inp 3
  rhs_root : ∀ t, t < C.length → t ≠ q → t ≠ p →
    (C.getD t GATE_DEFAULT).rhs = .gate p → (d.getD (π t) GATE_DEFAULT).rhs = .inp 3

/-- **The six-input merge** (`merge_image` at `n = 6`). Rewire the collapsed
root, constify it and its private child, and shorten: an optimal ten-gate
`MOD₃^{5,r+1}` circuit. -/
theorem merge_image6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {q p : Nat} (hqp : q < p) (hp : p + 1 < C.length)
    (hqonly : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) q = true → t = p)
    (s : Bool) (hval : ∀ x, (runCircuitAux x [] (mergeLast 5 C)).getD p false = xor (x 3) s) :
    ∃ d π, LengthMinimalFor (MOD 3 (r + 1) 5) d ∧ d.length = 10 ∧ MergeImage3 C q p d π := by
  let R := mergedRewire6 C p s
  let E := KnuthConstify.constify [q, p] (fun _ => false) R
  have hRl : R.length = C.length := mergedRewire6_length C p s
  have hEl : E.length = C.length := by simp [E, hRl]
  have hRw : WFFrom 0 R := WFFrom_rewireCircuit 0 p (.inp 3) s
    (fun _ h => Wire.noConfusion h) _ (WFFrom_mergeLast 5 C hmin.wf)
  have hEw : WFFrom 0 E := KnuthConstify.WFFrom_constify _ _ _ hRw
  have hP : KnuthConstify.Admissible [q, p] (fun _ => false) R := by
    intro j hj
    right
    intro t ht hr
    have htC : t < C.length := by omega
    have hrr : refsGateB (R.getD t GATE_DEFAULT) j = true := by
      rw [getD_eq_get_of_lt R t ht]
      exact refs_of_reads hr
    obtain ⟨hread, hne⟩ := mergedRewire6_reads htC p s hrr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    rcases hj with rfl | rfl
    · exact Or.inr (hqonly t htC hread)
    · exact (hne rfl).elim
  have hkeep : KnuthConstify.Keep [q, p] (fun _ => false) R (R.length - 1) := by
    left
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hEc : ∀ x, circuitOutput E x = MOD 3 (r + 1) 5 x := by
    intro x
    rw [KnuthConstify.constify_output hRw hP (by omega) hkeep]
    have he := rewireCircuit_correct p (.inp 3) s x (mergeLast 5 C)
      (WFFrom_mergeLast 5 C hmin.wf) (by simpa using (show p < C.length by omega))
      (fun _ h => Wire.noConfusion h) (hval x)
    change runCircuitAux x [] (mergeLast 5 C) = runCircuitAux x [] R at he
    change (runCircuitAux x [] R).getLastD false = _
    rw [← he]
    change circuitOutput (mergeLast (4 + 1) C) x = _
    rw [circuitOutput_mergeLast, hmin.computes, MOD_mergeLast]
  have hnd : ([q, p] : List Nat).Nodup := by simp [show q ≠ p by omega]
  have hS : ∀ t ∈ ([q, p] : List Nat), t < E.length ∧ LocalDegen E t := by
    intro t ht
    have htC : t < C.length := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      omega
    exact ⟨by omega, Or.inl ⟨false, KnuthConstify.constify_value_mem _ hRw (by omega) ht⟩⟩
  obtain ⟨d, hdw, hdc, hdl, _, _, hex⟩ := shorten_graph_exact
    (MOD3_not_const _ 5 (by omega)) (MOD3_not_proj _ 5 (by omega)) hEw hEc hnd hS
  have hK : knuthK 5 (r + 1) = 10 := by
    unfold knuthK knuthDelta
    split <;> omega
  have hlow := KnuthFiveExact.kLower_five (r + 1) d hdw hdc
  rw [hK] at hlow
  have hd10 : d.length = 10 := by simp only [List.length_cons, List.length_nil] at hdl; omega
  obtain ⟨_, _, π, hgraph⟩ := hex (by
    simp only [List.length_cons, List.length_nil] at hdl ⊢
    omega)
  have hdmin : LengthMinimalFor (MOD 3 (r + 1) 5) d := ⟨hdw, hdc, fun d' hw hc => by
    have h := KnuthFiveExact.kLower_five (r + 1) d' hw hc
    rw [hK] at h
    omega⟩
  have hnot : ∀ t, t ≠ q → t ≠ p → t ∉ ([q, p] : List Nat) := by
    intro t htq htp
    simpa using And.intro htq htp
  have hsurv : ∀ t, t < C.length → t ≠ q → t ≠ p →
      Survives ((mergedRewire6 C p s).getD t GATE_DEFAULT) (d.getD (π t) GATE_DEFAULT) := by
    intro t ht htq htp
    have h := hgraph.2.2.1 t (by omega) (hnot t htq htp)
    rw [constify_getD_not_mem _ R (by omega) (hnot t htq htp)] at h
    exact h
  refine ⟨d, π, hdmin, hd10, ?_⟩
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
    rw [mergedRewire6_getD ht] at h
    rw [(survives_rewire p (.inp 3) s _).1] at h
    have hk : isAndFn (negGate 4 (relabelGate (mergeMap 5) (C.getD t GATE_DEFAULT))).fn =
        isAndFn (C.getD t GATE_DEFAULT).fn := by
      change isAndFn (KnuthMenu.negFn _ _ (C.getD t GATE_DEFAULT).fn) = _
      cases (C.getD t GATE_DEFAULT).fn <;> rfl
    exact h.trans hk
  · intro t ht htq htp hi
    apply (hsurv t ht htq htp).2.1 3
    rw [mergedRewire6_getD ht]
    change rewireWire p (.inp 3) (relabelWire (mergeMap 5) _) = _
    rw [hi]
    rfl
  · intro t ht htq htp hi
    apply (hsurv t ht htq htp).2.2 3
    rw [mergedRewire6_getD ht]
    change rewireWire p (.inp 3) (relabelWire (mergeMap 5) _) = _
    rw [hi]
    rfl
  · intro t ht htq htp hi
    apply (hsurv t ht htq htp).2.1 3
    rw [mergedRewire6_getD ht]
    change rewireWire p (.inp 3) (relabelWire (mergeMap 5) _) = _
    rw [hi]
    simp [relabelWire, rewireWire]
  · intro t ht htq htp hi
    apply (hsurv t ht htq htp).2.2 3
    rw [mergedRewire6_getD ht]
    change rewireWire p (.inp 3) (relabelWire (mergeMap 5) _) = _
    rw [hi]
    simp [relabelWire, rewireWire]

end KnuthSixMixed
