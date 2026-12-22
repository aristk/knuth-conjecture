import KnuthConjecture.Small.KnuthGeneral

set_option autoImplicit false
namespace KnuthCritGeneral
open KnuthMenu KnuthMenuLemmas L4GraphReducedMinimal L4ActualGraphCounts
open L4R4ConeANDResidualClosed

structure CritAt (m s : Nat) (D : Circuit) : Prop where
  hm : 3 ≤ m
  hδ : (m + 1 + s) % 3 = 0
  minimal : LengthMinimalFor (MOD 3 s (m + 1)) D
  len : D.length ≤ 3 * m - 3
  below : KLower m

namespace CritAt
variable {m s : Nat} {D : Circuit}

theorem profile (h : CritAt m s D) : GraphTargetProfile (m + 1) (MOD 3 s (m + 1)) :=
  MOD3_profile s (m + 1) (by have := h.hm; omega)

theorem fix_computes (h : CritAt m s D) (bb : Bool) :
    ∀ x, circuitOutput (fixInput m bb D) x = MOD 3 (s + 2 * bn bb) m x := by
  intro x
  rw [circuitOutput_fixInput, h.minimal.computes, MOD_fixLast]

/-- Both cofactors are noncritical: `K(m, s + 2b) = 3m − 5`. -/
theorem fix_K (h : CritAt m s D) (bb : Bool) : knuthK m (s + 2 * bn bb) = 3 * m - 5 := by
  have h1 := h.hδ
  have h2 := h.hm
  unfold knuthK knuthDelta
  cases bb
  · simp only [bn, Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.add_zero]
    split <;> omega
  · simp only [bn, ite_true]
    split <;> omega

/-- **At most two deletions** after fixing input `m`: three would leave a
circuit for a noncritical `MOD₃` on `m` inputs below `3m − 5`. -/
theorem fix_le_two (h : CritAt m s D) (bb : Bool) (S : List Nat) (hnd : S.Nodup)
    (hS : ∀ q ∈ S, q < D.length ∧ DegenAllX (fixInput m bb D) q) : S.length ≤ 2 := by
  have hm := h.hm
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ :=
    CircuitShortenMany.shorten_many (MOD3_not_const _ m (by omega)) (MOD3_not_proj _ m (by omega))
      D.length (fixInput m bb D) S (WFFrom_fixInput 0 m bb D h.minimal.wf) (h.fix_computes bb) hnd
      (fun q hq => ⟨(hS q hq).1, by rw [fixInput_length]; exact (hS q hq).1, (hS q hq).2⟩)
  rw [fixInput_length] at hdlen
  have hlow := h.below (s + 2 * bn bb) d hdwf hdcomp
  rw [h.fix_K bb] at hlow
  have := h.len
  omega

/-- The same bound with dead positions constified first. -/
theorem constify_le_two (h : CritAt m s D) (bb : Bool) (P : List Nat)
    (val : Nat → Bool) (hP : KnuthConstify.Admissible P val (fixInput m bb D))
    (hPlt : ∀ p ∈ P, p < D.length)
    (hlast : KnuthConstify.Keep P val (fixInput m bb D) (D.length - 1))
    (S : List Nat) (hnd : (P ++ S).Nodup)
    (hS : ∀ q ∈ S, q < D.length ∧
      DegenAllX (KnuthConstify.constify P val (fixInput m bb D)) q) :
    P.length + S.length ≤ 2 := by
  have hm := h.hm
  have hpos : 0 < D.length := by
    have := h.minimal.wf
    have := KnuthR1.size_lower_bound (m + 1) s (by omega) D h.minimal.wf h.minimal.computes
    omega
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ :=
    KnuthConstify.shorten_constify (MOD3_not_const _ m (by omega)) (MOD3_not_proj _ m (by omega))
      (WFFrom_fixInput 0 m bb D h.minimal.wf) (h.fix_computes bb) P val hP
      (fun p hp => by rw [fixInput_length]; exact hPlt p hp) (by rw [fixInput_length]; exact hpos)
      (by rw [fixInput_length]; exact hlast) S hnd
      (fun q hq => ⟨by rw [fixInput_length]; exact (hS q hq).1, (hS q hq).2⟩)
  rw [fixInput_length] at hdlen
  have hlow := h.below (s + 2 * bn bb) d hdwf hdcomp
  rw [h.fix_K bb] at hlow
  have := h.len
  omega

/-- Input `m` is read at most twice. -/
theorem deg_last_le_two (h : CritAt m s D) : inpOutDeg D m ≤ 2 := by
  have := h.fix_le_two false (inpReaders D m) (inpReaders_nodup D m) (fun q hq => by
    obtain ⟨hql, href⟩ := mem_inpReaders hq
    exact ⟨hql, fixInput_degenAllX m false D h.minimal.wf q hql href⟩)
  rwa [inpReaders_length] at this

theorem reads_const_degen (h : CritAt m s D) (bb : Bool) {g t : Nat}
    (hg : g < D.length) (cc : Bool)
    (hconst : ∀ x, (runCircuitAux x [] (fixInput m bb D)).getD g false = cc)
    (ht : t ∈ gateReaders D g) : t < D.length ∧ DegenAllX (fixInput m bb D) t := by
  have hwf1 := WFFrom_fixInput 0 m bb D h.minimal.wf
  have hread1 : gateReaders (fixInput m bb D) g = gateReaders D g :=
    gateReaders_map D g _ (fun gd => refsGateB_fixInputGate m bb gd g)
  have hmem : t ∈ g :: gateReaders (fixInput m bb D) g := by
    rw [hread1]
    exact List.mem_cons_of_mem _ ht
  obtain ⟨hql, hdg⟩ := cone_degen hwf1 g (by rw [fixInput_length]; exact hg) cc hconst t hmem
  exact ⟨by rwa [fixInput_length] at hql, hdg⟩

/-- **K1 at input `m`.** -/
theorem K1_last (h : CritAt m s D) (g : Nat) (hg : g < D.length) (a b cc : Bool)
    (hfn : (D.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hread : (D.get ⟨g, hg⟩).lhs = .inp m ∨ (D.get ⟨g, hg⟩).rhs = .inp m) : False := by
  have hm := h.hm
  have hmin := h.minimal
  obtain ⟨bb, hbb⟩ : ∃ bb, ((D.get ⟨g, hg⟩).lhs = .inp m ∧ bb = a) ∨
      ((D.get ⟨g, hg⟩).rhs = .inp m ∧ bb = b) := by
    rcases hread with h | h
    · exact ⟨a, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨b, Or.inr ⟨h, rfl⟩⟩
  have hconst := blocked_const hmin.wf g hg a b cc hfn
    (by rcases hbb with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl ⟨h, trivial⟩; exact Or.inr h) bb hbb
  have hwf1 := WFFrom_fixInput 0 m bb D hmin.wf
  have hg1 : g < (fixInput m bb D).length := by rw [fixInput_length]; exact hg
  have hread1 : gateReaders (fixInput m bb D) g = gateReaders D g :=
    gateReaders_map D g _ (fun gd => refsGateB_fixInputGate m bb gd g)
  have hnotlast : g + 1 ≠ D.length := fun he =>
    blocked_output_false (m := m) (by omega) hmin.wf hmin.computes g hg he a b cc hfn bb hbb
  have hlive := gates_live_of_lengthMinimal hmin g (by omega)
  by_cases hbranch : 2 ≤ gateOutDeg D g
  · have h' := h.fix_le_two bb (g :: gateReaders (fixInput m bb D) g) (cone_nodup hwf1 g)
      (fun q hq => by
        obtain ⟨hql, hdg⟩ := cone_degen hwf1 g hg1 cc hconst q hq
        exact ⟨by rwa [fixInput_length] at hql, hdg⟩)
    rw [List.length_cons, hread1, gateReaders_length] at h'
    omega
  have hdegg : gateOutDeg D g = 1 := by omega
  obtain ⟨t, ht, hgt⟩ := exists_reader_of_pos hlive
  have htr : t ∈ gateReaders D g := List.mem_filter.mpr ⟨List.mem_range.mpr ht, hgt⟩
  have hgi : refsInpB (D.getD g GATE_DEFAULT) m = true := by
    rw [getD_eq_get_of_lt D g hg]
    rcases hbb with ⟨hl, _⟩ | ⟨hr, _⟩
    · unfold refsInpB; rw [hl]; simp
    · unfold refsInpB; rw [hr]; simp
  by_cases hin2 : 2 ≤ inpOutDeg D m
  · have hti := KnuthBlockedReaders.private_reader_no_shared_input hmin ht hdegg hgt hgi
    have htm : t ∉ inpReaders D m := by
      intro h
      have := (List.mem_filter.mp h).2
      rw [hti] at this
      contradiction
    have h' := h.fix_le_two bb (t :: inpReaders D m)
      (List.nodup_cons.mpr ⟨htm, inpReaders_nodup D m⟩) (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h.reads_const_degen bb hg cc hconst htr
        · obtain ⟨hql, href⟩ := mem_inpReaders hq
          exact ⟨hql, fixInput_degenAllX m bb D hmin.wf q hql href⟩)
    rw [List.length_cons, inpReaders_length] at h'
    omega
  have hdeg1 : inpOutDeg D m = 1 := by
    have := inputs_live_of_lengthMinimal hmin h.profile m (by omega)
    omega
  have hops := no_extra_input_operand_of_lengthMinimal hmin h.profile hg
  have hnoconst := no_const_operand_of_lengthMinimal hmin h.profile hg
  have hnodup := no_duplicate_operand_of_lengthMinimal hmin h.profile hg
  have hget := getD_eq_get_of_lt D g hg
  have hfnD : (D.getD g GATE_DEFAULT).fn = .andLike a b cc := by rw [hget]; exact hfn
  have gate_case : ∀ (k : Nat) (bk : Bool),
      (((D.get ⟨g, hg⟩).lhs = .gate k ∧ bk = a) ∨ ((D.get ⟨g, hg⟩).rhs = .gate k ∧ bk = b)) →
      False := by
    intro k bk hk
    have hkg : k < g := by
      have hok := WFFrom_get 0 D hmin.wf g hg
      rcases hk with ⟨h, _⟩ | ⟨h, _⟩
      · have := hok.1; rw [h] at this; simpa [wireRefOk] using this
      · have := hok.2; rw [h] at this; simpa [wireRefOk] using this
    have hpriv : gateOutDeg D k ≤ 1 :=
      KnuthOutputGuard.deg_one_and_operand_private (m + 1) s (by omega) hmin m (by omega) hdeg1 g
        hg a b cc hfnD k bk (by rw [hget]; exact hread) (by rw [hget]; exact hk)
    have hgk : refsGateB (D.getD g GATE_DEFAULT) k = true := by
      rw [hget]
      rcases hk with ⟨h, _⟩ | ⟨h, _⟩
      · exact KnuthCritical.refsGateB_of_lhs h
      · exact KnuthCritical.refsGateB_of_rhs h
    have honly := KnuthCritical.only_reader hpriv hg hgk
    let P : List Nat := [g, k]
    let val : Nat → Bool := fun q => if q = g then cc else false
    have hadm : KnuthConstify.Admissible P val (fixInput m bb D) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · left
        intro x
        rw [hconst x]
        simp [val]
      · rw [List.mem_singleton] at hp
        subst hp
        right
        intro q hq hqk
        have hq' : q < D.length := by rwa [fixInput_length] at hq
        have hqD : refsGateB (D.getD q GATE_DEFAULT) p = true := by
          have e : (fixInput m bb D).getD q GATE_DEFAULT =
              fixInputGate m bb (D.getD q GATE_DEFAULT) :=
            KnuthShortenTrack.getD_map_gate _ D hq'
          rw [← refsGateB_fixInputGate m bb _ p, ← e,
            getD_eq_get_of_lt (fixInput m bb D) q hq]
          rcases hqk with h | h
          · exact KnuthCritical.refsGateB_of_lhs h
          · exact KnuthCritical.refsGateB_of_rhs h
        rw [honly q hq' hqD]
        exact List.mem_cons_self
    have hPlt : ∀ p ∈ P, p < D.length := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hg
      · rw [List.mem_singleton] at hp
        omega
    have htg : g < t := by
      obtain ⟨_, hr⟩ := mem_gateReaders htr
      have hok := WFFrom_get 0 D hmin.wf t ht
      rcases hr with h | h
      · have := hok.1; rw [h] at this; simpa [wireRefOk] using this
      · have := hok.2; rw [h] at this; simpa [wireRefOk] using this
    have hkeep : KnuthConstify.Keep P val (fixInput m bb D) (D.length - 1) := by
      left
      intro h
      rcases List.mem_cons.mp h with h | h
      · omega
      · rw [List.mem_singleton] at h
        omega
    have htP : t ∉ P := by
      intro h
      rcases List.mem_cons.mp h with h | h
      · omega
      · rw [List.mem_singleton] at h
        omega
    have hS : ∀ q ∈ [t], q < D.length ∧
        DegenAllX (KnuthConstify.constify P val (fixInput m bb D)) q := by
      intro q hq
      rw [List.mem_singleton] at hq
      subst hq
      refine ⟨ht, KnuthConstify.constify_degen_reader val hwf1 hg1 List.mem_cons_self
        (by rw [fixInput_length]; exact ht) htP ?_⟩
      have hq1 : q ∈ gateReaders (fixInput m bb D) g := by rw [hread1]; exact htr
      obtain ⟨_, hr⟩ := mem_gateReaders hq1
      exact hr
    have hnd : (P ++ [t]).Nodup := by
      have h1 : g ≠ k := by omega
      have h2 : g ≠ t := by omega
      have h3 : k ≠ t := by omega
      simp [P, h1, h2, h3]
    have h' := h.constify_le_two bb P val hadm hPlt hkeep [t] hnd hS
    simp [P] at h'
  rcases hbb with ⟨hl, _⟩ | ⟨hr, _⟩
  · cases hw : (D.get ⟨g, hg⟩).rhs with
    | inp j =>
        have hj := hops.2 j hw
        have hjm : m ≠ j := fun h => hnodup (by rw [hl, hw, h])
        have := KnuthInputAND.direct_and_degrees (m + 1) s (by omega) D hmin hg (by omega) hj hjm
          a b cc hfnD (by rw [hget]; exact hl) (by rw [hget]; exact hw)
        omega
    | const c0 => exact hnoconst (Or.inr ⟨c0, hw⟩)
    | gate k => exact gate_case k b (Or.inr ⟨hw, rfl⟩)
  · cases hw : (D.get ⟨g, hg⟩).lhs with
    | inp j =>
        have hj := hops.1 j hw
        have hjm : j ≠ m := fun h => hnodup (by rw [hr, hw, h])
        have := KnuthInputAND.direct_and_degrees (m + 1) s (by omega) D hmin hg hj (by omega) hjm
          a b cc hfnD (by rw [hget]; exact hw) (by rw [hget]; exact hr)
        omega
    | const c0 => exact hnoconst (Or.inl ⟨c0, hw⟩)
    | gate k => exact gate_case k a (Or.inl ⟨hw, rfl⟩)

/-- A renamed copy of a critical optimum is critical. -/
theorem swap (h : CritAt m s D) {i : Nat} (hi : i < m + 1) : CritAt m s (relabel (swapIdx i m) D) :=
  ⟨h.hm, h.hδ,
    lengthMinimalFor_of_same_length h.minimal (WFFrom_relabel _ 0 D h.minimal.wf)
      (computes_swap s (m + 1) i m hi (by omega) D h.minimal.computes) (relabel_length _ D),
    by rw [relabel_length]; exact h.len, h.below⟩

theorem K1 (h : CritAt m s D) (g : Nat) (hg : g < D.length) (a b cc : Bool)
    (hfn : (D.getD g GATE_DEFAULT).fn = .andLike a b cc) (i : Nat)
    (hread : (D.getD g GATE_DEFAULT).lhs = .inp i ∨ (D.getD g GATE_DEFAULT).rhs = .inp i) :
    False := by
  have hops := no_extra_input_operand_of_lengthMinimal h.minimal h.profile hg
  rw [← KnuthHeightLemma.getD_ops hg] at hops
  have hi : i < m + 1 := by
    rcases hread with hr | hr
    · exact hops.1 i hr
    · exact hops.2 i hr
  let σ := swapIdx i m
  have hg' : g < (relabel σ D).length := by rw [relabel_length]; exact hg
  have hget : (relabel σ D).get ⟨g, hg'⟩ = relabelGate σ (D.getD g GATE_DEFAULT) := by
    rw [← getD_eq_get_of_lt _ g hg']
    exact KnuthCritTransfer.relabel_getD σ hg
  refine (h.swap hi).K1_last g hg' a b cc (by rw [hget]; exact hfn) ?_
  rw [hget]
  have hσ : relabelWire σ (.inp i) = .inp m := congrArg Wire.inp (swapIdx_self i m)
  rcases hread with hr | hr
  · left
    show relabelWire σ _ = _
    rw [hr, hσ]
  · right
    show relabelWire σ _ = _
    rw [hr, hσ]

/-- Every input of a critical optimum is read at most twice. -/
theorem deg_le_two (h : CritAt m s D) {i : Nat} (hi : i < m + 1) : inpOutDeg D i ≤ 2 := by
  have := (h.swap hi).deg_last_le_two
  rwa [inpOutDeg_swap] at this

end CritAt

end KnuthCritGeneral
