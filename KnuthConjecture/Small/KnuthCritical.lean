import KnuthConjecture.Foundations.BooleanRing
import KnuthConjecture.Small.KnuthCriticalShift
import KnuthConjecture.Small.KnuthHeight
import KnuthConjecture.Small.KnuthOutputGuard
import KnuthConjecture.Small.KnuthShortenTrack

set_option autoImplicit false
namespace KnuthCritical
open KnuthMenu KnuthMenuLemmas KnuthShift KnuthCofactorParity
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- The critical object: a well-formed six-gate circuit for `MOD₃^{4,2}`. -/
structure Crit (D : Circuit) : Prop where
  wf : WFFrom 0 D
  computes : ∀ x, circuitOutput D x = MOD 3 2 4 x
  len : D.length = 6

theorem Crit.minimal {D : Circuit} (h : Crit D) : LengthMinimalFor (MOD 3 2 4) D :=
  L4SixGateActualSlack.lengthMinimalFor_of_sixGateMOD3_4 2 (by omega) D ⟨h.wf, h.computes, h.len⟩

theorem crit_profile : GraphTargetProfile 4 (MOD 3 2 4) := MOD3_profile 2 4 (by omega)

theorem refsGateB_of_lhs {gd : GateDef} {k : Nat} (h : gd.lhs = .gate k) :
    refsGateB gd k = true := by
  unfold refsGateB; rw [h]; simp

theorem refsGateB_of_rhs {gd : GateDef} {k : Nat} (h : gd.rhs = .gate k) :
    refsGateB gd k = true := by
  unfold refsGateB; rw [h]; simp

/-- A gate of out-degree at most one read by `t` is read only by `t`. -/
theorem only_reader {c : Circuit} {p t : Nat} (hdeg : gateOutDeg c p ≤ 1) (ht : t < c.length)
    (hread : refsGateB (c.getD t GATE_DEFAULT) p = true) :
    ∀ q, q < c.length → refsGateB (c.getD q GATE_DEFAULT) p = true → q = t := by
  intro q hq hqr
  have hqm : q ∈ gateReaders c p := List.mem_filter.mpr ⟨List.mem_range.mpr hq, hqr⟩
  have htm : t ∈ gateReaders c p := List.mem_filter.mpr ⟨List.mem_range.mpr ht, hread⟩
  have h1 : gateOutDeg c p = 1 := by
    have := List.length_pos_of_mem htm
    rw [gateReaders_length] at this
    omega
  rw [KnuthHeight.gateReaders_eq_single h1 htm, List.mem_singleton] at hqm
  exact hqm

theorem exists_index_of_mem {c : Circuit} {gd : GateDef} (h : gd ∈ c) :
    ∃ t, t < c.length ∧ c.getD t GATE_DEFAULT = gd := by
  obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp h
  refine ⟨t, ht, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some, he]

theorem crit_fix_computes {D : Circuit} (hD : Crit D) (bb : Bool) :
    ∀ x, circuitOutput (fixInput 3 bb D) x = MOD 3 (2 + 2 * bn bb) 3 x := by
  intro x
  rw [circuitOutput_fixInput, hD.computes, MOD_fixLast]

theorem crit_three_lower {d : Circuit} (bb : Bool) (hwf : WFFrom 0 d)
    (hcomp : ∀ x, circuitOutput d x = MOD 3 (2 + 2 * bn bb) 3 x) : 4 ≤ d.length := by
  cases bb
  · exact L3StructuralLower.lower_ge_four 2 (Or.inr rfl) hwf (fun x => by rw [hcomp]; rfl)
  · exact L3StructuralLower.lower_ge_four 1 (Or.inl rfl) hwf (fun x => by
      rw [hcomp, MOD_mod_residue]
      rfl)

/-- **At most two deletions.** After fixing input 3 of a critical circuit, no
three positions are degenerate: the rest would compute `MOD₃` on three inputs
with three gates, below `L(3,1) = L(3,2) = 4`. -/
theorem crit_fix_le_two {D : Circuit} (hD : Crit D) (bb : Bool) (S : List Nat) (hnd : S.Nodup)
    (hS : ∀ q ∈ S, q < D.length ∧ DegenAllX (fixInput 3 bb D) q) : S.length ≤ 2 := by
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ :=
    CircuitShortenMany.shorten_many (MOD3_not_const _ 3 (by omega)) (MOD3_not_proj _ 3 (by omega))
      D.length (fixInput 3 bb D) S (WFFrom_fixInput 0 3 bb D hD.wf) (crit_fix_computes hD bb) hnd
      (fun q hq => ⟨(hS q hq).1, by rw [fixInput_length]; exact (hS q hq).1, (hS q hq).2⟩)
  rw [fixInput_length, hD.len] at hdlen
  have := crit_three_lower bb hdwf (fun x => by rw [hdcomp, ← crit_fix_computes hD bb])
  omega

/-- The same bound with dead positions constified first. -/
theorem crit_constify_le_two {D : Circuit} (hD : Crit D) (bb : Bool) (P : List Nat)
    (val : Nat → Bool) (hP : KnuthConstify.Admissible P val (fixInput 3 bb D))
    (hPlt : ∀ p ∈ P, p < D.length)
    (hlast : KnuthConstify.Keep P val (fixInput 3 bb D) (D.length - 1))
    (S : List Nat) (hnd : (P ++ S).Nodup)
    (hS : ∀ q ∈ S, q < D.length ∧
      DegenAllX (KnuthConstify.constify P val (fixInput 3 bb D)) q) :
    P.length + S.length ≤ 2 := by
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ :=
    KnuthConstify.shorten_constify (MOD3_not_const _ 3 (by omega)) (MOD3_not_proj _ 3 (by omega))
      (WFFrom_fixInput 0 3 bb D hD.wf) (crit_fix_computes hD bb) P val hP
      (fun p hp => by rw [fixInput_length]; exact hPlt p hp) (by rw [fixInput_length, hD.len]; omega)
      (by rw [fixInput_length]; exact hlast) S hnd
      (fun q hq => ⟨by rw [fixInput_length]; exact (hS q hq).1, (hS q hq).2⟩)
  rw [fixInput_length, hD.len] at hdlen
  have := crit_three_lower bb hdwf (fun x => by rw [hdcomp, ← crit_fix_computes hD bb])
  omega

theorem reads_const_degen {D : Circuit} (hD : Crit D) (bb : Bool) {g t : Nat}
    (hg : g < D.length) (cc : Bool)
    (hconst : ∀ x, (runCircuitAux x [] (fixInput 3 bb D)).getD g false = cc)
    (ht : t ∈ gateReaders D g) : t < D.length ∧ DegenAllX (fixInput 3 bb D) t := by
  have hwf1 := WFFrom_fixInput 0 3 bb D hD.wf
  have hread1 : gateReaders (fixInput 3 bb D) g = gateReaders D g :=
    gateReaders_map D g _ (fun gd => refsGateB_fixInputGate 3 bb gd g)
  have hmem : t ∈ g :: gateReaders (fixInput 3 bb D) g := by
    rw [hread1]
    exact List.mem_cons_of_mem _ ht
  obtain ⟨hql, hdg⟩ := cone_degen hwf1 g (by rw [fixInput_length]; exact hg) cc hconst t hmem
  exact ⟨by rwa [fixInput_length] at hql, hdg⟩

/-- **K1 at input 3.** -/
theorem crit_K1_last {D : Circuit} (hD : Crit D) (g : Nat) (hg : g < D.length) (a b cc : Bool)
    (hfn : (D.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hread : (D.get ⟨g, hg⟩).lhs = .inp 3 ∨ (D.get ⟨g, hg⟩).rhs = .inp 3) : False := by
  have hmin := hD.minimal
  obtain ⟨bb, hbb⟩ : ∃ bb, ((D.get ⟨g, hg⟩).lhs = .inp 3 ∧ bb = a) ∨
      ((D.get ⟨g, hg⟩).rhs = .inp 3 ∧ bb = b) := by
    rcases hread with h | h
    · exact ⟨a, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨b, Or.inr ⟨h, rfl⟩⟩
  have hconst := blocked_const hD.wf g hg a b cc hfn
    (by rcases hbb with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl ⟨h, trivial⟩; exact Or.inr h) bb hbb
  have hwf1 := WFFrom_fixInput 0 3 bb D hD.wf
  have hg1 : g < (fixInput 3 bb D).length := by rw [fixInput_length]; exact hg
  have hread1 : gateReaders (fixInput 3 bb D) g = gateReaders D g :=
    gateReaders_map D g _ (fun gd => refsGateB_fixInputGate 3 bb gd g)
  have hnotlast : g + 1 ≠ D.length := fun he =>
    blocked_output_false (m := 3) (by omega) hD.wf hD.computes g hg he a b cc hfn bb hbb
  have hlive := gates_live_of_lengthMinimal hmin g (by omega)
  by_cases hbranch : 2 ≤ gateOutDeg D g
  · have h := crit_fix_le_two hD bb (g :: gateReaders (fixInput 3 bb D) g) (cone_nodup hwf1 g)
      (fun q hq => by
        obtain ⟨hql, hdg⟩ := cone_degen hwf1 g hg1 cc hconst q hq
        exact ⟨by rwa [fixInput_length] at hql, hdg⟩)
    rw [List.length_cons, hread1, gateReaders_length] at h
    omega
  have hdegg : gateOutDeg D g = 1 := by omega
  obtain ⟨t, ht, hgt⟩ := exists_reader_of_pos hlive
  have htr : t ∈ gateReaders D g := List.mem_filter.mpr ⟨List.mem_range.mpr ht, hgt⟩
  have hgi : refsInpB (D.getD g GATE_DEFAULT) 3 = true := by
    rw [getD_eq_get_of_lt D g hg]
    rcases hbb with ⟨hl, _⟩ | ⟨hr, _⟩
    · unfold refsInpB; rw [hl]; simp
    · unfold refsInpB; rw [hr]; simp
  by_cases hin2 : 2 ≤ inpOutDeg D 3
  · have hti := KnuthBlockedReaders.private_reader_no_shared_input hmin ht hdegg hgt hgi
    have htm : t ∉ inpReaders D 3 := by
      intro h
      have := (List.mem_filter.mp h).2
      rw [hti] at this
      contradiction
    have h := crit_fix_le_two hD bb (t :: inpReaders D 3)
      (List.nodup_cons.mpr ⟨htm, inpReaders_nodup D 3⟩) (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact reads_const_degen hD bb hg cc hconst htr
        · obtain ⟨hql, href⟩ := mem_inpReaders hq
          exact ⟨hql, fixInput_degenAllX 3 bb D hD.wf q hql href⟩)
    rw [List.length_cons, inpReaders_length] at h
    omega
  have hdeg1 : inpOutDeg D 3 = 1 := by
    have := inputs_live_of_lengthMinimal hmin crit_profile 3 (by omega)
    omega
  -- The other operand of `g`.
  have hops := no_extra_input_operand_of_lengthMinimal hmin crit_profile hg
  have hnoconst := no_const_operand_of_lengthMinimal hmin crit_profile hg
  have hnodup := no_duplicate_operand_of_lengthMinimal hmin crit_profile hg
  have hget := getD_eq_get_of_lt D g hg
  have hfnD : (D.getD g GATE_DEFAULT).fn = .andLike a b cc := by rw [hget]; exact hfn
  -- A gate operand `k` of `g`, with the blocking bit of `k`.
  have gate_case : ∀ (k : Nat) (bk : Bool),
      (((D.get ⟨g, hg⟩).lhs = .gate k ∧ bk = a) ∨ ((D.get ⟨g, hg⟩).rhs = .gate k ∧ bk = b)) →
      False := by
    intro k bk hk
    have hkg : k < g := by
      have hok := WFFrom_get 0 D hD.wf g hg
      rcases hk with ⟨h, _⟩ | ⟨h, _⟩
      · have := hok.1; rw [h] at this; simpa [wireRefOk] using this
      · have := hok.2; rw [h] at this; simpa [wireRefOk] using this
    have hpriv : gateOutDeg D k ≤ 1 :=
      KnuthOutputGuard.deg_one_and_operand_private 4 2 (by omega) hmin 3 (by omega) hdeg1 g hg
        a b cc hfnD k bk (by rw [hget]; exact hread) (by rw [hget]; exact hk)
    have hgk : refsGateB (D.getD g GATE_DEFAULT) k = true := by
      rw [hget]
      rcases hk with ⟨h, _⟩ | ⟨h, _⟩
      · exact refsGateB_of_lhs h
      · exact refsGateB_of_rhs h
    have honly := only_reader hpriv hg hgk
    let P : List Nat := [g, k]
    let val : Nat → Bool := fun q => if q = g then cc else false
    have hadm : KnuthConstify.Admissible P val (fixInput 3 bb D) := by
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
          have e : (fixInput 3 bb D).getD q GATE_DEFAULT = fixInputGate 3 bb (D.getD q GATE_DEFAULT) :=
            KnuthShortenTrack.getD_map_gate _ D hq'
          rw [← refsGateB_fixInputGate 3 bb _ p, ← e,
            getD_eq_get_of_lt (fixInput 3 bb D) q hq]
          rcases hqk with h | h
          · exact refsGateB_of_lhs h
          · exact refsGateB_of_rhs h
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
      have hok := WFFrom_get 0 D hD.wf t ht
      rcases hr with h | h
      · have := hok.1; rw [h] at this; simpa [wireRefOk] using this
      · have := hok.2; rw [h] at this; simpa [wireRefOk] using this
    have hkeep : KnuthConstify.Keep P val (fixInput 3 bb D) (D.length - 1) := by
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
        DegenAllX (KnuthConstify.constify P val (fixInput 3 bb D)) q := by
      intro q hq
      rw [List.mem_singleton] at hq
      subst hq
      refine ⟨ht, KnuthConstify.constify_degen_reader val hwf1 hg1 List.mem_cons_self
        (by rw [fixInput_length]; exact ht) htP ?_⟩
      have hq1 : q ∈ gateReaders (fixInput 3 bb D) g := by rw [hread1]; exact htr
      obtain ⟨_, hr⟩ := mem_gateReaders hq1
      exact hr
    have hnd : (P ++ [t]).Nodup := by
      have h1 : g ≠ k := by omega
      have h2 : g ≠ t := by omega
      have h3 : k ≠ t := by omega
      simp [P, h1, h2, h3]
    have h := crit_constify_le_two hD bb P val hadm hPlt hkeep [t] hnd hS
    simp [P] at h
  -- Cases on the other operand of `g`.
  rcases hbb with ⟨hl, _⟩ | ⟨hr, _⟩
  · cases hw : (D.get ⟨g, hg⟩).rhs with
    | inp j =>
        have hj := hops.2 j hw
        have hj3 : 3 ≠ j := fun h => hnodup (by rw [hl, hw, h])
        have := KnuthInputAND.direct_and_degrees 4 2 (by omega) D hmin hg (by omega) hj hj3
          a b cc hfnD (by rw [hget]; exact hl) (by rw [hget]; exact hw)
        omega
    | const c0 => exact hnoconst (Or.inr ⟨c0, hw⟩)
    | gate k => exact gate_case k b (Or.inr ⟨hw, rfl⟩)
  · cases hw : (D.get ⟨g, hg⟩).lhs with
    | inp j =>
        have hj := hops.1 j hw
        have hj3 : j ≠ 3 := fun h => hnodup (by rw [hr, hw, h])
        have := KnuthInputAND.direct_and_degrees 4 2 (by omega) D hmin hg hj (by omega) hj3
          a b cc hfnD (by rw [hget]; exact hw) (by rw [hget]; exact hr)
        omega
    | const c0 => exact hnoconst (Or.inl ⟨c0, hw⟩)
    | gate k => exact gate_case k a (Or.inl ⟨hw, rfl⟩)

/-- **K1.** No AND gate of a critical circuit reads a primary input: swap the
input with input 3 and apply `crit_K1_last`. -/
theorem crit_K1 {D : Circuit} (hD : Crit D) (g : Nat) (hg : g < D.length) (a b cc : Bool)
    (hfn : (D.get ⟨g, hg⟩).fn = .andLike a b cc) (i : Nat)
    (hread : (D.get ⟨g, hg⟩).lhs = .inp i ∨ (D.get ⟨g, hg⟩).rhs = .inp i) : False := by
  have hops := no_extra_input_operand_of_lengthMinimal hD.minimal crit_profile hg
  have hi : i < 4 := by
    rcases hread with h | h
    · exact hops.1 i h
    · exact hops.2 i h
  let σ := swapIdx i 3
  have hD' : Crit (relabel σ D) :=
    ⟨WFFrom_relabel σ 0 D hD.wf,
      relabel_computes σ D (MOD 3 2 4) (fun x => MOD_comp_swapIdx 3 2 4 i 3 hi (by omega) x)
        hD.computes,
      by rw [relabel_length]; exact hD.len⟩
  have hg' : g < (relabel σ D).length := by rw [relabel_length]; exact hg
  have hget : (relabel σ D).get ⟨g, hg'⟩ = relabelGate σ (D.get ⟨g, hg⟩) := by
    simp [relabel]
  refine crit_K1_last hD' g hg' a b cc (by rw [hget]; exact hfn) ?_
  rw [hget]
  have hσ : relabelWire σ (.inp i) = .inp 3 := by
    show Wire.inp (swapIdx i 3 i) = _
    rw [swapIdx_self]
  rcases hread with h | h
  · left
    show relabelWire σ _ = _
    rw [h, hσ]
  · right
    show relabelWire σ _ = _
    rw [h, hσ]

/-- Every operand of an AND gate of a critical circuit is an earlier gate
(K1 and the profile). -/
theorem crit_and_operand {D : Circuit} (hD : Crit D) {t : Nat} (ht : t < D.length)
    {a b cc : Bool} (hfn : (D.getD t GATE_DEFAULT).fn = .andLike a b cc) {w : Wire}
    (hw : (D.getD t GATE_DEFAULT).lhs = w ∨ (D.getD t GATE_DEFAULT).rhs = w) :
    ∃ k, w = .gate k ∧ k < t := by
  have hget := getD_eq_get_of_lt D t ht GATE_DEFAULT
  rw [hget] at hfn hw
  have hnc := no_const_operand_of_lengthMinimal hD.minimal crit_profile ht
  have hok := WFFrom_get 0 D hD.wf t ht
  cases w with
  | inp i => exact (crit_K1 hD t ht a b cc hfn i hw).elim
  | const c0 =>
      exact (hnc (by rcases hw with h | h; exact Or.inl ⟨c0, h⟩; exact Or.inr ⟨c0, h⟩)).elim
  | gate k =>
      refine ⟨k, rfl, ?_⟩
      rcases hw with h | h
      · have := hok.1; rw [h] at this; simpa [wireRefOk] using this
      · have := hok.2; rw [h] at this; simpa [wireRefOk] using this

/-- Non-output AND gates are private: `B_A = 0` from the slack identity. -/
theorem crit_and_private {D : Circuit} (hD : Crit D) {k : Nat} (hk : k < D.length)
    {a b cc : Bool} (hfn : (D.getD k GATE_DEFAULT).fn = .andLike a b cc) :
    gateOutDeg D k ≤ 1 := by
  have hs := KnuthR1.slack_identity 4 2 (by omega) D hD.minimal
  rw [hD.len] at hs
  have hBA : BAActual D = 0 := by omega
  apply Classical.byContradiction
  intro hlt
  have hA : isAndGateB (D.getD k GATE_DEFAULT) = true := by unfold isAndGateB; rw [hfn]
  have hmem : k ∈ (List.range D.length).filter (fun k =>
      isAndGateB (D.getD k GATE_DEFAULT) && decide (2 ≤ gateOutDeg D k)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hk, by rw [hA]; simp; omega⟩
  unfold BAActual at hBA
  rw [List.eq_nil_of_length_eq_zero hBA] at hmem
  simp at hmem

/-- Gate `k` feeds some AND gate. -/
def AndRead (D : Circuit) (k : Nat) : Prop :=
  ∃ t, t < D.length ∧ ∃ a b cc : Bool, (D.getD t GATE_DEFAULT).fn = .andLike a b cc ∧
    ((D.getD t GATE_DEFAULT).lhs = .gate k ∨ (D.getD t GATE_DEFAULT).rhs = .gate k)

/-- By K1, a shift orthogonal to the linear part of every XOR gate feeding an
AND gate is blind. -/
theorem crit_andBlind {D : Circuit} (hD : Crit D) (v : Nat → Bool)
    (hsupp : ∀ i, 4 ≤ i → v i = false)
    (horth : ∀ k, k < D.length → (∃ s, (D.getD k GATE_DEFAULT).fn = .xorLike s) → AndRead D k →
      dot 4 ((runMask [] D).getD k (fun _ => false)) v = false) :
    AndBlind v D := by
  apply andBlind_of_orth 4 D v hsupp
  intro gd hgd a b cc hfn w hw hp
  obtain ⟨t, ht, rfl⟩ := exists_index_of_mem hgd
  obtain ⟨k, rfl, _⟩ := crit_and_operand hD ht hfn hw
  rcases hp with ⟨i, hi⟩ | ⟨k', s, hk', hkk, hfk⟩
  · cases hi
  · cases hkk
    exact horth k hk' ⟨s, hfk⟩ ⟨t, ht, a, b, cc, hfn, hw⟩

def ones4 : Nat → Bool := fun i => decide (i < 4)

/-- **Rank.** The XOR gates feeding AND gates cannot have their linear parts
controlled by at most two forms: the fourth coordinate and those forms leave a
nonzero blind shift that is not `1111`. -/
theorem crit_rank {D : Circuit} (hD : Crit D) (Ls : List (Nat → Bool)) (hlen : Ls.length ≤ 2)
    (hcov : ∀ v : Nat → Bool, (∀ i, 4 ≤ i → v i = false) → (∀ L ∈ Ls, dot 4 L v = false) →
      ∀ k, k < D.length → (∃ s, (D.getD k GATE_DEFAULT).fn = .xorLike s) → AndRead D k →
        dot 4 ((runMask [] D).getD k (fun _ => false)) v = false) : False := by
  have hr := KnuthCriticalShift.controlling_forms_length 4 2 (by omega) (by omega)
    D hD.wf (by rw [hD.len]; omega) hD.computes Ls
    (fun v hsupp horth => crit_andBlind hD v hsupp (hcov v hsupp horth))
  omega

/-- With at most three controlling forms, every form vanishes at `1111`: the
nonzero blind shift they leave must be `1111`. -/
theorem crit_ones {D : Circuit} (hD : Crit D) (Ls : List (Nat → Bool)) (hlen : Ls.length ≤ 3)
    (hcov : ∀ v : Nat → Bool, (∀ i, 4 ≤ i → v i = false) → (∀ L ∈ Ls, dot 4 L v = false) →
      ∀ k, k < D.length → (∃ s, (D.getD k GATE_DEFAULT).fn = .xorLike s) → AndRead D k →
        dot 4 ((runMask [] D).getD k (fun _ => false)) v = false) :
    ∀ L ∈ Ls, dot 4 L ones4 = false := by
  exact KnuthCriticalShift.controlling_forms_ones 4 2 (by omega) (by omega)
    D hD.wf (by rw [hD.len]; omega) hD.computes Ls (by omega)
    (fun v hsupp horth => crit_andBlind hD v hsupp (hcov v hsupp horth))

/-- The linear part of an XOR gate is the sum of those of its operands. -/
theorem crit_xor_dot {D : Circuit} (hD : Crit D) {p : Nat} (hp : p < D.length) {s : Bool}
    (hfn : (D.getD p GATE_DEFAULT).fn = .xorLike s) (v : Nat → Bool) :
    dot 4 ((runMask [] D).getD p (fun _ => false)) v =
      xor (dot 4 (wireMask (runMask [] D) (D.getD p GATE_DEFAULT).lhs) v)
        (dot 4 (wireMask (runMask [] D) (D.getD p GATE_DEFAULT).rhs) v) := by
  rw [runMask_getD_gate D [] hD.wf p hp, List.nil_append]
  unfold gateMask
  rw [hfn]
  exact dot_xor _ _ v 4

/-- The positions of the AND gates. -/
def andPositions (c : Circuit) : List Nat :=
  (List.range c.length).filter (fun k => isAndGateB (c.getD k GATE_DEFAULT))

theorem andPositions_length (c : Circuit) : (andPositions c).length = Acount c := by
  unfold andPositions Acount
  exact range_filter_getD_length isAndGateB GATE_DEFAULT c

theorem mem_andPositions {c : Circuit} {k : Nat} (hk : k < c.length) {a b cc : Bool}
    (hfn : (c.getD k GATE_DEFAULT).fn = .andLike a b cc) : k ∈ andPositions c :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hk, by unfold isAndGateB; rw [hfn]⟩

theorem xor_mask_mem {D : Circuit} {k : Nat} (hk : k < D.length)
    (hx : ∃ s, (D.getD k GATE_DEFAULT).fn = .xorLike s) :
    (runMask [] D).getD k (fun _ => false) ∈
      (L4R9ListCore.xorPositions D).map (fun q => (runMask [] D).getD q (fun _ => false)) := by
  obtain ⟨s, hs⟩ := hx
  exact List.mem_map_of_mem (L4R9ListCore.mem_xorPositions D hk hs)

/-- `X ≥ 3`. -/
theorem crit_X_ge_three {D : Circuit} (hD : Crit D) : 3 ≤ Xcount D := by
  apply Classical.byContradiction
  intro hlt
  apply crit_rank hD ((L4R9ListCore.xorPositions D).map
    (fun q => (runMask [] D).getD q (fun _ => false)))
    (by rw [List.length_map, L4R9ListCore.xorPositions_length]; omega)
  intro v _ horth k hk hx _
  exact horth _ (xor_mask_mem hk hx)

/-- `A ≥ 2`. -/
theorem crit_A_ge_two {D : Circuit} (hD : Crit D) : 2 ≤ Acount D := by
  apply Classical.byContradiction
  intro hlt
  apply crit_rank hD ((andPositions D).map (fun t =>
      wireMask (runMask [] D) (D.getD t GATE_DEFAULT).lhs) ++
    (andPositions D).map (fun t => wireMask (runMask [] D) (D.getD t GATE_DEFAULT).rhs))
    (by rw [List.length_append, List.length_map, List.length_map, andPositions_length]; omega)
  intro v _ horth k _ _ ⟨t, ht, a, b, cc, hfn, hw⟩
  have htm := mem_andPositions ht hfn
  rcases hw with h | h
  · have := horth _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun t =>
      wireMask (runMask [] D) (D.getD t GATE_DEFAULT).lhs) htm))
    rw [h] at this
    exact this
  · have := horth _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun t =>
      wireMask (runMask [] D) (D.getD t GATE_DEFAULT).rhs) htm))
    rw [h] at this
    exact this

theorem popcount_one {i : Nat} (hi : i < 4) :
    popcountBelow 4 (upd (fun _ => false) i true) = 1 := by
  have h := popcountBelow_upd_lt 4 i hi true (fun _ => false)
  rw [popcountBelow_false] at h
  simpa using h

theorem popcount_two {i j : Nat} (hi : i < 4) (hj : j < 4) (hij : i ≠ j) :
    popcountBelow 4 (upd (upd (fun _ => false) i true) j true) = 2 := by
  have h := popcountBelow_upd_lt 4 j hj true (upd (fun _ => false) i true)
  have hji : upd (fun _ => false) i true j = false := by
    show (if j = i then true else false) = false
    rw [ite_eq_right (Ne.symm hij)]
  rw [hji, popcount_one hi] at h
  simpa using h

theorem exists_two_others {p q : Nat} (hp : p < 4) (hq : q < 4) :
    ∃ k l, k < 4 ∧ l < 4 ∧ k ≠ l ∧ k ≠ p ∧ k ≠ q ∧ l ≠ p ∧ l ≠ q := by
  have : (p ≠ 0 ∧ q ≠ 0 ∧ p ≠ 1 ∧ q ≠ 1) ∨ (p ≠ 0 ∧ q ≠ 0 ∧ p ≠ 2 ∧ q ≠ 2) ∨
      (p ≠ 0 ∧ q ≠ 0 ∧ p ≠ 3 ∧ q ≠ 3) ∨ (p ≠ 1 ∧ q ≠ 1 ∧ p ≠ 2 ∧ q ≠ 2) ∨
      (p ≠ 1 ∧ q ≠ 1 ∧ p ≠ 3 ∧ q ≠ 3) ∨ (p ≠ 2 ∧ q ≠ 2 ∧ p ≠ 3 ∧ q ≠ 3) := by omega
  rcases this with h | h | h | h | h | h
  · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨0, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨1, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨2, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- On the plane `x_p = x_q = 0`, `MOD₃^{4,2}` is not a function of one parity
`x_a ⊕ x_b`: over the plane it sums to `1`, such a function to `0`. -/
theorem MOD342_flat {p q : Nat} (hp : p < 4) (hq : q < 4) (a b : Nat) (h : Bool → Bool)
    (hF : ∀ x, x p = false → x q = false → MOD 3 2 4 x = h (xor (x a) (x b))) : False := by
  obtain ⟨k, l, hk, hl, hkl, hkp, hkq, hlp, hlq⟩ := exists_two_others hp hq
  have e0 := hF (fun _ => false) rfl rfl
  have e1 := hF (upd (fun _ => false) k true) (by simp [upd, Ne.symm hkp])
    (by simp [upd, Ne.symm hkq])
  have e2 := hF (upd (fun _ => false) l true) (by simp [upd, Ne.symm hlp])
    (by simp [upd, Ne.symm hlq])
  have e3 := hF (upd (upd (fun _ => false) k true) l true)
    (by simp [upd, Ne.symm hkp, Ne.symm hlp]) (by simp [upd, Ne.symm hkq, Ne.symm hlq])
  have m0 : MOD 3 2 4 (fun _ => false) = false := by simp [MOD, popcountBelow_false]
  have m1 : MOD 3 2 4 (upd (fun _ => false) k true) = false := by simp [MOD, popcount_one hk]
  have m2 : MOD 3 2 4 (upd (fun _ => false) l true) = false := by simp [MOD, popcount_one hl]
  have m3 : MOD 3 2 4 (upd (upd (fun _ => false) k true) l true) = true := by
    simp [MOD, popcount_two hk hl hkl]
  rw [m0] at e0
  rw [m1] at e1
  rw [m2] at e2
  rw [m3] at e3
  have hz : ∀ c, upd (upd (fun _ => false) k true) l true c =
      xor (upd (fun _ => false) k true c) (upd (fun _ => false) l true c) := by
    intro c
    simp only [upd]
    by_cases hcl : c = l
    · subst hcl
      simp [Ne.symm hkl]
    · simp [hcl]
  rw [hz a, hz b] at e3
  generalize upd (fun _ => false) k true a = ka at e1 e3
  generalize upd (fun _ => false) k true b = kb at e1 e3
  generalize upd (fun _ => false) l true a = la at e2 e3
  generalize upd (fun _ => false) l true b = lb at e2 e3
  have hx : xor (xor ka la) (xor kb lb) = xor (xor ka kb) (xor la lb) := by
    bool_ring
  rw [hx] at e3
  generalize xor ka kb = t1 at e1 e3
  generalize xor la lb = t2 at e2 e3
  change false = h false at e0
  cases t1 <;> cases t2
  · exact Bool.false_ne_true (e0.trans e3.symm)
  · exact Bool.false_ne_true (e2.trans e3.symm)
  · exact Bool.false_ne_true (e1.trans e3.symm)
  · exact Bool.false_ne_true (e0.trans e3.symm)

/-- On `x_p ⊕ x_q = 1`, `MOD₃^{4,2}` is not constant. -/
theorem MOD342_odd {p q : Nat} (hp : p < 4) (hq : q < 4) (hpq : p ≠ q) (c : Bool)
    (hF : ∀ x, xor (x p) (x q) = true → MOD 3 2 4 x = c) : False := by
  obtain ⟨k, _, hk, _, _, hkp, hkq, _, _⟩ := exists_two_others hp hq
  have e1 := hF (upd (fun _ => false) p true) (by simp [upd, Ne.symm hpq])
  have e2 := hF (upd (upd (fun _ => false) p true) k true)
    (by simp [upd, Ne.symm hpq, Ne.symm hkp, Ne.symm hkq])
  have m1 : MOD 3 2 4 (upd (fun _ => false) p true) = false := by simp [MOD, popcount_one hp]
  have m2 : MOD 3 2 4 (upd (upd (fun _ => false) p true) k true) = true := by
    simp [MOD, popcount_two hp hk (Ne.symm hkp)]
  rw [m1] at e1
  rw [m2] at e2
  exact Bool.false_ne_true (e1.trans e2.symm)

/-- `MOD₃^{4,2}` is constant on neither coset of `x_p ⊕ x_q`. -/
theorem MOD342_parity_const {p q : Nat} (hp : p < 4) (hq : q < 4) (hpq : p ≠ q) (β c : Bool)
    (hF : ∀ x, xor (x p) (x q) = β → MOD 3 2 4 x = c) : False := by
  cases β
  · exact MOD342_flat hp hq p p (fun _ => c) (fun x h1 h2 => hF x (by rw [h1, h2]; rfl))
  · exact MOD342_odd hp hq hpq c hF

/-- **Two AND gates sharing a parity.** `MOD₃^{4,2}` is not
`H(G₁(W,U₁), G₂(W,U₂))` for parities `W = x_p ⊕ x_q ⊕ s`, `U₁`, `U₂` of two
inputs, each `Gᵢ` blocked by one value of `W`. If one gate is blocked on
`x_p = x_q`, the rest is a function of one parity there (`MOD342_flat`);
otherwise both are blocked on `x_p ≠ x_q` (`MOD342_odd`). -/
theorem MOD342_shared_parity {p q : Nat} (hp : p < 4) (hq : q < 4) (hpq : p ≠ q)
    (a1 b1 a2 b2 : Nat) (s s1 s2 α1 α2 c1 c2 : Bool) (H G1 G2 : Bool → Bool → Bool)
    (hG1 : ∀ t, G1 α1 t = c1) (hG2 : ∀ t, G2 α2 t = c2)
    (hF : ∀ x, MOD 3 2 4 x =
      H (G1 (xor (xor (x p) (x q)) s) (xor (xor (x a1) (x b1)) s1))
        (G2 (xor (xor (x p) (x q)) s) (xor (xor (x a2) (x b2)) s2))) : False := by
  by_cases h1 : α1 = s
  · subst h1
    apply MOD342_flat hp hq a2 b2 (fun t => H c1 (G2 α1 (xor t s2)))
    intro x hxp hxq
    rw [hF x, hxp, hxq, Bool.xor_false, Bool.false_xor, hG1]
  · by_cases h2 : α2 = s
    · subst h2
      apply MOD342_flat hp hq a1 b1 (fun t => H (G1 α2 (xor t s1)) c2)
      intro x hxp hxq
      rw [hF x, hxp, hxq, Bool.xor_false, Bool.false_xor, hG2]
    · have e1 : xor true s = α1 := (Bool.true_xor s).trans (Bool.eq_not_of_ne h1).symm
      have e12 : α1 = α2 := (Bool.eq_not_of_ne h1).trans (Bool.eq_not_of_ne h2).symm
      apply MOD342_parity_const hp hq hpq true (H c1 c2)
      intro x hx
      rw [hF x, hx, e1, hG1, e12, hG2]

theorem crit_eval {D : Circuit} (hD : Crit D) (x : Nat → Bool) (k : Nat) (hk : k < D.length) :
    (runCircuitAux x [] D).getD k false =
      evalGate (D.getD k GATE_DEFAULT).fn
        (getWire x (runCircuitAux x [] D) (D.getD k GATE_DEFAULT).lhs)
        (getWire x (runCircuitAux x [] D) (D.getD k GATE_DEFAULT).rhs) := by
  rw [runCircuitAux_getD_self x D hD.wf k hk, getD_eq_get_of_lt D k hk]

theorem crit_output {D : Circuit} (hD : Crit D) (x : Nat → Bool) :
    MOD 3 2 4 x = (runCircuitAux x [] D).getD 5 false := by
  rw [← hD.computes, output_eq_getD_last D x (by rw [hD.len]; omega), hD.len]

/-- An AND gate reading `w` and `u`, in either order, is blocked by one value of `w`. -/
theorem and_split {gd : GateDef} {a b cc : Bool} (hfn : gd.fn = .andLike a b cc) {w u : Wire}
    (hwu : (gd.lhs = w ∧ gd.rhs = u) ∨ (gd.lhs = u ∧ gd.rhs = w)) :
    ∃ (G : Bool → Bool → Bool) (α : Bool), (∀ t, G α t = cc) ∧
      ∀ V : Wire → Bool, evalGate gd.fn (V gd.lhs) (V gd.rhs) = G (V w) (V u) := by
  rcases hwu with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact ⟨evalGate gd.fn, a, fun t => by rw [hfn]; simp [evalGate], fun V => by rw [hl, hr]⟩
  · exact ⟨fun tw tu => evalGate gd.fn tu tw, b, fun t => by rw [hfn]; simp [evalGate],
      fun V => by rw [hl, hr]⟩

theorem dot_inp_ones {i : Nat} (hi : i < 4) (pm : List (Nat → Bool)) :
    dot 4 (wireMask pm (.inp i)) ones4 = true := by
  show dot 4 (fun j => decide (j = i)) ones4 = true
  rw [dot_single_lt i ones4 4 hi]
  simp [ones4, hi]

/-- **`X ≠ 3`.** With three XOR gates their linear parts vanish at `1111` and
leave no blind shift, so every XOR gate reads two inputs; the output is an AND
of two private AND gates, each reading two XOR gates, and two of these four
reads share a gate, which `MOD342_shared_parity` refutes. -/
theorem crit_X_ne_three {D : Circuit} (hD : Crit D) (hX : Xcount D = 3) : False := by
  have hlen := hD.len
  have hmin := hD.minimal
  have hA : Acount D = 3 := by have := Xcount_Acount_length D; omega
  -- Every linear part vanishes at `1111`.
  have hones : ∀ k, k < D.length →
      dot 4 ((runMask [] D).getD k (fun _ => false)) ones4 = false := by
    intro k hk
    obtain ⟨fk, hfk⟩ : ∃ f, (D.getD k GATE_DEFAULT).fn = f := ⟨_, rfl⟩
    cases fk with
    | andLike a b cc => exact dot_and_gate 4 _ D hk hfk
    | xorLike s =>
        exact crit_ones hD ((L4R9ListCore.xorPositions D).map
          (fun q => (runMask [] D).getD q (fun _ => false)))
          (by rw [List.length_map, L4R9ListCore.xorPositions_length]; omega)
          (fun v _ horth k' hk' hx' _ => horth _ (xor_mask_mem hk' hx'))
          _ (xor_mask_mem hk ⟨s, hfk⟩)
  -- Every XOR gate reads two inputs.
  have hxin : ∀ p, p < D.length → ∀ s, (D.getD p GATE_DEFAULT).fn = .xorLike s →
      ∃ i j, (D.getD p GATE_DEFAULT).lhs = .inp i ∧ (D.getD p GATE_DEFAULT).rhs = .inp j ∧
        i < 4 ∧ j < 4 ∧ i ≠ j := by
    intro p hp s hfn
    have hget := getD_eq_get_of_lt D p hp GATE_DEFAULT
    have hnc := no_const_operand_of_lengthMinimal hmin crit_profile hp
    have hops := no_extra_input_operand_of_lengthMinimal hmin crit_profile hp
    have hnd := no_duplicate_operand_of_lengthMinimal hmin crit_profile hp
    have hok := L4R3ReplaceGateAt.WFFrom_getD_local 0 D hD.wf p hp
    rw [← hget] at hnc hops hnd
    have hodd := hones p hp
    rw [crit_xor_dot hD hp hfn] at hodd
    have hgate : ∀ k, ((D.getD p GATE_DEFAULT).lhs = .gate k ∨
        (D.getD p GATE_DEFAULT).rhs = .gate k) → k < p := by
      intro k hk
      rcases hk with h | h
      · have := hok.1; rw [h] at this; simpa [wireRefOk] using this
      · have := hok.2; rw [h] at this; simpa [wireRefOk] using this
    have hrank : ∀ k k', (D.getD p GATE_DEFAULT).lhs = .gate k →
        (D.getD p GATE_DEFAULT).rhs = .gate k' → False := by
      intro k k' hl hr
      have hkp := hgate k (Or.inl hl)
      have hk'p := hgate k' (Or.inr hr)
      apply crit_rank hD (((L4R9ListCore.xorPositions D).erase p).map
        (fun q => (runMask [] D).getD q (fun _ => false)))
        (by
          rw [List.length_map, List.length_erase_of_mem (L4R9ListCore.mem_xorPositions D hp hfn),
            L4R9ListCore.xorPositions_length]
          omega)
      intro v _ horth
      have hother : ∀ q, q < D.length → q ≠ p →
          dot 4 ((runMask [] D).getD q (fun _ => false)) v = false := by
        intro q hq hqp
        obtain ⟨fq, hfq⟩ : ∃ f, (D.getD q GATE_DEFAULT).fn = f := ⟨_, rfl⟩
        cases fq with
        | andLike a b cc => exact dot_and_gate 4 v D hq hfq
        | xorLike s' =>
            exact horth _ (List.mem_map_of_mem ((List.mem_erase_of_ne hqp).mpr
              (L4R9ListCore.mem_xorPositions D hq hfq)))
      intro q hq _ _
      by_cases hqp : q = p
      · rw [hqp, crit_xor_dot hD hp hfn, hl, hr]
        have e1 := hother k (by omega) (by omega)
        have e2 := hother k' (by omega) (by omega)
        simp only [wireMask, e1, e2, Bool.xor_false]
      · exact hother q hq hqp
    obtain ⟨wl, hl⟩ : ∃ w, (D.getD p GATE_DEFAULT).lhs = w := ⟨_, rfl⟩
    obtain ⟨wr, hr⟩ : ∃ w, (D.getD p GATE_DEFAULT).rhs = w := ⟨_, rfl⟩
    cases wl with
    | const c0 => exact (hnc (Or.inl ⟨c0, hl⟩)).elim
    | inp i =>
        cases wr with
        | const c0 => exact (hnc (Or.inr ⟨c0, hr⟩)).elim
        | inp j =>
            exact ⟨i, j, hl, hr, hops.1 i hl, hops.2 j hr, fun h => hnd (by rw [hl, hr, h])⟩
        | gate k =>
            rw [hl, hr, dot_inp_ones (hops.1 i hl)] at hodd
            have e := hones k (by have := hgate k (Or.inr hr); omega)
            simp only [wireMask, e] at hodd
            simp at hodd
    | gate k =>
        cases wr with
        | const c0 => exact (hnc (Or.inr ⟨c0, hr⟩)).elim
        | inp j =>
            rw [hl, hr, dot_inp_ones (hops.2 j hr)] at hodd
            have e := hones k (by have := hgate k (Or.inl hl); omega)
            simp only [wireMask, e] at hodd
            simp at hodd
        | gate k' => exact (hrank k k' hl hr).elim
  have h5 : 5 < D.length := by omega
  obtain ⟨fO, hO⟩ : ∃ f, (D.getD 5 GATE_DEFAULT).fn = f := ⟨_, rfl⟩
  cases fO with
  | xorLike sO =>
      -- An XOR output is a parity of two inputs.
      obtain ⟨i, j, hl, hr, _, _, _⟩ := hxin 5 h5 sO hO
      apply MOD342_flat (p := 0) (q := 1) (by omega) (by omega) i j (fun t => xor t sO)
      intro x _ _
      rw [crit_output hD x, crit_eval hD x 5 h5, hO, hl, hr]
      rfl
  | andLike aO bO cO =>
  obtain ⟨o1, hl5, ho1⟩ := crit_and_operand hD h5 hO (Or.inl rfl)
  obtain ⟨o2, hr5, ho2⟩ := crit_and_operand hD h5 hO (Or.inr rfl)
  have hnd5 := no_duplicate_operand_of_lengthMinimal hmin crit_profile h5
  rw [← getD_eq_get_of_lt D 5 h5 GATE_DEFAULT] at hnd5
  have ho12 : o1 ≠ o2 := fun h => hnd5 (by rw [hl5, hr5, h])
  -- Both operands of the output are AND gates.
  have hnotx : ∀ o, o < 5 → ∀ u : Wire,
      (((D.getD 5 GATE_DEFAULT).lhs = .gate o ∧ (D.getD 5 GATE_DEFAULT).rhs = u) ∨
        ((D.getD 5 GATE_DEFAULT).lhs = u ∧ (D.getD 5 GATE_DEFAULT).rhs = .gate o)) →
      ∃ a b cc, (D.getD o GATE_DEFAULT).fn = .andLike a b cc := by
    intro o ho u hwu
    obtain ⟨fo, hfo⟩ : ∃ f, (D.getD o GATE_DEFAULT).fn = f := ⟨_, rfl⟩
    cases fo with
    | andLike a b cc => exact ⟨a, b, cc, hfo⟩
    | xorLike s =>
        exfalso
        obtain ⟨p, q, hlo, hro, hp, hq, hpq⟩ := hxin o (by omega) s hfo
        obtain ⟨G, α, hG, hev⟩ := and_split hO hwu
        apply MOD342_parity_const hp hq hpq (xor α s) cO
        intro x hx
        rw [crit_output hD x, crit_eval hD x 5 h5, hev (getWire x (runCircuitAux x [] D))]
        have hv : getWire x (runCircuitAux x [] D) (.gate o) = α := by
          show (runCircuitAux x [] D).getD o false = α
          rw [crit_eval hD x o (by omega), hfo, hlo, hro]
          show xor (xor (x p) (x q)) s = α
          rw [hx]
          cases α <;> cases s <;> rfl
        rw [hv, hG]
  obtain ⟨a1, b1, c1, hf1⟩ := hnotx o1 ho1 _ (Or.inl ⟨hl5, rfl⟩)
  obtain ⟨a2, b2, c2, hf2⟩ := hnotx o2 ho2 _ (Or.inr ⟨rfl, hr5⟩)
  have hpriv1 := only_reader (crit_and_private hD (by omega) hf1) h5 (refsGateB_of_lhs hl5)
  have hpriv2 := only_reader (crit_and_private hD (by omega) hf2) h5 (refsGateB_of_rhs hr5)
  -- The AND gates are the output, `o1` and `o2`.
  have hands : ∀ k, k < D.length → ∀ a b cc, (D.getD k GATE_DEFAULT).fn = .andLike a b cc →
      k = 5 ∨ k = o1 ∨ k = o2 := by
    intro k hk a b cc hfk
    apply Classical.byContradiction
    intro hne
    have hsub := L4R9ListCore.nodup_subset_length_le [k, 5, o1, o2] (andPositions D)
      (by simp; omega) (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact mem_andPositions hk hfk
        · exact mem_andPositions h5 hO
        · exact mem_andPositions (by omega) hf1
        · exact mem_andPositions (by omega) hf2)
    rw [andPositions_length] at hsub
    simp at hsub
    omega
  -- Each of `o1`, `o2` reads two XOR gates: reading the other is a triangle.
  have hxops : ∀ o o', o < 5 → o ≠ o' →
      (∀ q, q < D.length → refsGateB (D.getD q GATE_DEFAULT) o = true → q = 5) →
      (((D.getD 5 GATE_DEFAULT).lhs = .gate o ∧ (D.getD 5 GATE_DEFAULT).rhs = .gate o') ∨
        ((D.getD 5 GATE_DEFAULT).lhs = .gate o' ∧ (D.getD 5 GATE_DEFAULT).rhs = .gate o)) →
      (∀ k, k < D.length → ∀ a b cc, (D.getD k GATE_DEFAULT).fn = .andLike a b cc →
        k = 5 ∨ k = o ∨ k = o') →
      ∀ a b cc, (D.getD o GATE_DEFAULT).fn = .andLike a b cc →
      ∀ w : Wire, ((D.getD o GATE_DEFAULT).lhs = w ∨ (D.getD o GATE_DEFAULT).rhs = w) →
      ∃ k s, w = .gate k ∧ k < o ∧ (D.getD k GATE_DEFAULT).fn = .xorLike s := by
    intro o o' ho _ honly hG hands' a b cc hfo w hw
    obtain ⟨k, rfl, hko⟩ := crit_and_operand hD (by omega) hfo hw
    obtain ⟨fk, hfk⟩ : ∃ f, (D.getD k GATE_DEFAULT).fn = f := ⟨_, rfl⟩
    cases fk with
    | xorLike s => exact ⟨k, s, rfl, hko, hfk⟩
    | andLike a' b' c' =>
        exfalso
        rcases hands' k (by omega) a' b' c' hfk with h | h | h
        · omega
        · omega
        · subst h
          rcases hw with hw | hw
          · exact triangle_impossible hmin h5 ho honly hG (Or.inl ⟨hw, rfl⟩)
          · exact triangle_impossible hmin h5 ho honly hG (Or.inr ⟨rfl, hw⟩)
  have hx1 := hxops o1 o2 ho1 ho12 hpriv1 (Or.inl ⟨hl5, hr5⟩) hands a1 b1 c1 hf1
  have hx2 := hxops o2 o1 ho2 (Ne.symm ho12) hpriv2 (Or.inr ⟨hl5, hr5⟩)
    (fun k hk a b cc hfk => by
      rcases hands k hk a b cc hfk with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)) a2 b2 c2 hf2
  obtain ⟨w1, t1, hw1, hw1o, hfw1⟩ := hx1 _ (Or.inl rfl)
  obtain ⟨w1', t1', hw1', hw1'o, hfw1'⟩ := hx1 _ (Or.inr rfl)
  obtain ⟨w2, t2, hw2, hw2o, hfw2⟩ := hx2 _ (Or.inl rfl)
  obtain ⟨w2', t2', hw2', hw2'o, hfw2'⟩ := hx2 _ (Or.inr rfl)
  have hnd1 := no_duplicate_operand_of_lengthMinimal hmin crit_profile (by omega : o1 < D.length)
  rw [← getD_eq_get_of_lt D o1 (by omega) GATE_DEFAULT] at hnd1
  have hnd2 := no_duplicate_operand_of_lengthMinimal hmin crit_profile (by omega : o2 < D.length)
  rw [← getD_eq_get_of_lt D o2 (by omega) GATE_DEFAULT] at hnd2
  have hw11 : w1 ≠ w1' := fun h => hnd1 (by rw [hw1, hw1', h])
  have hw22 : w2 ≠ w2' := fun h => hnd2 (by rw [hw2, hw2', h])
  -- Two of the four reads share an XOR gate.
  have hshare : w1 = w2 ∨ w1 = w2' ∨ w1' = w2 ∨ w1' = w2' := by
    apply Classical.byContradiction
    intro hne
    have hsub := L4R9ListCore.nodup_subset_length_le [w1, w1', w2, w2']
      (L4R9ListCore.xorPositions D) (by simp; omega) (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact L4R9ListCore.mem_xorPositions D (by omega) hfw1
        · exact L4R9ListCore.mem_xorPositions D (by omega) hfw1'
        · exact L4R9ListCore.mem_xorPositions D (by omega) hfw2
        · exact L4R9ListCore.mem_xorPositions D (by omega) hfw2')
    rw [L4R9ListCore.xorPositions_length] at hsub
    simp at hsub
    omega
  have finish : ∀ w u1 u2 : Nat,
      (((D.getD o1 GATE_DEFAULT).lhs = .gate w ∧ (D.getD o1 GATE_DEFAULT).rhs = .gate u1) ∨
        ((D.getD o1 GATE_DEFAULT).lhs = .gate u1 ∧ (D.getD o1 GATE_DEFAULT).rhs = .gate w)) →
      (((D.getD o2 GATE_DEFAULT).lhs = .gate w ∧ (D.getD o2 GATE_DEFAULT).rhs = .gate u2) ∨
        ((D.getD o2 GATE_DEFAULT).lhs = .gate u2 ∧ (D.getD o2 GATE_DEFAULT).rhs = .gate w)) →
      w < D.length → u1 < D.length → u2 < D.length →
      (∃ s, (D.getD w GATE_DEFAULT).fn = .xorLike s) →
      (∃ s, (D.getD u1 GATE_DEFAULT).fn = .xorLike s) →
      (∃ s, (D.getD u2 GATE_DEFAULT).fn = .xorLike s) → False := by
    intro w u1 u2 h1 h2 hw hu1 hu2 ⟨s, hfw⟩ ⟨s1, hfu1⟩ ⟨s2, hfu2⟩
    obtain ⟨p, q, hlw, hrw, hp, hq, hpq⟩ := hxin w hw s hfw
    obtain ⟨a1', b1', hlu1, hru1, -, -, -⟩ := hxin u1 hu1 s1 hfu1
    obtain ⟨a2', b2', hlu2, hru2, -, -, -⟩ := hxin u2 hu2 s2 hfu2
    obtain ⟨G1, α1, hG1, hev1⟩ := and_split hf1 h1
    obtain ⟨G2, α2, hG2, hev2⟩ := and_split hf2 h2
    apply MOD342_shared_parity hp hq hpq a1' b1' a2' b2' s s1 s2 α1 α2 c1 c2
      (evalGate (D.getD 5 GATE_DEFAULT).fn) G1 G2 hG1 hG2
    intro x
    have hv : ∀ k, k < D.length → ∀ (sk : Bool) (i j : Nat),
        (D.getD k GATE_DEFAULT).fn = .xorLike sk → (D.getD k GATE_DEFAULT).lhs = .inp i →
        (D.getD k GATE_DEFAULT).rhs = .inp j →
        getWire x (runCircuitAux x [] D) (.gate k) = xor (xor (x i) (x j)) sk := by
      intro k hk sk i j hf hl hr
      show (runCircuitAux x [] D).getD k false = _
      rw [crit_eval hD x k hk, hf, hl, hr]
      rfl
    rw [crit_output hD x, crit_eval hD x 5 h5, hl5, hr5]
    show evalGate _ ((runCircuitAux x [] D).getD o1 false)
      ((runCircuitAux x [] D).getD o2 false) = _
    rw [crit_eval hD x o1 (by omega), crit_eval hD x o2 (by omega),
      hev1 (getWire x (runCircuitAux x [] D)), hev2 (getWire x (runCircuitAux x [] D)),
      hv w hw s p q hfw hlw hrw, hv u1 hu1 s1 a1' b1' hfu1 hlu1 hru1,
      hv u2 hu2 s2 a2' b2' hfu2 hlu2 hru2]
  rcases hshare with h | h | h | h
  · subst h
    exact finish w1 w1' w2' (Or.inl ⟨hw1, hw1'⟩) (Or.inl ⟨hw2, hw2'⟩) (by omega) (by omega)
      (by omega) ⟨t1, hfw1⟩ ⟨t1', hfw1'⟩ ⟨t2', hfw2'⟩
  · subst h
    exact finish w1 w1' w2 (Or.inl ⟨hw1, hw1'⟩) (Or.inr ⟨hw2, hw2'⟩) (by omega) (by omega)
      (by omega) ⟨t1, hfw1⟩ ⟨t1', hfw1'⟩ ⟨t2, hfw2⟩
  · subst h
    exact finish w1' w1 w2' (Or.inr ⟨hw1, hw1'⟩) (Or.inl ⟨hw2, hw2'⟩) (by omega) (by omega)
      (by omega) ⟨t1', hfw1'⟩ ⟨t1, hfw1⟩ ⟨t2', hfw2'⟩
  · subst h
    exact finish w1' w1 w2 (Or.inr ⟨hw1, hw1'⟩) (Or.inr ⟨hw2, hw2'⟩) (by omega) (by omega)
      (by omega) ⟨t1', hfw1'⟩ ⟨t1, hfw1⟩ ⟨t2, hfw2⟩

/-- **K2.** A critical circuit has two AND gates and four XOR gates. -/
theorem crit_K2 {D : Circuit} (hD : Crit D) : Acount D = 2 ∧ Xcount D = 4 := by
  have h1 := crit_A_ge_two hD
  have h2 := crit_X_ge_three hD
  have h3 := Xcount_Acount_length D
  rw [hD.len] at h3
  have h4 : Xcount D ≠ 3 := fun h => crit_X_ne_three hD h
  omega

/-- A gate whose only reader is an XOR gate feeds no AND gate. -/
theorem not_andRead_of_xor_reader {D : Circuit} {q p : Nat} {s : Bool}
    (hfp : (D.getD p GATE_DEFAULT).fn = .xorLike s)
    (honly : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q = true → t = p) :
    ¬ AndRead D q := by
  intro ⟨t, ht, a, b, cc, hft, hread⟩
  have htp := honly t ht (by
    rcases hread with h | h
    · exact refsGateB_of_lhs h
    · exact refsGateB_of_rhs h)
  rw [htp, hfp] at hft
  cases hft

/-- **K3, two hidden gates.** At most one XOR gate of a critical circuit feeds
no AND gate: the other two XOR gates leave a blind shift outside `⟨1111⟩`. -/
theorem crit_two_hidden {D : Circuit} (hD : Crit D) {q q' : Nat} (hq : q < D.length)
    (hq' : q' < D.length) (hqq : q ≠ q') {s s' : Bool}
    (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike s)
    (hfq' : (D.getD q' GATE_DEFAULT).fn = .xorLike s')
    (hh : ¬ AndRead D q) (hh' : ¬ AndRead D q') : False := by
  have hX := (crit_K2 hD).2
  apply crit_rank hD ((((L4R9ListCore.xorPositions D).erase q).erase q').map
    (fun k => (runMask [] D).getD k (fun _ => false)))
    (by
      have hm := L4R9ListCore.mem_xorPositions D hq hfq
      have hm' : q' ∈ (L4R9ListCore.xorPositions D).erase q :=
        (List.mem_erase_of_ne (Ne.symm hqq)).mpr (L4R9ListCore.mem_xorPositions D hq' hfq')
      rw [List.length_map, List.length_erase_of_mem hm', List.length_erase_of_mem hm,
        L4R9ListCore.xorPositions_length]
      omega)
  intro v _ horth k hk ⟨sk, hfk⟩ hread
  have hkq : k ≠ q := fun h => hh (h ▸ hread)
  have hkq' : k ≠ q' := fun h => hh' (h ▸ hread)
  exact horth _ (List.mem_map_of_mem ((List.mem_erase_of_ne hkq').mpr
    ((List.mem_erase_of_ne hkq).mpr (L4R9ListCore.mem_xorPositions D hk hfk))))

/-- **K3, one hidden gate.** If an XOR gate feeds no AND gate, the linear part
of every other XOR gate vanishes at `1111`: the remaining three forms leave
only the blind shift `1111`. -/
theorem crit_hidden_even {D : Circuit} (hD : Crit D) {q : Nat} (hq : q < D.length) {s : Bool}
    (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike s) (hh : ¬ AndRead D q)
    {p : Nat} (hp : p < D.length) (hpq : p ≠ q) {s' : Bool}
    (hfp : (D.getD p GATE_DEFAULT).fn = .xorLike s') :
    dot 4 ((runMask [] D).getD p (fun _ => false)) ones4 = false := by
  have hX := (crit_K2 hD).2
  exact crit_ones hD (((L4R9ListCore.xorPositions D).erase q).map
      (fun k => (runMask [] D).getD k (fun _ => false)))
    (by
      rw [List.length_map, List.length_erase_of_mem (L4R9ListCore.mem_xorPositions D hq hfq),
        L4R9ListCore.xorPositions_length]
      omega)
    (fun v _ horth k hk ⟨sk, hfk⟩ hread => by
      have hkq : k ≠ q := fun h => hh (h ▸ hread)
      exact horth _ (List.mem_map_of_mem ((List.mem_erase_of_ne hkq).mpr
        (L4R9ListCore.mem_xorPositions D hk hfk))))
    _ (List.mem_map_of_mem ((List.mem_erase_of_ne hpq).mpr
      (L4R9ListCore.mem_xorPositions D hp hfp)))

/-- **K3, three leaves.** No private `Q = x_a ⊕ x_b` whose only reader is
`P = Q ⊕ x_c`: the linear part of `P` is odd at `1111`. -/
theorem crit_K3_chain {D : Circuit} (hD : Crit D) {q p : Nat} (hp : p < D.length)
    {s s' : Bool} {a b c : Nat}
    (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike s)
    (hlq : (D.getD q GATE_DEFAULT).lhs = .inp a) (hrq : (D.getD q GATE_DEFAULT).rhs = .inp b)
    (hfp : (D.getD p GATE_DEFAULT).fn = .xorLike s')
    (hpq : ((D.getD p GATE_DEFAULT).lhs = .gate q ∧ (D.getD p GATE_DEFAULT).rhs = .inp c) ∨
      ((D.getD p GATE_DEFAULT).lhs = .inp c ∧ (D.getD p GATE_DEFAULT).rhs = .gate q))
    (honly : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q = true → t = p) :
    False := by
  have hmin := hD.minimal
  have hok := L4R3ReplaceGateAt.WFFrom_getD_local 0 D hD.wf p hp
  have hqp : q < p := by
    rcases hpq with ⟨h, _⟩ | ⟨_, h⟩
    · have := hok.1; rw [h] at this; simpa [wireRefOk] using this
    · have := hok.2; rw [h] at this; simpa [wireRefOk] using this
  have hq : q < D.length := by omega
  have hopsq := no_extra_input_operand_of_lengthMinimal hmin crit_profile hq
  have hopsp := no_extra_input_operand_of_lengthMinimal hmin crit_profile hp
  rw [← getD_eq_get_of_lt D q hq GATE_DEFAULT] at hopsq
  rw [← getD_eq_get_of_lt D p hp GATE_DEFAULT] at hopsp
  have heven := crit_hidden_even hD hq hfq (not_andRead_of_xor_reader hfp honly) hp
    (by omega) hfp
  rw [crit_xor_dot hD hp hfp] at heven
  have hqd : dot 4 (wireMask (runMask [] D) (.gate q)) ones4 = false := by
    show dot 4 ((runMask [] D).getD q (fun _ => false)) ones4 = false
    rw [crit_xor_dot hD hq hfq, hlq, hrq, dot_inp_ones (hopsq.1 a hlq),
      dot_inp_ones (hopsq.2 b hrq)]
    all_goals rfl
  rcases hpq with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [hl, hr, hqd, dot_inp_ones (hopsp.2 c hr)] at heven
    simp at heven
  · rw [hl, hr, hqd, dot_inp_ones (hopsp.1 c hl)] at heven
    simp at heven

/-- **K3, four leaves.** No XOR `P = Q ⊕ Q'` of two XOR gates whose only
reader is `P`. With `crit_K3_chain` this covers every private XOR tree on at
least three leaves: its internal nodes below the root feed no AND gate. -/
theorem crit_K3_pair {D : Circuit} (hD : Crit D) {p q q' : Nat} (hp : p < D.length)
    {s sq sq' : Bool} (hfp : (D.getD p GATE_DEFAULT).fn = .xorLike s)
    (hl : (D.getD p GATE_DEFAULT).lhs = .gate q) (hr : (D.getD p GATE_DEFAULT).rhs = .gate q')
    (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike sq)
    (hfq' : (D.getD q' GATE_DEFAULT).fn = .xorLike sq')
    (honly : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q = true → t = p)
    (honly' : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q' = true → t = p) :
    False := by
  have hok := L4R3ReplaceGateAt.WFFrom_getD_local 0 D hD.wf p hp
  have hqp : q < p := by have := hok.1; rw [hl] at this; simpa [wireRefOk] using this
  have hq'p : q' < p := by have := hok.2; rw [hr] at this; simpa [wireRefOk] using this
  have hnd := no_duplicate_operand_of_lengthMinimal hD.minimal crit_profile hp
  rw [← getD_eq_get_of_lt D p hp GATE_DEFAULT] at hnd
  exact crit_two_hidden hD (by omega) (by omega) (fun h => hnd (by rw [hl, hr, h])) hfq hfq'
    (not_andRead_of_xor_reader hfp honly) (not_andRead_of_xor_reader hfp honly')

end KnuthCritical
