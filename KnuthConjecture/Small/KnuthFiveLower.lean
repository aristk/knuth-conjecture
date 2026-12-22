import KnuthConjecture.Small.KnuthBlockedReaders
import KnuthConjecture.Small.KnuthCofactorParity
import KnuthConjecture.Small.KnuthR1

set_option autoImplicit false
namespace KnuthFiveLower
open KnuthMenu KnuthMenuLemmas L4GraphReducedMinimal L4ActualGraphCounts
open KnuthR1

/-- R1 forbids two degree-one inputs at the same gate, for all residues
and all `n ≥ 4`. -/
theorem two_input_degree_one_false {n r : Nat} (hn : 4 ≤ n) {c : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r n) c) {g i j : Nat}
    (hg : g < c.length) (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (hreadI : (c.getD g GATE_DEFAULT).lhs = .inp i ∨ (c.getD g GATE_DEFAULT).rhs = .inp i)
    (hreadJ : (c.getD g GATE_DEFAULT).lhs = .inp j ∨ (c.getD g GATE_DEFAULT).rhs = .inp j)
    (hdi : inpOutDeg c i = 1) (hdj : inpOutDeg c j = 1) : False := by
  have collide {i j : Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j)
      (hreadI : (c.getD g GATE_DEFAULT).lhs = .inp i ∨ (c.getD g GATE_DEFAULT).rhs = .inp i)
      (hreadJ : (c.getD g GATE_DEFAULT).lhs = .inp j ∨ (c.getD g GATE_DEFAULT).rhs = .inp j)
      (hdi : inpOutDeg c i = 1) (hdj : inpOutDeg c j = 1)
      (hgood : L4R1Extraction.HasGoodBranch c i) : False := by
    obtain ⟨p, bias, P, hp, hfn, hbranch⟩ := hgood
    have Gj := L4R4TwoInputGate.hasGoodBranch_swap c hmin.wf i j g hg hreadI hreadJ
      hdi hdj P hp hfn hbranch
    exact good_positions_distinct n r hn c hmin hi hj hij ⟨bias, P, hp, hfn, hbranch⟩ Gj rfl
  rcases degree_one_good_or_bad n r hn c hmin hi hdi with Gi | hBi
  · exact collide hi hj hij hreadI hreadJ hdi hdj Gi
  · obtain ⟨Bi⟩ := hBi
    rcases degree_one_good_or_bad n r hn c hmin hj hdj with Gj | hBj
    · exact collide hj hi hij.symm hreadJ hreadI hdj hdi Gj
    · obtain ⟨Bj⟩ := hBj
      exact hij (bad_inputs_eq n r hn c hmin hi hj Bi Bj)

/-- Gate zero has a primary operand read by at least two gates. -/
theorem first_gate_has_repeated_input {n r : Nat} (hn : 4 ≤ n) {c : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r n) c) :
    ∃ i, i < n ∧ 2 ≤ inpOutDeg c i ∧ refsInpB (c.getD 0 GATE_DEFAULT) i = true := by
  have h0 : 0 < c.length := by
    have := size_lower_bound n r hn c hmin.wf hmin.computes
    omega
  have prof := MOD3_profile r n (by omega)
  have hok := WFFrom_get 0 c hmin.wf 0 h0
  have hnc := no_const_operand_of_lengthMinimal hmin prof h0
  have hin := no_extra_input_operand_of_lengthMinimal hmin prof h0
  have hdup := no_duplicate_operand_of_lengthMinimal hmin prof h0
  have raw : ∀ w : Wire, wireRefOk 0 w → (∀ b, w ≠ .const b) → ∃ i, w = .inp i := by
    intro w hw hc
    cases w with
    | inp i => exact ⟨i, rfl⟩
    | gate q => simp [wireRefOk] at hw
    | const b => exact absurd rfl (hc b)
  obtain ⟨i, hl⟩ := raw _ (by simpa using hok.1) (fun b hb => hnc (Or.inl ⟨b, hb⟩))
  obtain ⟨j, hr⟩ := raw _ (by simpa using hok.2) (fun b hb => hnc (Or.inr ⟨b, hb⟩))
  have hi := hin.1 i hl
  have hj := hin.2 j hr
  have hij : i ≠ j := by intro h; apply hdup; rw [hl, hr, h]
  have hli : (c.getD 0 GATE_DEFAULT).lhs = .inp i := by rwa [getD_eq_get_of_lt c 0 h0]
  have hrj : (c.getD 0 GATE_DEFAULT).rhs = .inp j := by rwa [getD_eq_get_of_lt c 0 h0]
  by_cases hdi : 2 ≤ inpOutDeg c i
  · exact ⟨i, hi, hdi, by unfold refsInpB; rw [hli]; simp⟩
  have hi1 : inpOutDeg c i = 1 := by
    have := inputs_live_of_lengthMinimal hmin prof i hi
    omega
  have hdj : 2 ≤ inpOutDeg c j := by
    have := inputs_live_of_lengthMinimal hmin prof j hj
    apply Classical.byContradiction
    intro h
    exact two_input_degree_one_false hn hmin h0 hi hj hij (Or.inl hli) (Or.inr hrj) hi1 (by omega)
  exact ⟨j, hj, hdj, by unfold refsInpB; rw [hrj]; simp⟩

/-- Fixing the last input saves its entire reader count, independently of
the menu threshold. -/
theorem fix_shorten_readers {r m : Nat} {c : Circuit} (hm : 2 ≤ m)
    (hwf : WFFrom 0 c) (hcomp : ∀ x, circuitOutput c x = MOD 3 r (m + 1) x) (b : Bool) :
    ∃ d : Circuit, WFFrom 0 d ∧ (∀ x, circuitOutput d x = MOD 3 (r + 2 * bn b) m x) ∧
      d.length + inpOutDeg c m ≤ c.length := by
  have hcomp' : ∀ x, circuitOutput (fixInput m b c) x = MOD 3 (r + 2 * bn b) m x := by
    intro x
    rw [circuitOutput_fixInput, hcomp, MOD_fixLast]
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ := CircuitShortenMany.shorten_many
    (MOD3_not_const _ m hm) (MOD3_not_proj _ m hm) c.length (fixInput m b c)
    (inpReaders c m) (WFFrom_fixInput 0 m b c hwf) hcomp' (inpReaders_nodup c m)
    (fun q hq => by
      obtain ⟨hql, href⟩ := mem_inpReaders hq
      exact ⟨hql, by simpa using hql, fixInput_degenAllX m b c hwf q hql href⟩)
  refine ⟨d, hdwf, hdcomp, ?_⟩
  simpa only [fixInput_length, inpReaders_length] using hdlen

/-- Every five-input MOD₃ circuit needs at least nine gates. -/
theorem size_ge_nine (r : Nat) (c : Circuit) (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r 5 x) : 9 ≤ c.length := by
  obtain ⟨d, hmin, hd⟩ := L4R1Complete.exists_lengthMinimalFor_of_witness _ c hwf hcomp
  obtain ⟨i, hi, hdeg, _⟩ := first_gate_has_repeated_input (by omega) hmin
  let e := relabel (swapIdx i 4) d
  have ewf : WFFrom 0 e := WFFrom_relabel _ _ _ hmin.wf
  have ecomp : ∀ x, circuitOutput e x = MOD 3 r 5 x :=
    computes_swap r 5 i 4 hi (by omega) d hmin.computes
  have edeg : 2 ≤ inpOutDeg e 4 := by simpa [e, inpOutDeg_swap] using hdeg
  obtain ⟨b, hb⟩ : ∃ b : Bool, (r + 2 * bn b) % 3 = 0 ∨ (r + 2 * bn b) % 3 = 1 := by
    by_cases hr : r % 3 = 2
    · exact ⟨true, Or.inr (by simp only [bn, ite_true]; omega)⟩
    · exact ⟨false, by simp only [bn, Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.add_zero]; omega⟩
  obtain ⟨z, zwf, zcomp, hz⟩ := fix_shorten_readers (by omega) ewf ecomp b
  have hz7 : 7 ≤ z.length := by
    rcases hb with hb | hb
    · apply L4Lower7.mod40_lower_seven z zwf
      intro x
      rw [zcomp, MOD_mod_residue, hb]
    · apply L4Lower7.mod41_lower_seven z zwf
      intro x
      rw [zcomp, MOD_mod_residue, hb]
  have helen : e.length = d.length := relabel_length _ _
  omega

/-- The zero-slack case at five inputs is impossible; a hypothetical
counterexample with at most nine gates has exactly nine and slack one. -/
theorem nine_gate_slack (r : Nat) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r 5) c) (hlen : c.length ≤ 9) :
    c.length = 9 ∧ BAActual c + QActual 5 c + qN 5 c = 1 := by
  have := size_ge_nine r c hmin.wf hmin.computes
  have he : c.length = 9 := by omega
  exact ⟨he, five_slack_eq_one r c hmin he⟩

theorem b2_size_ge_nine (r : Nat) (C : B2Circuit) (hwf : C.WF)
    (hcomp : ∀ x, C.output x = MOD 3 r 5 x) : 9 ≤ C.gates.length := by
  obtain ⟨c, hcwf, hlen, hccomp⟩ := exists_wf_le_of_b2 C hwf hcomp
    (MOD3_not_const r 5 (by omega))
    (fun i => by simpa using MOD3_not_proj r 5 (by omega) i false)
  have := size_ge_nine r c hcwf hccomp
  omega

/-- At five inputs, the certified three/four-input bounds refute any
menu witness in a circuit strictly below K. -/
theorem no_menu_of_lt {r : Nat} {c : Circuit} (hlen : c.length < knuthK 5 r) :
    ¬ MenuWitness 5 r c := by
  rintro ⟨m, s, d, hm, hm5, hwf, hcomp, hsize⟩
  have hlow : knuthK m s ≤ d.length := by
    have : m = 3 ∨ m = 4 := by omega
    rcases this with rfl | rfl
    · exact kLower_three s d hwf hcomp
    · exact kLower_four s d hwf hcomp
  omega

/-- A noncritical counterexample would have nine gates and one unit of slack.
    The four alternatives for its AND inputs are excluded in `KnuthFiveExact.five_false`. -/
theorem counterexample_structure (r : Nat) (hr : (5 + r) % 3 ≠ 0)
    (c : Circuit) (hmin : LengthMinimalFor (MOD 3 r 5) c) (hlen : c.length ≤ 9) :
    c.length = 9 ∧ BAActual c + QActual 5 c + qN 5 c = 1 ∧
    4 ≤ Acount c ∧ Xcount c ≤ 5 ∧
    (∀ i, i < 5 → inpOutDeg c i = 1 ∨ inpOutDeg c i = 2) ∧
    (∃ i, i < 5 ∧ inpOutDeg c i = 2 ∧ refsInpB (c.getD 0 GATE_DEFAULT) i = true) := by
  obtain ⟨he, hs⟩ := nine_gate_slack r c hmin hlen
  have hK : knuthK 5 r = 10 := by simp [knuthK, knuthDelta, hr]
  have hno : ¬ MenuWitness 5 r c := no_menu_of_lt (by omega)
  have hle (i : Nat) (hi : i < 5) : inpOutDeg c i ≤ 2 := by
    have hcomp := computes_swap r 5 i 4 hi (by omega) c hmin.computes
    have hwf := WFFrom_relabel (swapIdx i 4) 0 c hmin.wf
    have hno' : ¬ MenuWitness 5 r (relabel (swapIdx i 4) c) :=
      fun h => hno (witness_of_swap h)
    have := delta_zero_outdeg_le_two (by omega) hwf hcomp hr hno'
    simpa only [inpOutDeg_swap] using this
  have hA : 4 ≤ Acount c := by
    have ht : TR r 5 = true := by rw [KnuthCofactorParity.TR_residue 5 (by omega)]; simp [hr]
    exact Acount_ge_of_computes_MOD3 c hmin.wf 5 r (by omega) ht hmin.computes
  have hX : Xcount c ≤ 5 := by have := Xcount_Acount_length c; omega
  refine ⟨he, hs, hA, hX, ?_, ?_⟩
  · intro i hi
    have := inputs_live_of_lengthMinimal hmin (MOD3_profile r 5 (by omega)) i hi
    have := hle i hi
    omega
  · obtain ⟨i, hi, hd, href⟩ := first_gate_has_repeated_input (by omega) hmin
    exact ⟨i, hi, by have := hle i hi; omega, href⟩

/-- The cheap-blocked repeated-input branch is closed, including when
the blocked gate and the second input reader share their successor. -/
theorem blocked_repeated_input_false (r : Nat) (hr : (5 + r) % 3 ≠ 0)
    (c : Circuit) (hmin : LengthMinimalFor (MOD 3 r 5) c) (hlen : c.length ≤ 9)
    (i : Nat) (hi : i < 5) (hdeg : 2 ≤ inpOutDeg c i)
    (g : Nat) (hg : g < c.length) (a b cc bb : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hbb : ((c.get ⟨g, hg⟩).lhs = .inp i ∧ bb = a) ∨
      ((c.get ⟨g, hg⟩).rhs = .inp i ∧ bb = b))
    (hthr : fixThr 5 r bb = 3) : False := by
  have hK : knuthK 5 r = 10 := by simp [knuthK, knuthDelta, hr]
  have hno : ¬ MenuWitness 5 r c := no_menu_of_lt (by omega)
  let d := relabel (swapIdx i 4) c
  have dwf : WFFrom 0 d := WFFrom_relabel _ 0 c hmin.wf
  have dcomp : ∀ x, circuitOutput d x = MOD 3 r 5 x :=
    computes_swap r 5 i 4 hi (by omega) c hmin.computes
  have dmin : LengthMinimalFor (MOD 3 r 5) d :=
    lengthMinimalFor_of_same_length hmin dwf dcomp (relabel_length _ _)
  have dg : g < d.length := by simpa [d] using hg
  have dget : d.get ⟨g, dg⟩ = relabelGate (swapIdx i 4) (c.get ⟨g, hg⟩) := by
    simp [d, relabel, List.getElem_map]
  have dfn : (d.get ⟨g, dg⟩).fn = .andLike a b cc := by rw [dget]; exact hfn
  have dbb : ((d.get ⟨g, dg⟩).lhs = .inp 4 ∧ bb = a) ∨
      ((d.get ⟨g, dg⟩).rhs = .inp 4 ∧ bb = b) := by
    rw [dget]
    have hi4 : swapIdx i 4 i = 4 := (swapIdx_eq_right i 4 i).mpr rfl
    rcases hbb with ⟨hl, hb⟩ | ⟨hr, hb⟩
    · refine Or.inl ⟨?_, hb⟩
      change relabelWire (swapIdx i 4) (c.get ⟨g, hg⟩).lhs = .inp 4
      rw [hl]
      exact congrArg Wire.inp hi4
    · refine Or.inr ⟨?_, hb⟩
      change relabelWire (swapIdx i 4) (c.get ⟨g, hg⟩).rhs = .inp 4
      rw [hr]
      exact congrArg Wire.inp hi4
  have dd : 2 ≤ inpOutDeg d 4 := by simpa [d, inpOutDeg_swap] using hdeg
  exact hno (witness_of_swap (KnuthBlockedReaders.blocked_two_readers_witness
    (by omega) dmin dd g dg a b cc bb dfn dbb (Nat.le_of_eq hthr)))

end KnuthFiveLower
