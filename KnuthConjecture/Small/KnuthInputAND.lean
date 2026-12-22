import KnuthConjecture.Small.KnuthDoubleBlocked

set_option autoImplicit false
namespace KnuthInputAND
open KnuthMenu KnuthMenuLemmas L4GraphReducedMinimal L4ActualGraphCounts R1Star
open L4InputANDXorConsumerForcedThird

/-- The sole reader of an input leaves all other gates independent of it. -/
theorem only_reader_getD {c : Circuit} {i p : Nat} (hd : inpOutDeg c i = 1)
    (hp : p < c.length)
    (hr : (c.getD p GATE_DEFAULT).lhs = .inp i ∨ (c.getD p GATE_DEFAULT).rhs = .inp i) :
    ∀ q, q < c.length → q ≠ p → refsInpB (c.getD q GATE_DEFAULT) i = false := by
  intro q hq hqp
  apply Bool.eq_false_iff.mpr
  intro hread
  exact hqp (inp_reader_unique_of_outDeg_one c i q p hd hq hp
    (by simpa [refsInpB] using hread) hr)

/-- An input read only by a direct input-AND is hidden when its other
input is blocked, contradicting the XOR slice of MOD₃. -/
theorem direct_and_right_not_private (n r : Nat) (hn : 4 ≤ n) (c : Circuit)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x)
    {p i j : Nat} (hp : p < c.length) (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (a b cc : Bool) (hfn : (c.getD p GATE_DEFAULT).fn = .andLike a b cc)
    (hl : (c.getD p GATE_DEFAULT).lhs = .inp i)
    (hr : (c.getD p GATE_DEFAULT).rhs = .inp j) : inpOutDeg c j ≠ 1 := by
  intro hd
  let D := KnuthR1PairView.of_computes n r hn c hcomp hi hj hij
  let x := D.view.embed a false D.zM
  let y := D.view.embed a true D.zM
  have hagree : ∀ k, k ≠ j → x k = y k := by
    intro k hkj
    by_cases hki : k = i
    · subst k
      exact (D.view.at_i _ _ _).trans (D.view.at_i _ _ _).symm
    · exact D.view.off_pair _ _ _ _ _ k hki hkj
  have hrun := runCircuitAux_eq_of_only_reader_blocked_and i j a b cc x y hagree
    (D.view.at_i _ _ _) (D.view.at_i _ _ _) c [] p hp hfn hl hr
    (only_reader_getD hd hp (Or.inr hr))
  have hout : circuitOutput c x = circuitOutput c y := congrArg (fun v : List Bool => v.getLastD false) hrun
  change circuitOutput c (D.view.embed a false D.zM) = circuitOutput c (D.view.embed a true D.zM) at hout
  rw [D.view.computes, D.view.computes] at hout
  cases a <;> simp [target, D.middle, sliceF] at hout

theorem direct_and_left_not_private (n r : Nat) (hn : 4 ≤ n) (c : Circuit)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x)
    {p i j : Nat} (hp : p < c.length) (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (a b cc : Bool) (hfn : (c.getD p GATE_DEFAULT).fn = .andLike a b cc)
    (hl : (c.getD p GATE_DEFAULT).lhs = .inp i)
    (hr : (c.getD p GATE_DEFAULT).rhs = .inp j) : inpOutDeg c i ≠ 1 := by
  intro hd
  let D := KnuthR1PairView.of_computes n r hn c hcomp hi hj hij
  let x := D.view.embed false b D.zM
  let y := D.view.embed true b D.zM
  have hagree : ∀ k, k ≠ i → x k = y k := by
    intro k hki
    by_cases hkj : k = j
    · subst k
      exact (D.view.at_j _ _ _).trans (D.view.at_j _ _ _).symm
    · exact D.view.off_pair _ _ _ _ _ k hki hkj
  have hrun := runCircuitAux_eq_of_only_reader_blocked_and_left i j a b cc x y hagree
    (D.view.at_j _ _ _) (D.view.at_j _ _ _) c [] p hp hfn hl hr
    (only_reader_getD hd hp (Or.inl hl))
  have hout : circuitOutput c x = circuitOutput c y := congrArg (fun v : List Bool => v.getLastD false) hrun
  change circuitOutput c (D.view.embed false b D.zM) = circuitOutput c (D.view.embed true b D.zM) at hout
  rw [D.view.computes, D.view.computes] at hout
  cases b <;> simp [target, D.middle, sliceF] at hout

/-- Both operands of a direct input-AND must have at least two readers. -/
theorem direct_and_degrees (n r : Nat) (hn : 4 ≤ n) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r n) c)
    {p i j : Nat} (hp : p < c.length) (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (a b cc : Bool) (hfn : (c.getD p GATE_DEFAULT).fn = .andLike a b cc)
    (hl : (c.getD p GATE_DEFAULT).lhs = .inp i)
    (hr : (c.getD p GATE_DEFAULT).rhs = .inp j) :
    2 ≤ inpOutDeg c i ∧ 2 ≤ inpOutDeg c j := by
  have hdi := direct_and_left_not_private n r hn c hmin.computes hp hi hj hij a b cc hfn hl hr
  have hdj := direct_and_right_not_private n r hn c hmin.computes hp hi hj hij a b cc hfn hl hr
  have hi0 := inputs_live_of_lengthMinimal hmin (MOD3_profile r n (by omega)) i hi
  have hj0 := inputs_live_of_lengthMinimal hmin (MOD3_profile r n (by omega)) j hj
  omega

theorem fixThr_ge_three {n r : Nat} (hr : (n + r) % 3 ≠ 0) (b : Bool) :
    3 ≤ fixThr n r b := by
  simp only [fixThr, knuthDelta, ite_eq_right hr, Nat.sub_zero]
  omega

/-- In a nine-gate counterexample, a direct input-AND reads two inputs of
degree two, and both blocking biases equal the expensive fixation bit. -/
theorem five_direct_and_structure (r : Nat) (hδ : (5 + r) % 3 ≠ 0)
    (c : Circuit) (hmin : LengthMinimalFor (MOD 3 r 5) c) (hlen : c.length ≤ 9)
    {p i j : Nat} (hp : p < c.length) (hi : i < 5) (hj : j < 5) (hij : i ≠ j)
    (a b cc : Bool) (hfn : (c.getD p GATE_DEFAULT).fn = .andLike a b cc)
    (hl : (c.getD p GATE_DEFAULT).lhs = .inp i)
    (hr : (c.getD p GATE_DEFAULT).rhs = .inp j) :
    inpOutDeg c i = 2 ∧ inpOutDeg c j = 2 ∧ a = b ∧ fixThr 5 r a = 4 := by
  obtain ⟨hdi, hdj⟩ := direct_and_degrees 5 r (by omega) c hmin hp hi hj hij a b cc hfn hl hr
  have hstr := KnuthFiveLower.counterexample_structure r hδ c hmin hlen
  have hi12 := hstr.2.2.2.2.1 i hi
  have hj12 := hstr.2.2.2.2.1 j hj
  have hget := getD_eq_get_of_lt c p hp
  have hfn' : (c.get ⟨p, hp⟩).fn = .andLike a b cc := by rwa [hget] at hfn
  have hl' : (c.get ⟨p, hp⟩).lhs = .inp i := by rwa [hget] at hl
  have hr' : (c.get ⟨p, hp⟩).rhs = .inp j := by rwa [hget] at hr
  have ha3 : fixThr 5 r a ≠ 3 := by
    intro ha
    exact KnuthFiveLower.blocked_repeated_input_false r hδ c hmin hlen i hi hdi
      p hp a b cc a hfn' (Or.inl ⟨hl', rfl⟩) ha
  have hb3 : fixThr 5 r b ≠ 3 := by
    intro hb
    exact KnuthFiveLower.blocked_repeated_input_false r hδ c hmin hlen j hj hdj
      p hp a b cc b hfn' (Or.inr ⟨hr', rfl⟩) hb
  have ha4 : fixThr 5 r a = 4 := by
    have := fixThr_ge_three hδ a
    have := KnuthDoubleBlocked.fixThr_le_four 5 r a
    omega
  have hab : a = b := by
    apply Classical.byContradiction
    intro hne
    obtain ⟨v, hv⟩ := fixThr_delta_zero 5 r hδ
    have hvab : v = a ∨ v = b := by
      by_cases ne : v = a
      · exact Or.inl ne
      apply Or.inr
      exact (Bool.eq_not_of_ne ne).trans (Bool.eq_not_of_ne (Ne.symm hne)).symm
    rcases hvab with hvab | hvab
    · exact ha3 (hvab ▸ hv)
    · exact hb3 (hvab ▸ hv)
  exact ⟨by omega, by omega, hab, ha4⟩

theorem other_input_reader {c : Circuit} {i p : Nat} (hd : 2 ≤ inpOutDeg c i) :
    ∃ q, ∃ hq : q < c.length, q ≠ p ∧
      ((c.get ⟨q, hq⟩).lhs = .inp i ∨ (c.get ⟨q, hq⟩).rhs = .inp i) := by
  apply Classical.byContradiction
  intro hno
  have hsub : ∀ q ∈ inpReaders c i, q ∈ [p] := by
    intro q hq
    obtain ⟨hql, hqr⟩ := mem_inpReaders hq
    have he : q = p := by
      apply Classical.byContradiction
      intro hne
      exact hno ⟨q, hql, hne, hqr⟩
    simp [he]
  have := L4R9ListCore.nodup_subset_length_le (inpReaders c i) [p] (inpReaders_nodup c i) hsub
  rw [inpReaders_length] at this
  simp only [List.length_cons, List.length_nil] at this
  omega

/-- Every operand of an input-AND in the remaining five-input case has
a second reader, necessarily XOR. The two second readers may coincide. -/
theorem five_input_and_second_reader_xor (r : Nat) (hδ : (5 + r) % 3 ≠ 0)
    (c : Circuit) (hmin : LengthMinimalFor (MOD 3 r 5) c) (hlen : c.length ≤ 9)
    {p i : Nat} (hp : p < c.length) (hi : i < 5) (hdeg : 2 ≤ inpOutDeg c i)
    (a b cc : Bool) (hfn : (c.get ⟨p, hp⟩).fn = .andLike a b cc)
    (hread : (c.get ⟨p, hp⟩).lhs = .inp i ∨ (c.get ⟨p, hp⟩).rhs = .inp i) :
    ∃ q, ∃ hq : q < c.length, q ≠ p ∧
      ((c.get ⟨q, hq⟩).lhs = .inp i ∨ (c.get ⟨q, hq⟩).rhs = .inp i) ∧
      ∃ s, (c.get ⟨q, hq⟩).fn = .xorLike s := by
  obtain ⟨q, hq, hqp, hqr⟩ := other_input_reader (p := p) hdeg
  have hx := KnuthDoubleBlocked.five_reader_pair_has_xor r hδ c hmin hlen i hi hp hq
    hqp.symm hread hqr
  rcases hx with ⟨s, hs⟩ | hx
  · rw [hfn] at hs; cases hs
  · exact ⟨q, hq, hqp, hqr, hx⟩

end KnuthInputAND
