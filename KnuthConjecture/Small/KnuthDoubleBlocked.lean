import KnuthConjecture.Small.KnuthFiveLower

set_option autoImplicit false
namespace KnuthDoubleBlocked
open KnuthMenu KnuthMenuLemmas KnuthBlockedReaders
open L4GraphReducedMinimal L4ActualGraphCounts L4ParityReadOnce
open L4R4ConeANDResidualClosed

theorem other_reader_of_branch {c : Circuit} {g h : Nat} (hd : 2 ≤ gateOutDeg c g) :
    ∃ u, u < c.length ∧ refsGateB (c.getD u GATE_DEFAULT) g = true ∧ u ≠ h := by
  apply Classical.byContradiction
  intro hno
  have hsub : ∀ u ∈ gateReaders c g, u ∈ [h] := by
    intro u hu
    obtain ⟨hrange, href⟩ := List.mem_filter.mp hu
    have hul := List.mem_range.mp hrange
    have he : u = h := by
      apply Classical.byContradiction
      intro hne
      exact hno ⟨u, hul, href, hne⟩
    simp [he]
  have hlen := L4R9ListCore.nodup_subset_length_le (gateReaders c g) [h]
    (List.Nodup.sublist List.filter_sublist List.nodup_range) hsub
  rw [gateReaders_length] at hlen
  simp only [List.length_cons, List.length_nil] at hlen
  omega

/-- A live gate reading input i has a reader different from any other
gate reading i: otherwise the shared-input triangle would shorten. -/
theorem reader_avoiding_shared_input {f : (Nat → Bool) → Bool} {c : Circuit}
    (hmin : LengthMinimalFor f c) {g h i : Nat}
    (hg : g + 1 < c.length)
    (hgi : refsInpB (c.getD g GATE_DEFAULT) i = true)
    (hhi : refsInpB (c.getD h GATE_DEFAULT) i = true) :
    ∃ u, u < c.length ∧ refsGateB (c.getD u GATE_DEFAULT) g = true ∧ u ≠ h := by
  have hlive := gates_live_of_lengthMinimal hmin g hg
  by_cases hb : 2 ≤ gateOutDeg c g
  · exact other_reader_of_branch hb
  obtain ⟨u, hu, hur⟩ := exists_reader_of_pos hlive
  refine ⟨u, hu, hur, ?_⟩
  intro he
  subst u
  have hn := private_reader_no_shared_input hmin hu (by omega) hur hgi
  rw [hhi] at hn
  contradiction

theorem fix_reader {c : Circuit} {m g t : Nat} (b : Bool)
    (ht : t < c.length) (hr : refsGateB (c.getD t GATE_DEFAULT) g = true) :
    refsGateB ((fixInput m b c).getD t GATE_DEFAULT) g = true := by
  have hmem : t ∈ gateReaders c g := List.mem_filter.mpr ⟨List.mem_range.mpr ht, hr⟩
  have he : gateReaders (fixInput m b c) g = gateReaders c g :=
    gateReaders_map c g _ (fun gd => refsGateB_fixInputGate m b gd g)
  rw [← he] at hmem
  exact (List.mem_filter.mp hmem).2

theorem constant_not_last {r m : Nat} {c : Circuit} (hm : 2 ≤ m)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (m + 1) x)
    (bb : Bool) {g : Nat} (hg : g < c.length) (v : Bool)
    (hv : ∀ x, (runCircuitAux x [] (fixInput m bb c)).getD g false = v) :
    g + 1 < c.length := by
  apply Nat.lt_of_le_of_ne (by omega)
  intro he
  obtain ⟨x, hx⟩ := MOD3_not_const (r + 2 * bn bb) m hm v
  apply hx
  rw [← MOD_fixLast, ← hcomp, ← circuitOutput_fixInput]
  rw [output_eq_getD_last (fixInput m bb c) x (by simpa using (show 0 < c.length by omega))]
  rw [fixInput_length, show c.length - 1 = g by omega]
  exact hv x

theorem two_const_reader_const {d : Circuit} (hwf : WFFrom 0 d)
    {g h t : Nat} (ht : t < d.length) (hgh : g ≠ h)
    (htg : refsGateB (d.getD t GATE_DEFAULT) g = true)
    (hth : refsGateB (d.getD t GATE_DEFAULT) h = true)
    (vg vh : Bool)
    (cg : ∀ x, (runCircuitAux x [] d).getD g false = vg)
    (ch : ∀ x, (runCircuitAux x [] d).getD h false = vh) :
    ∃ v, ∀ x, (runCircuitAux x [] d).getD t false = v := by
  have rg : gateReads d t (.gate g) := by simpa [gateReads, refsGateB] using htg
  have rh : gateReads d t (.gate h) := by simpa [gateReads, refsGateB] using hth
  rcases rg with hl | hr <;> rcases rh with hl' | hr'
  · have := hl.symm.trans hl'; simp at this; exact absurd this hgh
  · refine ⟨evalGate (d.getD t GATE_DEFAULT).fn vg vh, fun x => ?_⟩
    rw [runCircuitAux_getD_self x d hwf t ht]
    rw [← getD_eq_get_of_lt d t ht, hl, hr']
    change evalGate _ ((runCircuitAux x [] d).getD g false)
      ((runCircuitAux x [] d).getD h false) = _
    rw [cg, ch]
  · refine ⟨evalGate (d.getD t GATE_DEFAULT).fn vh vg, fun x => ?_⟩
    rw [runCircuitAux_getD_self x d hwf t ht]
    rw [← getD_eq_get_of_lt d t ht, hl', hr]
    change evalGate _ ((runCircuitAux x [] d).getD h false)
      ((runCircuitAux x [] d).getD g false) = _
    rw [ch, cg]
  · have := hr.symm.trans hr'; simp at this; exact absurd this hgh

/-- Two distinct readers of one input, both constant under the same
fixation, force four degenerate positions in a length-minimal circuit. -/
theorem two_blocked_four_degen {r m : Nat} {c : Circuit} (hm : 2 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c) (bb : Bool)
    {g h : Nat} (hg : g < c.length) (hh : h < c.length) (hgh : g < h)
    (hgi : refsInpB (c.getD g GATE_DEFAULT) m = true)
    (hhi : refsInpB (c.getD h GATE_DEFAULT) m = true)
    (vg vh : Bool)
    (cg : ∀ x, (runCircuitAux x [] (fixInput m bb c)).getD g false = vg)
    (ch : ∀ x, (runCircuitAux x [] (fixInput m bb c)).getD h false = vh) :
    ∃ S : List Nat, S.Nodup ∧ S.length = 4 ∧
      ∀ q ∈ S, q < c.length ∧ DegenAllX (fixInput m bb c) q := by
  have hgint := constant_not_last hm hmin.computes bb hg vg cg
  have hhint := constant_not_last hm hmin.computes bb hh vh ch
  obtain ⟨t, ht, hth⟩ := exists_reader_of_pos (gates_live_of_lengthMinimal hmin h hhint)
  obtain ⟨u, hu, hug, huh⟩ := reader_avoiding_shared_input hmin hgint hgi hhi
  have hht : h < t := lt_of_gateReads_gate c hmin.wf ht (by simpa [gateReads, refsGateB] using hth)
  have hgu : g < u := lt_of_gateReads_gate c hmin.wf hu (by simpa [gateReads, refsGateB] using hug)
  let d := fixInput m bb c
  have dwf : WFFrom 0 d := WFFrom_fixInput 0 m bb c hmin.wf
  have cone (p : Nat) (hp : p < c.length) (v : Bool)
      (cp : ∀ x, (runCircuitAux x [] d).getD p false = v) :
      ∀ q, q < c.length → refsGateB (c.getD q GATE_DEFAULT) p = true → DegenAllX d q := by
    intro q hq hqr
    have hdqr := fix_reader (m := m) bb hq hqr
    have hmem : q ∈ gateReaders d p :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by simpa [d] using hq), hdqr⟩
    exact (cone_degen dwf p (by simpa [d] using hp) v cp q (List.mem_cons_of_mem _ hmem)).2
  have dg : DegenAllX d g := Or.inl ⟨vg, cg⟩
  have dh : DegenAllX d h := Or.inl ⟨vh, ch⟩
  have dt : DegenAllX d t := cone h hh vh ch t ht hth
  by_cases hut : u = t
  · subst u
    obtain ⟨vt, ct⟩ := two_const_reader_const dwf (by simpa [d] using ht) (by omega)
      (fix_reader bb ht hug) (fix_reader bb ht hth) vg vh cg ch
    have htint := constant_not_last hm hmin.computes bb ht vt ct
    obtain ⟨v, hv, hvt⟩ := exists_reader_of_pos (gates_live_of_lengthMinimal hmin t htint)
    have htv : t < v := lt_of_gateReads_gate c hmin.wf hv (by simpa [gateReads, refsGateB] using hvt)
    refine ⟨[g, h, t, v], by simp; omega, rfl, ?_⟩
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨hg, dg⟩
    · exact ⟨hh, dh⟩
    · exact ⟨ht, dt⟩
    · exact ⟨hv, cone t ht vt ct q hv hvt⟩
  · refine ⟨[g, h, t, u], by simp; omega, rfl, ?_⟩
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨hg, dg⟩
    · exact ⟨hh, dh⟩
    · exact ⟨ht, dt⟩
    · exact ⟨hu, cone g hg vg cg q hu hug⟩

theorem fixThr_le_four (n r : Nat) (b : Bool) : fixThr n r b ≤ 4 := by
  unfold fixThr
  split <;> omega

/-- The four deletions meet even the expensive fixation threshold. -/
theorem two_blocked_witness {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c) (bb : Bool)
    {g h : Nat} (hg : g < c.length) (hh : h < c.length) (hgh : g ≠ h)
    (hgi : refsInpB (c.getD g GATE_DEFAULT) m = true)
    (hhi : refsInpB (c.getD h GATE_DEFAULT) m = true)
    (vg vh : Bool)
    (cg : ∀ x, (runCircuitAux x [] (fixInput m bb c)).getD g false = vg)
    (ch : ∀ x, (runCircuitAux x [] (fixInput m bb c)).getD h false = vh) :
    MenuWitness (m + 1) r c := by
  have hex : ∃ S : List Nat, S.Nodup ∧ S.length = 4 ∧
      ∀ q ∈ S, q < c.length ∧ DegenAllX (fixInput m bb c) q := by
    by_cases hlt : g < h
    · exact two_blocked_four_degen (by omega) hmin bb hg hh hlt hgi hhi vg vh cg ch
    · exact two_blocked_four_degen (by omega) hmin bb hh hg (by omega) hhi hgi vh vg ch cg
  obtain ⟨S, hnd, hlen, hS⟩ := hex
  exact fix_degen_witness hm hmin.wf hmin.computes bb S hnd hS
    (by rw [hlen]; exact fixThr_le_four _ _ _)

theorem two_input_readers_degree {c : Circuit} {i g h : Nat}
    (hg : g < c.length) (hh : h < c.length) (hgh : g ≠ h)
    (hgi : refsInpB (c.getD g GATE_DEFAULT) i = true)
    (hhi : refsInpB (c.getD h GATE_DEFAULT) i = true) : 2 ≤ inpOutDeg c i := by
  have hsub : ∀ q ∈ [g, h], q ∈ inpReaders c i := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr hg, hgi⟩
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr hh, hhi⟩
  have := L4R9ListCore.nodup_subset_length_le [g, h] (inpReaders c i) (by simp [hgh]) hsub
  simpa only [List.length_cons, List.length_nil, inpReaders_length] using this

/-- Two nonlinear readers of an input always fire the restriction menu.
If their blocking bits differ, one is cheap; if they agree, both readers
are blocked and four deletions suffice. -/
theorem two_and_readers_witness {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c)
    {g h : Nat} (hg : g < c.length) (hh : h < c.length) (hgh : g ≠ h)
    (hgi : (c.get ⟨g, hg⟩).lhs = .inp m ∨ (c.get ⟨g, hg⟩).rhs = .inp m)
    (hhi : (c.get ⟨h, hh⟩).lhs = .inp m ∨ (c.get ⟨h, hh⟩).rhs = .inp m)
    (ag bg cg ah bh ch : Bool)
    (hfg : (c.get ⟨g, hg⟩).fn = .andLike ag bg cg)
    (hfh : (c.get ⟨h, hh⟩).fn = .andLike ah bh ch) : MenuWitness (m + 1) r c := by
  have choose_bit (p : Nat) (hp : p < c.length) (a b : Bool)
      (hr : (c.get ⟨p, hp⟩).lhs = .inp m ∨ (c.get ⟨p, hp⟩).rhs = .inp m) :
      ∃ v : Bool, ((c.get ⟨p, hp⟩).lhs = .inp m ∧ v = a) ∨
        ((c.get ⟨p, hp⟩).rhs = .inp m ∧ v = b) := by
    rcases hr with hl | hr
    · exact ⟨a, Or.inl ⟨hl, rfl⟩⟩
    · exact ⟨b, Or.inr ⟨hr, rfl⟩⟩
  obtain ⟨vg, hvg⟩ := choose_bit g hg ag bg hgi
  obtain ⟨vh, hvh⟩ := choose_bit h hh ah bh hhi
  have hgi' : refsInpB (c.getD g GATE_DEFAULT) m = true := by
    rw [getD_eq_get_of_lt c g hg]; simpa only [refsInpB, Bool.or_eq_true, beq_iff_eq] using hgi
  have hhi' : refsInpB (c.getD h GATE_DEFAULT) m = true := by
    rw [getD_eq_get_of_lt c h hh]; simpa only [refsInpB, Bool.or_eq_true, beq_iff_eq] using hhi
  have hd := two_input_readers_degree hg hh hgh hgi' hhi'
  by_cases he : vg = vh
  · subst vh
    exact two_blocked_witness hm hmin vg hg hh hgh hgi' hhi' cg ch
      (blocked_const hmin.wf g hg ag bg cg hfg (by rcases hgi with hl | hr; exact Or.inl ⟨hl, trivial⟩; exact Or.inr hr) vg hvg)
      (blocked_const hmin.wf h hh ah bh ch hfh (by rcases hhi with hl | hr; exact Or.inl ⟨hl, trivial⟩; exact Or.inr hr) vg hvh)
  · have cheap : ∃ v, fixThr (m + 1) r v ≤ 3 := by
      by_cases hδ : (m + 1 + r) % 3 = 0
      · exact ⟨false, by rw [fixThr_delta_one _ _ _ hδ]; omega⟩
      · obtain ⟨v, hv⟩ := fixThr_delta_zero _ _ hδ
        exact ⟨v, Nat.le_of_eq hv⟩
    obtain ⟨v, hv⟩ := cheap
    have hvgh : v = vg ∨ v = vh := by
      by_cases ne : v = vg
      · exact Or.inl ne
      apply Or.inr
      exact (Bool.eq_not_of_ne ne).trans (Bool.eq_not_of_ne (Ne.symm he)).symm
    rcases hvgh with rfl | rfl
    · exact blocked_two_readers_witness hm hmin hd g hg ag bg cg v hfg hvg hv
    · exact blocked_two_readers_witness hm hmin hd h hh ah bh ch v hfh hvh hv

/-- Transport the two-AND obstruction to any primary input. -/
theorem two_and_readers_witness_at {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c) (i : Nat) (hi : i < m + 1)
    {g h : Nat} (hg : g < c.length) (hh : h < c.length) (hgh : g ≠ h)
    (hgi : (c.get ⟨g, hg⟩).lhs = .inp i ∨ (c.get ⟨g, hg⟩).rhs = .inp i)
    (hhi : (c.get ⟨h, hh⟩).lhs = .inp i ∨ (c.get ⟨h, hh⟩).rhs = .inp i)
    (ag bg cg ah bh ch : Bool)
    (hfg : (c.get ⟨g, hg⟩).fn = .andLike ag bg cg)
    (hfh : (c.get ⟨h, hh⟩).fn = .andLike ah bh ch) : MenuWitness (m + 1) r c := by
  let d := relabel (swapIdx i m) c
  have dwf : WFFrom 0 d := WFFrom_relabel _ 0 c hmin.wf
  have dcomp : ∀ x, circuitOutput d x = MOD 3 r (m + 1) x :=
    computes_swap r (m + 1) i m hi (by omega) c hmin.computes
  have dmin : LengthMinimalFor (MOD 3 r (m + 1)) d :=
    lengthMinimalFor_of_same_length hmin dwf dcomp (relabel_length _ _)
  have dlen : d.length = c.length := relabel_length _ _
  have dget (p : Nat) (hp : p < c.length) :
      d.get ⟨p, by omega⟩ = relabelGate (swapIdx i m) (c.get ⟨p, hp⟩) := by
    simp [d, relabel, List.getElem_map]
  have liftReader (p : Nat) (hp : p < c.length)
      (hr : (c.get ⟨p, hp⟩).lhs = .inp i ∨ (c.get ⟨p, hp⟩).rhs = .inp i) :
      (d.get ⟨p, by omega⟩).lhs = .inp m ∨ (d.get ⟨p, by omega⟩).rhs = .inp m := by
    rw [dget]
    have him : swapIdx i m i = m := (swapIdx_eq_right i m i).mpr rfl
    rcases hr with hl | hr
    · apply Or.inl
      change relabelWire (swapIdx i m) (c.get ⟨p, hp⟩).lhs = .inp m
      rw [hl]; exact congrArg Wire.inp him
    · apply Or.inr
      change relabelWire (swapIdx i m) (c.get ⟨p, hp⟩).rhs = .inp m
      rw [hr]; exact congrArg Wire.inp him
  exact witness_of_swap (two_and_readers_witness hm dmin
    (show g < d.length by omega) (show h < d.length by omega) hgh
    (liftReader g hg hgi) (liftReader h hh hhi) ag bg cg ah bh ch
    (by rw [dget]; exact hfg) (by rw [dget]; exact hfh))

/-- Without a menu witness, any two distinct readers of an input include
an XOR. No small-size or slack assumption is needed. -/
theorem reader_pair_has_xor {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c)
    (hno : ¬ MenuWitness (m + 1) r c) (i : Nat) (hi : i < m + 1)
    {g h : Nat} (hg : g < c.length) (hh : h < c.length) (hgh : g ≠ h)
    (hgi : (c.get ⟨g, hg⟩).lhs = .inp i ∨ (c.get ⟨g, hg⟩).rhs = .inp i)
    (hhi : (c.get ⟨h, hh⟩).lhs = .inp i ∨ (c.get ⟨h, hh⟩).rhs = .inp i) :
    (∃ b, (c.get ⟨g, hg⟩).fn = .xorLike b) ∨
      (∃ b, (c.get ⟨h, hh⟩).fn = .xorLike b) := by
  cases hfg : (c.get ⟨g, hg⟩).fn with
  | xorLike b => exact Or.inl ⟨b, rfl⟩
  | andLike ag bg cg =>
      cases hfh : (c.get ⟨h, hh⟩).fn with
      | xorLike b => exact Or.inr ⟨b, rfl⟩
      | andLike ah bh ch =>
          exact False.elim (hno (two_and_readers_witness_at hm hmin i hi hg hh hgh hgi hhi
            ag bg cg ah bh ch hfg hfh))

theorem five_reader_pair_has_xor (r : Nat) (hr : (5 + r) % 3 ≠ 0)
    (c : Circuit) (hmin : LengthMinimalFor (MOD 3 r 5) c) (hlen : c.length ≤ 9)
    (i : Nat) (hi : i < 5) {g h : Nat}
    (hg : g < c.length) (hh : h < c.length) (hgh : g ≠ h)
    (hgi : (c.get ⟨g, hg⟩).lhs = .inp i ∨ (c.get ⟨g, hg⟩).rhs = .inp i)
    (hhi : (c.get ⟨h, hh⟩).lhs = .inp i ∨ (c.get ⟨h, hh⟩).rhs = .inp i) :
    (∃ b, (c.get ⟨g, hg⟩).fn = .xorLike b) ∨
      (∃ b, (c.get ⟨h, hh⟩).fn = .xorLike b) := by
  have hK : knuthK 5 r = 10 := by simp [knuthK, knuthDelta, hr]
  exact reader_pair_has_xor (by omega) hmin
    (KnuthFiveLower.no_menu_of_lt (by omega)) i hi hg hh hgh hgi hhi

end KnuthDoubleBlocked
