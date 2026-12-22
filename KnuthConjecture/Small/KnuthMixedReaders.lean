import KnuthConjecture.Small.KnuthInputAND

set_option autoImplicit false
namespace KnuthMixedReaders
open KnuthMenu KnuthMenuLemmas KnuthBlockedReaders KnuthDoubleBlocked
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

theorem refsInpB_of_get {c : Circuit} {p i : Nat} (hp : p < c.length)
    (h : (c.get ⟨p, hp⟩).lhs = .inp i ∨ (c.get ⟨p, hp⟩).rhs = .inp i) :
    refsInpB (c.getD p GATE_DEFAULT) i = true := by
  rw [getD_eq_get_of_lt c p hp]
  simpa only [refsInpB, Bool.or_eq_true, beq_iff_eq] using h

theorem fixInput_get {m : Nat} {c : Circuit} (bb : Bool) {p : Nat} (hp : p < c.length) :
    (fixInput m bb c).get ⟨p, by rw [fixInput_length]; exact hp⟩ =
      fixInputGate m bb (c.get ⟨p, hp⟩) := by
  simp [fixInput, List.getElem_map]

/-- A gate reading the fixed input and a gate that is constant after the
fixation is itself constant. -/
theorem fixed_reader_const {m : Nat} {c : Circuit} (hwf : WFFrom 0 c) (bb : Bool)
    {g h : Nat} (hh : h < c.length)
    (hread : ((c.get ⟨h, hh⟩).lhs = .inp m ∧ (c.get ⟨h, hh⟩).rhs = .gate g) ∨
      ((c.get ⟨h, hh⟩).lhs = .gate g ∧ (c.get ⟨h, hh⟩).rhs = .inp m))
    (vg : Bool) (cg : ∀ x, (runCircuitAux x [] (fixInput m bb c)).getD g false = vg) :
    ∃ v, ∀ x, (runCircuitAux x [] (fixInput m bb c)).getD h false = v := by
  have hwf1 := WFFrom_fixInput 0 m bb c hwf
  have hh1 : h < (fixInput m bb c).length := by rw [fixInput_length]; exact hh
  rcases hread with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · refine ⟨evalGate (c.get ⟨h, hh⟩).fn bb vg, fun x => ?_⟩
    rw [runCircuitAux_getD_self x _ hwf1 h hh1, fixInput_get bb hh]
    show evalGate (c.get ⟨h, hh⟩).fn
      (getWire x _ (fixInputWire m bb (c.get ⟨h, hh⟩).lhs))
      (getWire x _ (fixInputWire m bb (c.get ⟨h, hh⟩).rhs)) = _
    rw [hl, hr]
    show evalGate _ (getWire x _ (if m = m then Wire.const bb else Wire.inp m))
      ((runCircuitAux x [] (fixInput m bb c)).getD g false) = _
    rw [ite_eq_left rfl, cg]
    rfl
  · refine ⟨evalGate (c.get ⟨h, hh⟩).fn vg bb, fun x => ?_⟩
    rw [runCircuitAux_getD_self x _ hwf1 h hh1, fixInput_get bb hh]
    show evalGate (c.get ⟨h, hh⟩).fn
      (getWire x _ (fixInputWire m bb (c.get ⟨h, hh⟩).lhs))
      (getWire x _ (fixInputWire m bb (c.get ⟨h, hh⟩).rhs)) = _
    rw [hl, hr]
    show evalGate _ ((runCircuitAux x [] (fixInput m bb c)).getD g false)
      (getWire x _ (if m = m then Wire.const bb else Wire.inp m)) = _
    rw [ite_eq_left rfl, cg]
    rfl

/-- **Branching blocked AND next to a second input reader.** If input `m`
is read by a second gate, a blocked AND reader of `m` with two readers
gives four degenerate positions. Every fixation threshold is at most
four, so the menu fires. -/
theorem and_reader_branch_witness {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c)
    (hinput : 2 ≤ inpOutDeg c m)
    (g : Nat) (hg : g < c.length) (a b cc bb : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hbb : ((c.get ⟨g, hg⟩).lhs = .inp m ∧ bb = a) ∨
      ((c.get ⟨g, hg⟩).rhs = .inp m ∧ bb = b))
    (hbranch : 2 ≤ gateOutDeg c g) : MenuWitness (m + 1) r c := by
  have hgm : (c.get ⟨g, hg⟩).lhs = .inp m ∨ (c.get ⟨g, hg⟩).rhs = .inp m := by
    rcases hbb with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have cg := blocked_const hmin.wf g hg a b cc hfn
    (by rcases hgm with h | h; exact Or.inl ⟨h, trivial⟩; exact Or.inr h) bb hbb
  obtain ⟨h, hh, hhg, hhm⟩ := KnuthInputAND.other_input_reader (p := g) hinput
  by_cases hread : (c.get ⟨h, hh⟩).lhs = .gate g ∨ (c.get ⟨h, hh⟩).rhs = .gate g
  · -- `h` reads both `m` and `g`, so it is constant too.
    have hpair : ((c.get ⟨h, hh⟩).lhs = .inp m ∧ (c.get ⟨h, hh⟩).rhs = .gate g) ∨
        ((c.get ⟨h, hh⟩).lhs = .gate g ∧ (c.get ⟨h, hh⟩).rhs = .inp m) := by
      rcases hhm with hl | hr <;> rcases hread with hl' | hr'
      · rw [hl] at hl'; cases hl'
      · exact Or.inl ⟨hl, hr'⟩
      · exact Or.inr ⟨hl', hr⟩
      · rw [hr] at hr'; cases hr'
    obtain ⟨vh, ch⟩ := fixed_reader_const hmin.wf bb hh hpair cc cg
    have hgh : g < h := L4ParityReadOnce.lt_of_gateReads_gate c hmin.wf hh (by
      rcases hread with hl | hr
      · exact Or.inl (by rw [getD_eq_get_of_lt c h hh]; exact hl)
      · exact Or.inr (by rw [getD_eq_get_of_lt c h hh]; exact hr))
    obtain ⟨S, hnd, hlen, hS⟩ := two_blocked_four_degen (by omega) hmin bb hg hh hgh
      (refsInpB_of_get hg hgm) (refsInpB_of_get hh hhm) cc vh cg ch
    exact fix_degen_witness hm hmin.wf hmin.computes bb S hnd hS
      (by rw [hlen]; exact fixThr_le_four _ _ _)
  · -- `h` is disjoint from the cone of `g`.
    have hnotR : h ∉ gateReaders c g := by
      intro hmem
      obtain ⟨hq, hr⟩ := mem_gateReaders hmem
      exact hread hr
    have hgin : g ∈ inpReaders c m :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hg, refsInpB_of_get hg hgm⟩
    have hhin : h ∈ inpReaders c m :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hh, refsInpB_of_get hh hhm⟩
    apply blocked_union_witness hm hmin.wf hmin.computes g hg a b cc bb hfn hbb
      (h :: g :: gateReaders c g)
    · refine List.nodup_cons.mpr ⟨?_, cone_nodup hmin.wf g⟩
      intro hmem
      rcases List.mem_cons.mp hmem with he | hmem
      · exact hhg he
      · exact hnotR hmem
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inl hhin
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inl hgin
      · exact Or.inr hq
    · simp only [List.length_cons, gateReaders_length]
      have := fixThr_le_four (m + 1) r bb
      omega

/-- Unless the menu fires, an AND reader of an input read twice has exactly
one reader. -/
theorem and_reader_private {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c)
    (hno : ¬ MenuWitness (m + 1) r c)
    (hinput : 2 ≤ inpOutDeg c m)
    (g : Nat) (hg : g < c.length) (a b cc : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hgm : (c.get ⟨g, hg⟩).lhs = .inp m ∨ (c.get ⟨g, hg⟩).rhs = .inp m) :
    gateOutDeg c g = 1 := by
  obtain ⟨bb, hbb⟩ : ∃ bb : Bool, ((c.get ⟨g, hg⟩).lhs = .inp m ∧ bb = a) ∨
      ((c.get ⟨g, hg⟩).rhs = .inp m ∧ bb = b) := by
    rcases hgm with hl | hr
    · exact ⟨a, Or.inl ⟨hl, rfl⟩⟩
    · exact ⟨b, Or.inr ⟨hr, rfl⟩⟩
  have hlast : g + 1 ≠ c.length := by
    intro he
    exact blocked_output_false (by omega) hmin.wf hmin.computes g hg he a b cc hfn bb hbb
  have hpos := gates_live_of_lengthMinimal hmin g (by omega)
  have hlt : gateOutDeg c g < 2 := by
    apply Nat.lt_of_not_ge
    intro h
    exact hno (and_reader_branch_witness hm hmin hinput g hg a b cc bb hfn hbb h)
  omega

/-- Transport of `and_reader_private` to any input. -/
theorem and_reader_private_at {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c)
    (hno : ¬ MenuWitness (m + 1) r c) (i : Nat) (hi : i < m + 1)
    (hinput : 2 ≤ inpOutDeg c i)
    (g : Nat) (hg : g < c.length) (a b cc : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hgi : (c.get ⟨g, hg⟩).lhs = .inp i ∨ (c.get ⟨g, hg⟩).rhs = .inp i) :
    gateOutDeg c g = 1 := by
  let d := relabel (swapIdx i m) c
  have dwf : WFFrom 0 d := WFFrom_relabel _ 0 c hmin.wf
  have dcomp : ∀ x, circuitOutput d x = MOD 3 r (m + 1) x :=
    computes_swap r (m + 1) i m hi (by omega) c hmin.computes
  have dmin : LengthMinimalFor (MOD 3 r (m + 1)) d :=
    lengthMinimalFor_of_same_length hmin dwf dcomp (relabel_length _ _)
  have dg : g < d.length := by simpa [d] using hg
  have dget : d.get ⟨g, dg⟩ = relabelGate (swapIdx i m) (c.get ⟨g, hg⟩) := by
    simp [d, relabel, List.getElem_map]
  have him : swapIdx i m i = m := (swapIdx_eq_right i m i).mpr rfl
  have dgm : (d.get ⟨g, dg⟩).lhs = .inp m ∨ (d.get ⟨g, dg⟩).rhs = .inp m := by
    rw [dget]
    rcases hgi with hl | hr
    · apply Or.inl
      change relabelWire (swapIdx i m) (c.get ⟨g, hg⟩).lhs = .inp m
      rw [hl]; exact congrArg Wire.inp him
    · apply Or.inr
      change relabelWire (swapIdx i m) (c.get ⟨g, hg⟩).rhs = .inp m
      rw [hr]; exact congrArg Wire.inp him
  have hdeg : gateOutDeg d g = gateOutDeg c g := by
    rw [← gateReaders_length, ← gateReaders_length]
    exact congrArg List.length (gateReaders_map c g (relabelGate (swapIdx i m))
      (fun gd => refsGateB_relabelGate _ gd g))
  rw [← hdeg]
  exact and_reader_private hm dmin (fun h => hno (witness_of_swap h))
    (by simpa [d, inpOutDeg_swap] using hinput) g dg a b cc (by rw [dget]; exact hfn) dgm

/-- A gate both of whose operands are the same input is degenerate. -/
theorem degen_of_same_input {c : Circuit} (hwf : WFFrom 0 c) {p : Nat} (hp : p < c.length)
    {i : Nat} (hl : (c.get ⟨p, hp⟩).lhs = .inp i) (hr : (c.get ⟨p, hp⟩).rhs = .inp i) :
    DegenAllX c p := by
  have hval : ∀ x, (runCircuitAux x [] c).getD p false =
      evalGate (c.get ⟨p, hp⟩).fn (x i) (x i) := by
    intro x
    rw [runCircuitAux_getD_self x c hwf p hp, hl, hr]
    rfl
  rcases evalGate_diagonal (c.get ⟨p, hp⟩).fn with ⟨bv, hb⟩ | ⟨s, hs⟩
  · exact Or.inl ⟨bv, fun x => by rw [hval x, hb]⟩
  · refine Or.inr ⟨.inp i, s, (fun k hk => Wire.noConfusion hk), (fun he => Wire.noConfusion he),
      fun x => ?_⟩
    rw [hval x, hs]
    rfl

/-- The operands of a gate are the two inputs `a` and `b`, in some order. -/
def ReadsPair (gd : GateDef) (a b : Nat) : Prop :=
  (gd.lhs = .inp a ∧ gd.rhs = .inp b) ∨ (gd.lhs = .inp b ∧ gd.rhs = .inp a)

theorem ReadsPair.symm {gd : GateDef} {a b : Nat} (h : ReadsPair gd a b) : ReadsPair gd b a := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem ReadsPair.relabel {gd : GateDef} {a b : Nat} (σ : Nat → Nat) (h : ReadsPair gd a b) :
    ReadsPair (relabelGate σ gd) (σ a) (σ b) := by
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · refine Or.inl ⟨?_, ?_⟩
    · show relabelWire σ gd.lhs = _; rw [hl]; rfl
    · show relabelWire σ gd.rhs = _; rw [hr]; rfl
  · refine Or.inr ⟨?_, ?_⟩
    · show relabelWire σ gd.lhs = _; rw [hl]; rfl
    · show relabelWire σ gd.rhs = _; rw [hr]; rfl

theorem ReadsPair.reads_left {gd : GateDef} {a b : Nat} (h : ReadsPair gd a b) :
    gd.lhs = .inp a ∨ gd.rhs = .inp a := by
  rcases h with ⟨hl, _⟩ | ⟨_, hr⟩
  · exact Or.inl hl
  · exact Or.inr hr

theorem ReadsPair.no_gate {gd : GateDef} {a b : Nat} (h : ReadsPair gd a b) (g : Nat) :
    refsGateB gd g = false := by
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> simp [refsGateB, hl, hr]

/-- **Two readers of the last pair.** If gates `g ≠ h` both read exactly
inputs `k, k+1`, and `g` collapses to a constant on the diagonal, the
merge `x_{k+1} := x_k` makes `g` constant, its reader degenerate and `h`
a function of `x_k`: three deletions. -/
theorem pair_two_readers_witness {r k : Nat} {c : Circuit} (hk : 2 ≤ k)
    (hmin : LengthMinimalFor (MOD 3 r (k + 2)) c)
    {g h : Nat} (hg : g < c.length) (hh : h < c.length) (hgh : g ≠ h)
    (hpg : ReadsPair (c.get ⟨g, hg⟩) k (k + 1)) (hph : ReadsPair (c.get ⟨h, hh⟩) k (k + 1))
    (bv : Bool) (hcol : ∀ v, evalGate (c.get ⟨g, hg⟩).fn v v = bv) :
    MenuWitness (k + 2) r c := by
  have hwf := hmin.wf
  have hcomp := hmin.computes
  let c2 := mergeLast (k + 1) c
  have hwf2 : WFFrom 0 c2 := WFFrom_mergeLast _ c hwf
  have hlen2 : c2.length = c.length := by simp [c2]
  have hcomp2 : ∀ x, circuitOutput c2 x = MOD 3 (r + 1) (k + 1) x := by
    intro x
    rw [circuitOutput_mergeLast, hcomp, MOD_mergeLast]
  have hσk : mergeMap (k + 1) k = k := by simp [mergeMap]
  have hσk1 : mergeMap (k + 1) (k + 1) = k := by simp [mergeMap]
  have get2 (p : Nat) (hp : p < c.length) : c2.get ⟨p, by omega⟩ =
      negGate k (relabelGate (mergeMap (k + 1)) (c.get ⟨p, hp⟩)) := by
    simp [c2, mergeLast, negateInput, relabel, List.getElem_map]
  have hg2 : g < c2.length := by omega
  have hh2 : h < c2.length := by omega
  have hconst : ∀ x, (runCircuitAux x [] c2).getD g false = bv := by
    intro x
    rw [runCircuitAux_getD_self x _ hwf2 g hg2, get2 g hg]
    rcases hpg with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
    · simp only [negGate, relabelGate, hl, hr, relabelWire, hσk, hσk1, negBit,
        decide_true, KnuthMenu.evalGate_negFn, getWire]
      exact hcol _
  have hdegH : DegenAllX c2 h := by
    have hp2 := hph.relabel (mergeMap (k + 1))
    rw [hσk, hσk1] at hp2
    have hl2 : (c2.get ⟨h, hh2⟩).lhs = .inp k := by
      rw [get2 h hh]
      rcases hp2 with ⟨hl, _⟩ | ⟨hl, _⟩ <;> exact hl
    have hr2 : (c2.get ⟨h, hh2⟩).rhs = .inp k := by
      rw [get2 h hh]
      rcases hp2 with ⟨_, hr⟩ | ⟨_, hr⟩ <;> exact hr
    exact degen_of_same_input hwf2 hh2 hl2 hr2
  have hglast : g + 1 < c.length := by
    apply Nat.lt_of_le_of_ne (by omega)
    intro he
    obtain ⟨x, hx⟩ := MOD3_not_const (r + 1) (k + 1) (by omega) bv
    apply hx
    rw [← hcomp2 x, output_eq_getD_last c2 x (by omega), hlen2,
      show c.length - 1 = g by omega]
    exact hconst x
  have hread : gateReaders c2 g = gateReaders c g := by
    simp only [c2, mergeLast, negateInput, relabel, List.map_map]
    exact gateReaders_map c g _ (fun gd => by
      simp only [Function.comp, refsGateB_negGate, refsGateB_relabelGate])
  have hpos := gates_live_of_lengthMinimal hmin g hglast
  have hhR : h ∉ gateReaders c2 g := by
    rw [hread]
    intro hmem
    have := (List.mem_filter.mp hmem).2
    rw [getD_eq_get_of_lt c h hh, hph.no_gate g] at this
    contradiction
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ :=
    CircuitShortenMany.shorten_many (MOD3_not_const _ (k + 1) (by omega))
      (MOD3_not_proj _ (k + 1) (by omega)) c2.length c2 (h :: g :: gateReaders c2 g) hwf2
      hcomp2
      (List.nodup_cons.mpr ⟨fun hmem => by
        rcases List.mem_cons.mp hmem with he | hmem
        · exact hgh he.symm
        · exact hhR hmem, cone_nodup hwf2 g⟩)
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hh2, hh2, hdegH⟩
        · obtain ⟨hql, hdg⟩ := cone_degen hwf2 g hg2 bv hconst q hq
          exact ⟨hql, hql, hdg⟩)
  rw [List.length_cons, List.length_cons, hread, gateReaders_length] at hdlen
  exact menu_merge hk hcomp d hdwf (fun x => by rw [hdcomp, hcomp2]) (by omega)

/-- Unless the menu fires, no two gates read the same pair of the last two
inputs. -/
theorem pair_readers_false_last {r k : Nat} {c : Circuit} (hk : 2 ≤ k)
    (hmin : LengthMinimalFor (MOD 3 r (k + 2)) c)
    (hno : ¬ MenuWitness (k + 2) r c)
    {g h : Nat} (hg : g < c.length) (hh : h < c.length) (hgh : g ≠ h)
    (hpg : ReadsPair (c.get ⟨g, hg⟩) k (k + 1)) (hph : ReadsPair (c.get ⟨h, hh⟩) k (k + 1)) :
    False := by
  have hx := reader_pair_has_xor (m := k + 1) (by omega) hmin hno k (by omega) hg hh hgh
    hpg.reads_left hph.reads_left
  rcases hx with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact hno (pair_two_readers_witness hk hmin hg hh hgh hpg hph a
      (fun v => by rw [ha]; cases a <;> cases v <;> rfl))
  · exact hno (pair_two_readers_witness hk hmin hh hg (Ne.symm hgh) hph hpg a
      (fun v => by rw [ha]; cases a <;> cases v <;> rfl))

theorem relabel_get (σ : Nat → Nat) (c : Circuit) {p : Nat} (hp : p < c.length) :
    (relabel σ c).get ⟨p, by simpa using hp⟩ = relabelGate σ (c.get ⟨p, hp⟩) := by
  simp [relabel, List.getElem_map]

theorem relabelGate_comp (σ τ : Nat → Nat) (gd : GateDef) :
    relabelGate τ (relabelGate σ gd) = relabelGate (fun t => τ (σ t)) gd := by
  have hw : ∀ w : Wire, relabelWire τ (relabelWire σ w) = relabelWire (fun t => τ (σ t)) w := by
    intro w; cases w <;> rfl
  simp only [relabelGate, hw]

/-- **Any pair of inputs moves onto the last two positions.** Two
transpositions give a length-minimal circuit of the same length whose
gates are the relabelled gates, and whose menu witnesses transfer back. -/
theorem exists_pair_last {r k : Nat} {c : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r (k + 2)) c)
    {i j : Nat} (hi : i < k + 2) (hj : j < k + 2) (hij : i ≠ j) :
    ∃ (σ : Nat → Nat) (d : Circuit), LengthMinimalFor (MOD 3 r (k + 2)) d ∧
      d.length = c.length ∧ (MenuWitness (k + 2) r d → MenuWitness (k + 2) r c) ∧
      σ i = k ∧ σ j = k + 1 ∧
      ∀ p (hp : p < c.length) (hp' : p < d.length),
        d.get ⟨p, hp'⟩ = relabelGate σ (c.get ⟨p, hp⟩) := by
  let σ1 := swapIdx j (k + 1)
  let i1 := σ1 i
  let σ2 := swapIdx i1 k
  have hσ1j : σ1 j = k + 1 := (swapIdx_eq_right j (k + 1) j).mpr rfl
  have hi1 : i1 ≠ k + 1 := fun he => hij ((swapIdx_eq_right j (k + 1) i).mp he)
  have hi1lt : i1 < k + 2 := swapIdx_lt_of_lt hj (by omega) hi
  have hσ2i : σ2 i1 = k := (swapIdx_eq_right i1 k i1).mpr rfl
  have hσ2k : σ2 (k + 1) = k + 1 := by
    simp only [σ2, swapIdx]
    rw [ite_eq_right (Ne.symm hi1), ite_eq_right (by omega)]
  let d1 := relabel σ1 c
  have d1wf : WFFrom 0 d1 := WFFrom_relabel _ 0 c hmin.wf
  have d1comp : ∀ x, circuitOutput d1 x = MOD 3 r (k + 2) x :=
    computes_swap r (k + 2) j (k + 1) hj (by omega) c hmin.computes
  have d1min : LengthMinimalFor (MOD 3 r (k + 2)) d1 :=
    lengthMinimalFor_of_same_length hmin d1wf d1comp (relabel_length _ _)
  let d2 := relabel σ2 d1
  have d2wf : WFFrom 0 d2 := WFFrom_relabel _ 0 d1 d1wf
  have d2comp : ∀ x, circuitOutput d2 x = MOD 3 r (k + 2) x :=
    computes_swap r (k + 2) i1 k hi1lt (by omega) d1 d1comp
  refine ⟨fun t => σ2 (σ1 t), d2,
    lengthMinimalFor_of_same_length d1min d2wf d2comp (relabel_length _ _),
    by simp [d2, d1], fun hw => witness_of_swap (witness_of_swap hw), hσ2i, ?_, ?_⟩
  · show σ2 (σ1 j) = k + 1
    rw [hσ1j, hσ2k]
  · intro p hp hp'
    have e2 : d2.get ⟨p, hp'⟩ = relabelGate σ2 (d1.get ⟨p, by simpa [d1] using hp⟩) :=
      relabel_get σ2 d1 _
    rw [e2, relabel_get σ1 c hp, relabelGate_comp]

/-- **No two gates read the same pair of inputs**, unless the menu fires. -/
theorem pair_readers_false {r k : Nat} {c : Circuit} (hk : 2 ≤ k)
    (hmin : LengthMinimalFor (MOD 3 r (k + 2)) c)
    (hno : ¬ MenuWitness (k + 2) r c)
    {i j : Nat} (hi : i < k + 2) (hj : j < k + 2) (hij : i ≠ j)
    {g h : Nat} (hg : g < c.length) (hh : h < c.length) (hgh : g ≠ h)
    (hpg : ReadsPair (c.get ⟨g, hg⟩) i j) (hph : ReadsPair (c.get ⟨h, hh⟩) i j) : False := by
  obtain ⟨σ, d, dmin, dlen, dback, hσi, hσj, dget⟩ := exists_pair_last hmin hi hj hij
  have move (p : Nat) (hp : p < c.length) (hpp : ReadsPair (c.get ⟨p, hp⟩) i j) :
      ReadsPair (d.get ⟨p, by omega⟩) k (k + 1) := by
    rw [dget p hp]
    have := hpp.relabel σ
    rwa [hσi, hσj] at this
  exact pair_readers_false_last hk dmin (fun hw => hno (dback hw))
    (show g < d.length by omega) (show h < d.length by omega) hgh
    (move g hg hpg) (move h hh hph)

/-- In any circuit, an AND gate reading a constant gate at its blocking
value is constant. -/
theorem and_blocked_by_const {c : Circuit} (hwf : WFFrom 0 c) {g t : Nat} (ht : t < c.length)
    (a b cc vg : Bool) (hfn : (c.get ⟨t, ht⟩).fn = .andLike a b cc)
    (hbb : ((c.get ⟨t, ht⟩).lhs = .gate g ∧ vg = a) ∨
      ((c.get ⟨t, ht⟩).rhs = .gate g ∧ vg = b))
    (cg : ∀ x, (runCircuitAux x [] c).getD g false = vg) :
    ∀ x, (runCircuitAux x [] c).getD t false = cc := by
  intro x
  rw [runCircuitAux_getD_self x c hwf t ht, hfn]
  rcases hbb with ⟨hl, rfl⟩ | ⟨hr, rfl⟩
  · rw [hl]
    show evalGate _ ((runCircuitAux x [] c).getD g false) _ = _
    rw [cg]
    simp [evalGate]
  · rw [hr]
    show evalGate _ _ ((runCircuitAux x [] c).getD g false) = _
    rw [cg]
    simp [evalGate]

theorem reads_gate_of_refs {c : Circuit} {u t : Nat} (hu : u < c.length)
    (h : refsGateB (c.getD u GATE_DEFAULT) t = true) :
    (c.get ⟨u, hu⟩).lhs = .gate t ∨ (c.get ⟨u, hu⟩).rhs = .gate t := by
  rw [getD_eq_get_of_lt c u hu] at h
  simpa [refsGateB] using h

theorem lt_of_reads_gate {c : Circuit} (hwf : WFFrom 0 c) {u t : Nat} (hu : u < c.length)
    (h : (c.get ⟨u, hu⟩).lhs = .gate t ∨ (c.get ⟨u, hu⟩).rhs = .gate t) : t < u :=
  L4ParityReadOnce.lt_of_gateReads_gate c hwf hu (by
    rcases h with hl | hr
    · exact Or.inl (by rw [getD_eq_get_of_lt c u hu]; exact hl)
    · exact Or.inr (by rw [getD_eq_get_of_lt c u hu]; exact hr))

theorem fix_reads_gate {m : Nat} {c : Circuit} (bb : Bool) {u t : Nat} (hu : u < c.length)
    (h : (c.get ⟨u, hu⟩).lhs = .gate t ∨ (c.get ⟨u, hu⟩).rhs = .gate t) :
    ((fixInput m bb c).get ⟨u, by rw [fixInput_length]; exact hu⟩).lhs = .gate t ∨
      ((fixInput m bb c).get ⟨u, by rw [fixInput_length]; exact hu⟩).rhs = .gate t := by
  rw [fixInput_get bb hu]
  rcases h with hl | hr
  · exact Or.inl (by show fixInputWire m bb _ = _; rw [hl]; rfl)
  · exact Or.inr (by show fixInputWire m bb _ = _; rw [hr]; rfl)

/-- **Cascade.** A private blocked AND reader of an input read twice, whose
reader is an AND blocked by the constant, gives four deletions. -/
theorem blocked_cascade_witness {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c)
    (hinput : 2 ≤ inpOutDeg c m)
    (g : Nat) (hg : g < c.length) (a b cc bb : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hbb : ((c.get ⟨g, hg⟩).lhs = .inp m ∧ bb = a) ∨
      ((c.get ⟨g, hg⟩).rhs = .inp m ∧ bb = b))
    (t : Nat) (ht : t < c.length) (a' b' cc' : Bool)
    (hfnt : (c.get ⟨t, ht⟩).fn = .andLike a' b' cc')
    (hbt : ((c.get ⟨t, ht⟩).lhs = .gate g ∧ cc = a') ∨
      ((c.get ⟨t, ht⟩).rhs = .gate g ∧ cc = b')) : MenuWitness (m + 1) r c := by
  by_cases hbranch : 2 ≤ gateOutDeg c g
  · exact and_reader_branch_witness hm hmin hinput g hg a b cc bb hfn hbb hbranch
  have hwf := hmin.wf
  have hgm : (c.get ⟨g, hg⟩).lhs = .inp m ∨ (c.get ⟨g, hg⟩).rhs = .inp m := by
    rcases hbb with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have htg : (c.get ⟨t, ht⟩).lhs = .gate g ∨ (c.get ⟨t, ht⟩).rhs = .gate g := by
    rcases hbt with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have htgB : refsGateB (c.getD t GATE_DEFAULT) g = true := by
    rw [getD_eq_get_of_lt c t ht]
    simpa only [refsGateB, Bool.or_eq_true, beq_iff_eq] using htg
  have hgt : g < t := lt_of_reads_gate hwf ht htg
  have hdeg1 : gateOutDeg c g = 1 := by
    have : t ∈ gateReaders c g := List.mem_filter.mpr ⟨List.mem_range.mpr ht, htgB⟩
    have := List.length_pos_of_mem this
    rw [gateReaders_length] at this
    omega
  let d := fixInput m bb c
  have dwf : WFFrom 0 d := WFFrom_fixInput 0 m bb c hwf
  have dlen : d.length = c.length := fixInput_length _ _ _
  have cg := blocked_const hwf g hg a b cc hfn
    (by rcases hgm with h | h; exact Or.inl ⟨h, trivial⟩; exact Or.inr h) bb hbb
  have ct : ∀ x, (runCircuitAux x [] d).getD t false = cc' := by
    have dt : t < d.length := by omega
    have hfd : (d.get ⟨t, dt⟩).fn = .andLike a' b' cc' := by
      rw [fixInput_get bb ht]; exact hfnt
    apply and_blocked_by_const dwf dt a' b' cc' cc hfd _ cg
    rw [fixInput_get bb ht]
    rcases hbt with ⟨hl, he⟩ | ⟨hr, he⟩
    · exact Or.inl ⟨by show fixInputWire m bb _ = _; rw [hl]; rfl, he⟩
    · exact Or.inr ⟨by show fixInputWire m bb _ = _; rw [hr]; rfl, he⟩
  have htint := constant_not_last (by omega) hmin.computes bb ht cc' ct
  obtain ⟨u, hu, hut⟩ := exists_reader_of_pos (gates_live_of_lengthMinimal hmin t htint)
  have hut' := reads_gate_of_refs hu hut
  have htu : t < u := lt_of_reads_gate hwf hu hut'
  obtain ⟨h, hh, hhg, hhm⟩ := KnuthInputAND.other_input_reader (p := g) hinput
  have hti := private_reader_no_shared_input hmin ht hdeg1 htgB (refsInpB_of_get hg hgm)
  have hht : h ≠ t := by
    intro he
    subst he
    rw [refsInpB_of_get hh hhm] at hti
    contradiction
  have degG : DegenAllX d g := Or.inl ⟨cc, cg⟩
  have degT : DegenAllX d t := Or.inl ⟨cc', ct⟩
  have fin (S : List Nat) (hnd : S.Nodup) (hlen : S.length = 4)
      (hS : ∀ q ∈ S, q < c.length ∧ DegenAllX d q) : MenuWitness (m + 1) r c :=
    fix_degen_witness hm hwf hmin.computes bb S hnd hS
      (by rw [hlen]; exact fixThr_le_four _ _ _)
  by_cases hread : (c.get ⟨h, hh⟩).lhs = .gate t ∨ (c.get ⟨h, hh⟩).rhs = .gate t
  · have hpair : ((c.get ⟨h, hh⟩).lhs = .inp m ∧ (c.get ⟨h, hh⟩).rhs = .gate t) ∨
        ((c.get ⟨h, hh⟩).lhs = .gate t ∧ (c.get ⟨h, hh⟩).rhs = .inp m) := by
      rcases hhm with hl | hr <;> rcases hread with hl' | hr'
      · rw [hl] at hl'; cases hl'
      · exact Or.inl ⟨hl, hr'⟩
      · exact Or.inr ⟨hl', hr⟩
      · rw [hr] at hr'; cases hr'
    obtain ⟨vh, ch⟩ := fixed_reader_const hwf bb hh hpair cc' ct
    have hth : t < h := lt_of_reads_gate hwf hh hread
    have hhint := constant_not_last (by omega) hmin.computes bb hh vh ch
    obtain ⟨v, hv, hvh⟩ := exists_reader_of_pos (gates_live_of_lengthMinimal hmin h hhint)
    have hvh' := reads_gate_of_refs hv hvh
    have hhv : h < v := lt_of_reads_gate hwf hv hvh'
    refine fin [g, t, h, v] (by simp; omega) rfl ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨hg, degG⟩
    · exact ⟨ht, degT⟩
    · exact ⟨hh, Or.inl ⟨vh, ch⟩⟩
    · exact ⟨hv, cascade_degenAllX d dwf h vh ch q (by omega) (fix_reads_gate bb hv hvh')⟩
  · have huh : u ≠ h := by
      intro he
      subst he
      exact hread hut'
    refine fin [g, t, u, h] (by simp; omega) rfl ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨hg, degG⟩
    · exact ⟨ht, degT⟩
    · exact ⟨hu, cascade_degenAllX d dwf t cc' ct q (by omega) (fix_reads_gate bb hu hut')⟩
    · exact ⟨hh, fixInput_degenAllX m bb c hwf q hh hhm⟩

/-- **Merge with a blocked reader.** A gate reading the last pair that
collapses to a constant on the diagonal, read by an AND blocked by that
constant, gives three deletions under the merge. -/
theorem pair_blocked_reader_witness {r k : Nat} {c : Circuit} (hk : 2 ≤ k)
    (hmin : LengthMinimalFor (MOD 3 r (k + 2)) c)
    {g : Nat} (hg : g < c.length) (hpg : ReadsPair (c.get ⟨g, hg⟩) k (k + 1))
    (bv : Bool) (hcol : ∀ v, evalGate (c.get ⟨g, hg⟩).fn v v = bv)
    (t : Nat) (ht : t < c.length) (a b cc : Bool)
    (hfnt : (c.get ⟨t, ht⟩).fn = .andLike a b cc)
    (hbt : ((c.get ⟨t, ht⟩).lhs = .gate g ∧ bv = a) ∨
      ((c.get ⟨t, ht⟩).rhs = .gate g ∧ bv = b)) : MenuWitness (k + 2) r c := by
  have hwf := hmin.wf
  have hcomp := hmin.computes
  let c2 := mergeLast (k + 1) c
  have hwf2 : WFFrom 0 c2 := WFFrom_mergeLast _ c hwf
  have hlen2 : c2.length = c.length := by simp [c2]
  have hcomp2 : ∀ x, circuitOutput c2 x = MOD 3 (r + 1) (k + 1) x := by
    intro x
    rw [circuitOutput_mergeLast, hcomp, MOD_mergeLast]
  have hσk : mergeMap (k + 1) k = k := by simp [mergeMap]
  have hσk1 : mergeMap (k + 1) (k + 1) = k := by simp [mergeMap]
  have get2 (p : Nat) (hp : p < c.length) : c2.get ⟨p, by omega⟩ =
      negGate k (relabelGate (mergeMap (k + 1)) (c.get ⟨p, hp⟩)) := by
    simp [c2, mergeLast, negateInput, relabel, List.getElem_map]
  have hg2 : g < c2.length := by omega
  have ht2 : t < c2.length := by omega
  have hconst : ∀ x, (runCircuitAux x [] c2).getD g false = bv := by
    intro x
    rw [runCircuitAux_getD_self x _ hwf2 g hg2, get2 g hg]
    rcases hpg with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
    · simp only [negGate, relabelGate, hl, hr, relabelWire, hσk, hσk1, negBit,
        decide_true, KnuthMenu.evalGate_negFn, getWire]
      exact hcol _
  have htconst : ∀ x, (runCircuitAux x [] c2).getD t false = cc := by
    intro x
    rw [runCircuitAux_getD_self x _ hwf2 t ht2, get2 t ht]
    rcases hbt with ⟨hl, rfl⟩ | ⟨hr, rfl⟩
    · simp only [negGate, relabelGate, hl, relabelWire, negBit, KnuthMenu.evalGate_negFn,
        hfnt, getWire]
      rw [hconst x]
      simp [evalGate]
    · simp only [negGate, relabelGate, hr, relabelWire, negBit, KnuthMenu.evalGate_negFn,
        hfnt, getWire]
      rw [hconst x]
      simp [evalGate]
  have htlast : t + 1 < c.length := by
    apply Nat.lt_of_le_of_ne (by omega)
    intro he
    obtain ⟨x, hx⟩ := MOD3_not_const (r + 1) (k + 1) (by omega) cc
    apply hx
    rw [← hcomp2 x, output_eq_getD_last c2 x (by omega), hlen2,
      show c.length - 1 = t by omega]
    exact htconst x
  have hread : gateReaders c2 t = gateReaders c t := by
    simp only [c2, mergeLast, negateInput, relabel, List.map_map]
    exact gateReaders_map c t _ (fun gd => by
      simp only [Function.comp, refsGateB_negGate, refsGateB_relabelGate])
  have hpos := gates_live_of_lengthMinimal hmin t htlast
  have htg : (c.get ⟨t, ht⟩).lhs = .gate g ∨ (c.get ⟨t, ht⟩).rhs = .gate g := by
    rcases hbt with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hgt : g < t := lt_of_reads_gate hwf ht htg
  have hgR : g ∉ t :: gateReaders c2 t := by
    intro hmem
    rcases List.mem_cons.mp hmem with he | hmem
    · omega
    · rw [hread] at hmem
      obtain ⟨hq, hr⟩ := mem_gateReaders hmem
      have := lt_of_reads_gate hwf hq hr
      omega
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ :=
    CircuitShortenMany.shorten_many (MOD3_not_const _ (k + 1) (by omega))
      (MOD3_not_proj _ (k + 1) (by omega)) c2.length c2 (g :: t :: gateReaders c2 t) hwf2
      hcomp2 (List.nodup_cons.mpr ⟨hgR, cone_nodup hwf2 t⟩)
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hg2, hg2, Or.inl ⟨bv, hconst⟩⟩
        · obtain ⟨hql, hdg⟩ := cone_degen hwf2 t ht2 cc htconst q hq
          exact ⟨hql, hql, hdg⟩)
  rw [List.length_cons, List.length_cons, hread, gateReaders_length] at hdlen
  exact menu_merge hk hcomp d hdwf (fun x => by rw [hdcomp, hcomp2]) (by omega)

/-- Unless the menu fires, the reader of an XOR of two inputs is not an AND
blocked by the XOR's value on the diagonal. -/
theorem input_xor_reader_not_blocked {r k : Nat} {c : Circuit} (hk : 2 ≤ k)
    (hmin : LengthMinimalFor (MOD 3 r (k + 2)) c)
    (hno : ¬ MenuWitness (k + 2) r c)
    {i j : Nat} (hi : i < k + 2) (hj : j < k + 2) (hij : i ≠ j)
    {g : Nat} (hg : g < c.length) (s : Bool) (hfn : (c.get ⟨g, hg⟩).fn = .xorLike s)
    (hpg : ReadsPair (c.get ⟨g, hg⟩) i j)
    (t : Nat) (ht : t < c.length) (a b cc : Bool)
    (hfnt : (c.get ⟨t, ht⟩).fn = .andLike a b cc)
    (hbt : ((c.get ⟨t, ht⟩).lhs = .gate g ∧ s = a) ∨
      ((c.get ⟨t, ht⟩).rhs = .gate g ∧ s = b)) : False := by
  obtain ⟨σ, d, dmin, dlen, dback, hσi, hσj, dget⟩ := exists_pair_last hmin hi hj hij
  have dg : g < d.length := by omega
  have dt : t < d.length := by omega
  have hpd : ReadsPair (d.get ⟨g, dg⟩) k (k + 1) := by
    rw [dget g hg]
    have := hpg.relabel σ
    rwa [hσi, hσj] at this
  have hfd : (d.get ⟨g, dg⟩).fn = .xorLike s := by rw [dget g hg]; exact hfn
  apply hno (dback (pair_blocked_reader_witness hk dmin dg hpd s
    (fun v => by rw [hfd]; cases s <;> cases v <;> rfl) t dt a b cc
    (by rw [dget t ht]; exact hfnt) ?_))
  rw [dget t ht]
  rcases hbt with ⟨hl, he⟩ | ⟨hr, he⟩
  · exact Or.inl ⟨by show relabelWire σ _ = _; rw [hl]; rfl, he⟩
  · exact Or.inr ⟨by show relabelWire σ _ = _; rw [hr]; rfl, he⟩

/-- Any input moves onto the last position by one transposition. -/
theorem exists_input_last {r m : Nat} {c : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c) {i : Nat} (hi : i < m + 1) :
    ∃ (σ : Nat → Nat) (d : Circuit), LengthMinimalFor (MOD 3 r (m + 1)) d ∧
      d.length = c.length ∧ (MenuWitness (m + 1) r d → MenuWitness (m + 1) r c) ∧
      σ i = m ∧ inpOutDeg d m = inpOutDeg c i ∧
      ∀ p (hp : p < c.length) (hp' : p < d.length),
        d.get ⟨p, hp'⟩ = relabelGate σ (c.get ⟨p, hp⟩) := by
  have dwf : WFFrom 0 (relabel (swapIdx i m) c) := WFFrom_relabel _ 0 c hmin.wf
  have dcomp : ∀ x, circuitOutput (relabel (swapIdx i m) c) x = MOD 3 r (m + 1) x :=
    computes_swap r (m + 1) i m hi (by omega) c hmin.computes
  exact ⟨swapIdx i m, relabel (swapIdx i m) c,
    lengthMinimalFor_of_same_length hmin dwf dcomp (relabel_length _ _),
    relabel_length _ _, witness_of_swap, (swapIdx_eq_right i m i).mpr rfl,
    inpOutDeg_swap i m c, fun p hp _ => relabel_get _ c hp⟩

theorem relabel_reads_inp {gd : GateDef} {σ : Nat → Nat} {i m : Nat} (hσ : σ i = m)
    (h : gd.lhs = .inp i ∨ gd.rhs = .inp i) :
    (relabelGate σ gd).lhs = .inp m ∨ (relabelGate σ gd).rhs = .inp m := by
  rcases h with hl | hr
  · exact Or.inl (by show relabelWire σ gd.lhs = _; rw [hl, ← hσ]; rfl)
  · exact Or.inr (by show relabelWire σ gd.rhs = _; rw [hr, ← hσ]; rfl)

theorem relabel_reads_gate {gd : GateDef} (σ : Nat → Nat) {g : Nat}
    (h : gd.lhs = .gate g ∨ gd.rhs = .gate g) :
    (relabelGate σ gd).lhs = .gate g ∨ (relabelGate σ gd).rhs = .gate g := by
  rcases h with hl | hr
  · exact Or.inl (by show relabelWire σ gd.lhs = _; rw [hl]; rfl)
  · exact Or.inr (by show relabelWire σ gd.rhs = _; rw [hr]; rfl)

/-- Transport of `blocked_cascade_witness` to any input. -/
theorem blocked_cascade_witness_at {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c) (i : Nat) (hi : i < m + 1)
    (hinput : 2 ≤ inpOutDeg c i)
    (g : Nat) (hg : g < c.length) (a b cc bb : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hbb : ((c.get ⟨g, hg⟩).lhs = .inp i ∧ bb = a) ∨
      ((c.get ⟨g, hg⟩).rhs = .inp i ∧ bb = b))
    (t : Nat) (ht : t < c.length) (a' b' cc' : Bool)
    (hfnt : (c.get ⟨t, ht⟩).fn = .andLike a' b' cc')
    (hbt : ((c.get ⟨t, ht⟩).lhs = .gate g ∧ cc = a') ∨
      ((c.get ⟨t, ht⟩).rhs = .gate g ∧ cc = b')) : MenuWitness (m + 1) r c := by
  obtain ⟨σ, d, dmin, dlen, dback, hσi, hdeg, dget⟩ := exists_input_last hmin hi
  have dg : g < d.length := by omega
  have dt : t < d.length := by omega
  apply dback
  refine blocked_cascade_witness hm dmin (by rw [hdeg]; exact hinput) g dg a b cc bb
    (by rw [dget g hg]; exact hfn) ?_ t dt a' b' cc' (by rw [dget t ht]; exact hfnt) ?_
  · rw [dget g hg]
    rcases hbb with ⟨hl, he⟩ | ⟨hr, he⟩
    · exact Or.inl ⟨by show relabelWire σ _ = _; rw [hl, ← hσi]; rfl, he⟩
    · exact Or.inr ⟨by show relabelWire σ _ = _; rw [hr, ← hσi]; rfl, he⟩
  · rw [dget t ht]
    rcases hbt with ⟨hl, he⟩ | ⟨hr, he⟩
    · exact Or.inl ⟨by show relabelWire σ _ = _; rw [hl]; rfl, he⟩
    · exact Or.inr ⟨by show relabelWire σ _ = _; rw [hr]; rfl, he⟩

theorem five_no_menu (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {c : Circuit} (hlen : c.length ≤ 9) :
    ¬ MenuWitness 5 r c := by
  have hK : knuthK 5 r = 10 := by simp [knuthK, knuthDelta, hδ]
  exact KnuthFiveLower.no_menu_of_lt (by omega)

/-- In the open nine-gate case every AND reader of a degree-two input is
private. -/
theorem five_and_reader_private (r : Nat) (hδ : (5 + r) % 3 ≠ 0)
    (c : Circuit) (hmin : LengthMinimalFor (MOD 3 r 5) c) (hlen : c.length ≤ 9)
    (i : Nat) (hi : i < 5) (hinput : 2 ≤ inpOutDeg c i)
    (g : Nat) (hg : g < c.length) (a b cc : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hgi : (c.get ⟨g, hg⟩).lhs = .inp i ∨ (c.get ⟨g, hg⟩).rhs = .inp i) :
    gateOutDeg c g = 1 :=
  and_reader_private_at (m := 4) (by omega) hmin (five_no_menu r hδ hlen) i hi hinput
    g hg a b cc hfn hgi

/-- In the open nine-gate case no two gates read the same pair of inputs. -/
theorem five_pair_readers_false (r : Nat) (hδ : (5 + r) % 3 ≠ 0)
    (c : Circuit) (hmin : LengthMinimalFor (MOD 3 r 5) c) (hlen : c.length ≤ 9)
    {i j : Nat} (hi : i < 5) (hj : j < 5) (hij : i ≠ j)
    {g h : Nat} (hg : g < c.length) (hh : h < c.length) (hgh : g ≠ h)
    (hpg : ReadsPair (c.get ⟨g, hg⟩) i j) (hph : ReadsPair (c.get ⟨h, hh⟩) i j) : False :=
  pair_readers_false (k := 3) (by omega) hmin (five_no_menu r hδ hlen) hi hj hij
    hg hh hgh hpg hph

end KnuthMixedReaders
