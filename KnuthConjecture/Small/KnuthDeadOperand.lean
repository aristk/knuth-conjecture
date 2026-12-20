import KnuthConjecture.Small.KnuthConstify

set_option autoImplicit false
namespace KnuthDeadOperand
open KnuthMenu KnuthMenuLemmas KnuthBlockedReaders KnuthDoubleBlocked KnuthMixedReaders
open KnuthConstify
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- Fixation followed by constification: `|P| + |S|` deletions at the
fixation threshold are a menu witness. -/
theorem fix_constify_witness {r m : Nat} {c : Circuit} (hm : 3 ≤ m) (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (m + 1) x) (bb : Bool)
    (P : List Nat) (val : Nat → Bool) (hP : Admissible P val (fixInput m bb c))
    (hPlt : ∀ p ∈ P, p < c.length) (hpos : 0 < c.length)
    (hlast : Keep P val (fixInput m bb c) (c.length - 1))
    (S : List Nat) (hnd : (P ++ S).Nodup)
    (hS : ∀ q ∈ S, q < c.length ∧ DegenAllX (constify P val (fixInput m bb c)) q)
    (hthr : fixThr (m + 1) r bb ≤ P.length + S.length) : MenuWitness (m + 1) r c := by
  have hwf1 := WFFrom_fixInput 0 m bb c hwf
  have hcomp1 : ∀ x, circuitOutput (fixInput m bb c) x = MOD 3 (r + 2 * bn bb) m x := by
    intro x
    rw [circuitOutput_fixInput, hcomp, MOD_fixLast]
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ := shorten_constify (MOD3_not_const _ m (by omega))
    (MOD3_not_proj _ m (by omega)) hwf1 hcomp1 P val hP
    (fun p hp => by rw [fixInput_length]; exact hPlt p hp) (by rw [fixInput_length]; exact hpos)
    (by rw [fixInput_length]; exact hlast) S hnd
    (fun q hq => ⟨by rw [fixInput_length]; exact (hS q hq).1, (hS q hq).2⟩)
  rw [fixInput_length] at hdlen
  exact menu_fix hm bb hcomp d hdwf (fun x => by rw [hdcomp, hcomp1]) (by omega)

/-- A gate reference survives `fixInput` in both directions. -/
theorem reads_gate_of_fix {m : Nat} {c : Circuit} (bb : Bool) {q p : Nat} (hq : q < c.length)
    (h : ((fixInput m bb c).get ⟨q, by rw [fixInput_length]; exact hq⟩).lhs = .gate p ∨
      ((fixInput m bb c).get ⟨q, by rw [fixInput_length]; exact hq⟩).rhs = .gate p) :
    (c.get ⟨q, hq⟩).lhs = .gate p ∨ (c.get ⟨q, hq⟩).rhs = .gate p := by
  rw [fixInput_get bb hq] at h
  have hw : ∀ w : Wire, fixInputWire m bb w = .gate p → w = .gate p := by
    intro w hw
    cases w with
    | inp j =>
        by_cases hj : j = m
        · simp [fixInputWire, hj] at hw
        · simp [fixInputWire, hj] at hw
    | gate k => exact hw
    | const b => exact hw
  rcases h with h | h
  · exact Or.inl (hw _ h)
  · exact Or.inr (hw _ h)

/-- A gate reading the fixed input has a constant operand afterwards. -/
theorem fix_const_operand {m : Nat} {c : Circuit} (bb : Bool) {q : Nat} (hq : q < c.length)
    (h : (c.get ⟨q, hq⟩).lhs = .inp m ∨ (c.get ⟨q, hq⟩).rhs = .inp m) :
    (∃ b, ((fixInput m bb c).get ⟨q, by rw [fixInput_length]; exact hq⟩).lhs = Wire.const b) ∨
      (∃ b, ((fixInput m bb c).get ⟨q, by rw [fixInput_length]; exact hq⟩).rhs =
        Wire.const b) := by
  rw [fixInput_get bb hq]
  rcases h with h | h
  · exact Or.inl ⟨bb, by show fixInputWire m bb _ = _; rw [h]; simp [fixInputWire]⟩
  · exact Or.inr ⟨bb, by show fixInputWire m bb _ = _; rw [h]; simp [fixInputWire]⟩

/-- The data shared by both variants: a private blocked AND `g` on input `m`
with a private operand `ρ`, constified at the blocking fixation. -/
theorem blocked_private_setup {r m : Nat} {c : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c) (hm : 2 ≤ m)
    (g : Nat) (hg : g < c.length) (a b cc bb : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hbb : ((c.get ⟨g, hg⟩).lhs = .inp m ∧ bb = a) ∨
      ((c.get ⟨g, hg⟩).rhs = .inp m ∧ bb = b))
    (ρ : Nat) (hρ : ρ < c.length)
    (hgρ : (c.get ⟨g, hg⟩).lhs = .gate ρ ∨ (c.get ⟨g, hg⟩).rhs = .gate ρ)
    (hρdeg : gateOutDeg c ρ = 1) :
    let val : Nat → Bool := fun q => if q = g then cc else false
    Admissible [g, ρ] val (fixInput m bb c) ∧
      Keep [g, ρ] val (fixInput m bb c) (c.length - 1) ∧ ρ < g ∧ g + 1 < c.length := by
  intro val
  have hwf := hmin.wf
  have hgm : (c.get ⟨g, hg⟩).lhs = .inp m ∨ (c.get ⟨g, hg⟩).rhs = .inp m := by
    rcases hbb with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have cg := blocked_const hwf g hg a b cc hfn
    (by rcases hgm with h | h; exact Or.inl ⟨h, trivial⟩; exact Or.inr h) bb hbb
  have hρg : ρ < g := lt_of_reads_gate hwf hg hgρ
  have hlast : g + 1 ≠ c.length := by
    intro he
    exact blocked_output_false (by omega) hwf hmin.computes g hg he a b cc hfn bb hbb
  refine ⟨?_, Or.inr ?_ |>.elim (fun h => h) (fun h => h), hρg, by omega⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine Or.inl (fun x => ?_)
      rw [cg x]
      simp [val]
    · refine Or.inr (fun q hq hread => ?_)
      have hq' : q < c.length := by simpa using hq
      have hc := reads_gate_of_fix bb hq' hread
      have he : q = g := L4ParityReadOnce.gate_reader_unique_of_outDeg_one c p q g hρdeg hq' hg
        (by
          rcases hc with h | h
          · exact Or.inl (by rw [getD_eq_get_of_lt c q hq']; exact h)
          · exact Or.inr (by rw [getD_eq_get_of_lt c q hq']; exact h))
        (by
          rcases hgρ with h | h
          · exact Or.inl (by rw [getD_eq_get_of_lt c g hg]; exact h)
          · exact Or.inr (by rw [getD_eq_get_of_lt c g hg]; exact h))
      simp [he]
  · apply Or.inl
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- **Cheap variant.** An AND reader blocked at a fixation of threshold at
most three has no private operand. -/
theorem cheap_blocked_private_operand_witness {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c)
    (g : Nat) (hg : g < c.length) (a b cc bb : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hbb : ((c.get ⟨g, hg⟩).lhs = .inp m ∧ bb = a) ∨
      ((c.get ⟨g, hg⟩).rhs = .inp m ∧ bb = b))
    (hthr : fixThr (m + 1) r bb ≤ 3)
    (ρ : Nat) (hρ : ρ < c.length)
    (hgρ : (c.get ⟨g, hg⟩).lhs = .gate ρ ∨ (c.get ⟨g, hg⟩).rhs = .gate ρ)
    (hρdeg : gateOutDeg c ρ = 1) : MenuWitness (m + 1) r c := by
  have hwf := hmin.wf
  by_cases hbranch : 2 ≤ gateOutDeg c g
  · exact blocked_witness hm hwf hmin.computes g hg a b cc hfn bb hbb (by omega)
  obtain ⟨hP, hkeep, hρg, hgint⟩ :=
    blocked_private_setup hmin (by omega) g hg a b cc bb hfn hbb ρ hρ hgρ hρdeg
  obtain ⟨t, ht, htg⟩ := exists_reader_of_pos (gates_live_of_lengthMinimal hmin g hgint)
  have htg' := reads_gate_of_refs ht htg
  have hgt : g < t := lt_of_reads_gate hwf ht htg'
  refine fix_constify_witness hm hwf hmin.computes bb [g, ρ] _ hP ?_ (by omega) hkeep [t]
    ?_ ?_ (by simp; omega)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption
  · simp; omega
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    refine ⟨ht, constify_degen_reader _ (WFFrom_fixInput 0 m bb c hwf)
      (by rw [fixInput_length]; exact hg) (by simp) (by rw [fixInput_length]; exact ht)
      (by simp; omega) (fix_reads_gate bb ht htg')⟩

/-- **Repeated input.** An AND reader of an input read at least twice,
blocked at any fixation, has no private operand: the AND, its reader, the
second input reader and the dead operand give four deletions. -/
theorem blocked_private_operand_witness {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c)
    (hinput : 2 ≤ inpOutDeg c m)
    (g : Nat) (hg : g < c.length) (a b cc bb : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hbb : ((c.get ⟨g, hg⟩).lhs = .inp m ∧ bb = a) ∨
      ((c.get ⟨g, hg⟩).rhs = .inp m ∧ bb = b))
    (ρ : Nat) (hρ : ρ < c.length)
    (hgρ : (c.get ⟨g, hg⟩).lhs = .gate ρ ∨ (c.get ⟨g, hg⟩).rhs = .gate ρ)
    (hρdeg : gateOutDeg c ρ = 1) : MenuWitness (m + 1) r c := by
  have hwf := hmin.wf
  by_cases hbranch : 2 ≤ gateOutDeg c g
  · exact and_reader_branch_witness hm hmin hinput g hg a b cc bb hfn hbb hbranch
  obtain ⟨hP, hkeep, hρg, hgint⟩ :=
    blocked_private_setup hmin (by omega) g hg a b cc bb hfn hbb ρ hρ hgρ hρdeg
  have hgm : (c.get ⟨g, hg⟩).lhs = .inp m ∨ (c.get ⟨g, hg⟩).rhs = .inp m := by
    rcases hbb with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hlive := gates_live_of_lengthMinimal hmin g hgint
  have hgdeg : gateOutDeg c g = 1 := by omega
  obtain ⟨t, ht, htg⟩ := exists_reader_of_pos hlive
  have htg' := reads_gate_of_refs ht htg
  have hgt : g < t := lt_of_reads_gate hwf ht htg'
  obtain ⟨h, hh, hhg, hhm⟩ := KnuthInputAND.other_input_reader (p := g) hinput
  have hht : h ≠ t := by
    intro he
    subst he
    have := private_reader_no_shared_input hmin ht hgdeg htg (refsInpB_of_get hg hgm)
    rw [refsInpB_of_get ht hhm] at this
    contradiction
  have hhρ : h ≠ ρ := by
    intro he
    subst he
    have hgρB : refsGateB (c.getD g GATE_DEFAULT) h = true := by
      rw [getD_eq_get_of_lt c g hg]
      simpa only [refsGateB, Bool.or_eq_true, beq_iff_eq] using hgρ
    have := private_reader_no_shared_input hmin hg hρdeg hgρB (refsInpB_of_get hh hhm)
    rw [refsInpB_of_get hg hgm] at this
    contradiction
  have hwf1 := WFFrom_fixInput 0 m bb c hwf
  refine fix_constify_witness hm hwf hmin.computes bb [g, ρ] _ hP ?_ (by omega) hkeep [t, h]
    ?_ ?_ (by simp; exact fixThr_le_four _ _ _)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption
  · simp; omega
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨ht, constify_degen_reader _ hwf1 (by rw [fixInput_length]; exact hg) (by simp)
        (by rw [fixInput_length]; exact ht) (by simp; omega) (fix_reads_gate bb ht htg')⟩
    · exact ⟨hh, constify_degen_const _ hwf1 (by rw [fixInput_length]; exact hh)
        (by simp; omega) (fix_const_operand bb hh hhm)⟩

/-- **Branching variant.** A blocked AND reader with two readers has no
private operand, whatever the input degree: four deletions. -/
theorem branching_blocked_private_operand_witness {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c)
    (g : Nat) (hg : g < c.length) (a b cc bb : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hbb : ((c.get ⟨g, hg⟩).lhs = .inp m ∧ bb = a) ∨
      ((c.get ⟨g, hg⟩).rhs = .inp m ∧ bb = b))
    (hbranch : 2 ≤ gateOutDeg c g)
    (ρ : Nat) (hρ : ρ < c.length)
    (hgρ : (c.get ⟨g, hg⟩).lhs = .gate ρ ∨ (c.get ⟨g, hg⟩).rhs = .gate ρ)
    (hρdeg : gateOutDeg c ρ = 1) : MenuWitness (m + 1) r c := by
  have hwf := hmin.wf
  obtain ⟨hP, hkeep, hρg, hgint⟩ :=
    blocked_private_setup hmin (by omega) g hg a b cc bb hfn hbb ρ hρ hgρ hρdeg
  have hwf1 := WFFrom_fixInput 0 m bb c hwf
  have hnotR : ∀ q ∈ gateReaders c g, q ∉ [g, ρ] := by
    intro q hq hmem
    obtain ⟨hql, hr⟩ := mem_gateReaders hq
    have := lt_of_reads_gate hwf hql hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega
  refine fix_constify_witness hm hwf hmin.computes bb [g, ρ] _ hP ?_ (by omega) hkeep
    (gateReaders c g) ?_ ?_ ?_
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption
  · refine List.nodup_append.mpr ⟨by simp; omega,
      List.Nodup.sublist List.filter_sublist List.nodup_range, ?_⟩
    intro p hp q hq hpq
    subst hpq
    exact hnotR p hq hp
  · intro q hq
    obtain ⟨hql, hr⟩ := mem_gateReaders hq
    refine ⟨hql, constify_degen_reader _ hwf1 (by rw [fixInput_length]; exact hg) (by simp)
      (by rw [fixInput_length]; exact hql) (hnotR q hq) ?_⟩
    rw [fixInput_get bb hql]
    rcases hr with h | h
    · exact Or.inl (by show fixInputWire m bb _ = _; rw [h]; rfl)
    · exact Or.inr (by show fixInputWire m bb _ = _; rw [h]; rfl)
  · simp only [List.length_cons, List.length_nil, gateReaders_length]
    have := fixThr_le_four (m + 1) r bb
    omega

theorem gateOutDeg_relabel (σ : Nat → Nat) (c : Circuit) (g : Nat) :
    gateOutDeg (relabel σ c) g = gateOutDeg c g := by
  rw [← gateReaders_length, ← gateReaders_length]
  exact congrArg List.length (gateReaders_map c g (relabelGate σ)
    (fun gd => refsGateB_relabelGate _ gd g))

/-- Unless the menu fires, the other operand of an AND reader of an input
read twice is not a private gate. -/
theorem and_reader_operand_shared {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c)
    (hno : ¬ MenuWitness (m + 1) r c) (i : Nat) (hi : i < m + 1)
    (hinput : 2 ≤ inpOutDeg c i)
    (g : Nat) (hg : g < c.length) (a b cc : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hgi : (c.get ⟨g, hg⟩).lhs = .inp i ∨ (c.get ⟨g, hg⟩).rhs = .inp i)
    (ρ : Nat) (hρ : ρ < c.length)
    (hgρ : (c.get ⟨g, hg⟩).lhs = .gate ρ ∨ (c.get ⟨g, hg⟩).rhs = .gate ρ) :
    gateOutDeg c ρ ≠ 1 := by
  intro hρdeg
  have hswap := computes_swap r (m + 1) i m hi (by omega) c hmin.computes
  let d := relabel (swapIdx i m) c
  have dmin : LengthMinimalFor (MOD 3 r (m + 1)) d :=
    lengthMinimalFor_of_same_length hmin (WFFrom_relabel _ 0 c hmin.wf) hswap
      (relabel_length _ _)
  have dg : g < d.length := by simpa [d] using hg
  have dρ : ρ < d.length := by simpa [d] using hρ
  have dget : d.get ⟨g, dg⟩ = relabelGate (swapIdx i m) (c.get ⟨g, hg⟩) := relabel_get _ c hg
  have him : swapIdx i m i = m := (swapIdx_eq_right i m i).mpr rfl
  obtain ⟨bb, hbb⟩ : ∃ bb : Bool, ((d.get ⟨g, dg⟩).lhs = .inp m ∧ bb = a) ∨
      ((d.get ⟨g, dg⟩).rhs = .inp m ∧ bb = b) := by
    rw [dget]
    rcases hgi with hl | hr
    · exact ⟨a, Or.inl ⟨by show relabelWire _ _ = _; rw [hl]; exact congrArg Wire.inp him, rfl⟩⟩
    · exact ⟨b, Or.inr ⟨by show relabelWire _ _ = _; rw [hr]; exact congrArg Wire.inp him, rfl⟩⟩
  exact hno (witness_of_swap (blocked_private_operand_witness hm dmin
    (by simpa [d, inpOutDeg_swap] using hinput) g dg a b cc bb
    (by rw [dget]; exact hfn) hbb ρ dρ (by rw [dget]; exact relabel_reads_gate _ hgρ)
    (by rw [gateOutDeg_relabel]; exact hρdeg)))

/-- In the open nine-gate five-input case, the other gate operand of an AND
reader of a degree-two input has at least two readers. -/
theorem five_and_reader_operand_branching (r : Nat) (hδ : (5 + r) % 3 ≠ 0)
    (c : Circuit) (hmin : LengthMinimalFor (MOD 3 r 5) c) (hlen : c.length ≤ 9)
    (i : Nat) (hi : i < 5) (hinput : 2 ≤ inpOutDeg c i)
    (g : Nat) (hg : g < c.length) (a b cc : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = .andLike a b cc)
    (hgi : (c.get ⟨g, hg⟩).lhs = .inp i ∨ (c.get ⟨g, hg⟩).rhs = .inp i)
    (ρ : Nat) (hρ : ρ < c.length)
    (hgρ : (c.get ⟨g, hg⟩).lhs = .gate ρ ∨ (c.get ⟨g, hg⟩).rhs = .gate ρ) :
    2 ≤ gateOutDeg c ρ := by
  have hne := and_reader_operand_shared (m := 4) (by omega) hmin (five_no_menu r hδ hlen) i hi
    hinput g hg a b cc hfn hgi ρ hρ hgρ
  have hρg : ρ < g := lt_of_reads_gate hmin.wf hg hgρ
  have hlive := gates_live_of_lengthMinimal hmin ρ (by omega)
  omega

end KnuthDeadOperand
