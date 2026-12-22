import KnuthConjecture.LowerBound.Block

open ValidateWeightedGENormalization (referencesInput referencesInput_deleteGate_imp removeAt_map_wgen)
set_option autoImplicit false

theorem ports_map_shift_below11 (j q : Nat) (hq : q < j) : ∀ L : Circuit,
    ports145 (L.map (shiftGate j)) (Wire.gate q) = ports145 L (Wire.gate q)
  | [] => rfl
  | g :: t => by
    have hside : ∀ w : Wire, (if shiftDownWire j w = Wire.gate q then 1 else 0)
        = (if w = Wire.gate q then 1 else 0 : Nat) := by
      intro w
      cases w with
      | inp k => simp [shiftDownWire]
      | const b => simp [shiftDownWire]
      | gate i =>
        by_cases hi : i > j
        · have hs : shiftDownWire j (Wire.gate i) = Wire.gate (i - 1) := by
            simp [shiftDownWire, hi]
          rw [hs]
          have h4 : ¬ (i - 1 = q) := by omega
          have h5 : ¬ (i = q) := by omega
          simp [h4, h5]
        · have hs : shiftDownWire j (Wire.gate i) = Wire.gate i := by
            simp [shiftDownWire, hi]
          rw [hs]
    rw [List.map_cons, ports_cons145, ports_cons145, ports_map_shift_below11 j q hq t]
    show ((if shiftDownWire j g.lhs = Wire.gate q then 1 else 0)
      + (if shiftDownWire j g.rhs = Wire.gate q then 1 else 0)) + _ = _
    rw [hside g.lhs, hside g.rhs]

theorem ports_deleteGate_below11 (j q : Nat) (d : Circuit) (hj : j < d.length) (hq : q < j) :
    ports145 (deleteGate j d) (Wire.gate q)
      + ((if d[j].lhs = Wire.gate q then 1 else 0) + (if d[j].rhs = Wire.gate q then 1 else 0))
      = ports145 d (Wire.gate q) := by
  have h := ports_removeAt_eq145 (Wire.gate q) d j hj
  unfold deleteGate
  rw [ports_map_shift_below11 j q hq]
  omega

/-- A block of a circuit with live gates and no mark before it is eliminated: its readers get the
    constant, and one mark is left. -/
theorem elim_block11 (t : Circuit) (hwf : WF t) (hlive : LiveGates145 t) (j : Nat)
    (hj : j + 1 < t.length) (hb : Blk11 t[j]) (hpre : cp145 (t.take j) = 0) :
    ∃ bv : Bool, WF (rewireAndDeleteGate j (Wire.const bv) false t) ∧
      (rewireAndDeleteGate j (Wire.const bv) false t).length + 1 = t.length ∧
      (∀ x, circuitOutput (rewireAndDeleteGate j (Wire.const bv) false t) x
        = circuitOutput t x) ∧
      (∀ i, referencesInput (rewireAndDeleteGate j (Wire.const bv) false t) i = true →
        referencesInput t i = true) ∧
      1 ≤ cp145 (rewireAndDeleteGate j (Wire.const bv) false t) ∧
      LiveOrFree145 (rewireAndDeleteGate j (Wire.const bv) false t) ∧
      (rewireAndDeleteGate j (Wire.const bv) false t).take j = t.take j ∧
      (∀ q, j ≤ q → ports145 (rewireAndDeleteGate j (Wire.const bv) false t) (Wire.gate q)
        = ports145 t (Wire.gate (q + 1))) := by
  have hjl : j < t.length := by omega
  obtain ⟨bv, hbv⟩ := blk_value11 hb
  refine ⟨bv, ?_⟩
  have hzk : ∀ k, Wire.const bv = Wire.gate k → k < j := fun k hk =>
    absurd hk (fun e => Wire.noConfusion e)
  obtain ⟨hwf1, hlen1, hout1, hread1, hpp1, hcp1, hports1⟩ :=
    elim_move145 t hwf j hj (Wire.const bv) false hzk
      (fun u hu => absurd hu (fun e => Wire.noConfusion e)) (fun x => by
        rw [runCircuitAux_getD_eq_evalGate t hwf x j hjl]
        refine (hbv x (runCircuitAux x [] t)).trans ?_
        cases bv <;> rfl)
  have hpre1 : (rewireAndDeleteGate j (Wire.const bv) false t).take j = t.take j :=
    take_eq_of_getElem145 t _ j (by omega) (by omega) (fun q hq hq' hqj => by
      have := get_lt_rewireAndDeleteGate j q (Wire.const bv) false t hwf
        (fun k hk => by have := hzk k hk; omega) hqj hq hq'
      simpa using this)
  have hr : 1 ≤ ports145 t (Wire.gate j) := hlive j hj
  have hcpj : cpG145 t[j] = 1 := hb.1
  have hge : cpG145 t[j] ≤ cp145 t := by
    have h1 := cp_take_succ145 t j hjl
    have h2 := cp_take_le145 t (j + 1)
    omega
  have hzc : isConstW145 (Wire.const bv) = true := rfl
  simp only [hzc, ite_true] at hcp1
  refine ⟨hwf1, hlen1, hout1, hread1, by omega, ?_, hpre1, hports1⟩
  intro q hq
  by_cases hqj : q < j
  · right
    have h1 := cp_take_mono145 (rewireAndDeleteGate j (Wire.const bv) false t) (q + 1) j
      (by omega)
    rw [hpre1] at h1
    omega
  · left
    rw [hports1 q (by omega)]
    exact hlive (q + 1) (by omega)

/-- Deleting a gate that nobody reads. -/
theorem delete_dead11 (c : Circuit) (hwf : WF c) (q : Nat) (hq : q + 1 < c.length)
    (hno : ports145 c (Wire.gate q) = 0) :
    WF (deleteGate q c) ∧ (deleteGate q c).length + 1 = c.length ∧
      (∀ x, circuitOutput (deleteGate q c) x = circuitOutput c x) ∧
      (∀ i, referencesInput (deleteGate q c) i = true → referencesInput c i = true) ∧
      cp145 (deleteGate q c) + cpG145 c[q] = cp145 c ∧
      (∀ m, q ≤ m → ports145 (deleteGate q c) (Wire.gate m) = ports145 c (Wire.gate (m + 1))) := by
  have hql : q < c.length := by omega
  have hnoref : noRefTo q c := noRefTo_of_ports145 q c hno
  have hwfq := WFFrom_get 0 c hwf q hql
  have hwl : wireRefOk q c[q].lhs := by simpa using hwfq.1
  have hwr : wireRefOk q c[q].rhs := by simpa using hwfq.2
  refine ⟨WFFrom_deleteGate q c hql hwf hnoref, ?_, ?_, ?_, cp_deleteGate145 q c hql, ?_⟩
  · unfold deleteGate
    rw [List.length_map, removeAt_length q _ hql]
    omega
  · intro x
    exact output_deleteGate145 q c hq hnoref x
  · exact referencesInput_deleteGate_imp q c
  · intro m hm
    have hne1 : c[q].lhs ≠ Wire.gate (m + 1) := wireRefOk_ne_gate145 q (m + 1) _ hwl (by omega)
    have hne2 : c[q].rhs ≠ Wire.gate (m + 1) := wireRefOk_ne_gate145 q (m + 1) _ hwr (by omega)
    exact ports_deleteGate_above145 q m c hql hm hno hne1 hne2

theorem back_wire11 (j : Nat) (z : Wire) (k : Nat) (hz : z ≠ Wire.inp k) (w : Wire)
    (h : shiftDownWire j (rewireWire j z w) = Wire.inp k) : w = Wire.inp k := by
  cases w with
  | inp m => simpa [rewireWire, shiftDownWire] using h
  | const b => simp [rewireWire, shiftDownWire] at h
  | gate q =>
    by_cases hq : q = j
    · exfalso
      apply hz
      simp only [rewireWire, hq, ite_true] at h
      cases z with
      | inp m => simpa [shiftDownWire] using h
      | const b => simp [shiftDownWire] at h
      | gate r => by_cases hr : r > j <;> simp [shiftDownWire, hr] at h
    · exfalso
      simp only [rewireWire, hq, ite_false] at h
      by_cases hq' : q > j <;> simp [shiftDownWire, hq'] at h

/-- Eliminating a gate after a substitution reads only what the substitution of the other gates
    reads. -/
theorem refs_elim_sub11 (ρ : Subst145) (c : Circuit) (j : Nat) (z : Wire) (s : Bool) (k : Nat)
    (hz : z ≠ Wire.inp k)
    (h : referencesInput (rewireAndDeleteGate j z s (subCircuit145 ρ c)) k = true) :
    referencesInput (subCircuit145 ρ (removeAt j c)) k = true := by
  unfold rewireAndDeleteGate deleteGate rewireCircuit subCircuit145 at h
  rw [removeAt_map_wgen, removeAt_map_wgen] at h
  rw [referencesInput_iff145] at h
  obtain ⟨g, hg, hk⟩ := h
  simp only [List.mem_map] at hg
  obtain ⟨g1, ⟨g2, ⟨g3, hg3, rfl⟩, rfl⟩, rfl⟩ := hg
  unfold subCircuit145
  rw [referencesInput_iff145]
  refine ⟨subGate145 ρ g3, List.mem_map_of_mem hg3, ?_⟩
  rcases hk with hk | hk
  · exact Or.inl (back_wire11 j z k hz _ hk)
  · exact Or.inr (back_wire11 j z k hz _ hk)

/-- The constant ports of a restricted circuit are the ports of the fixed input. -/
theorem cp_sub11 {σ : State145} (hi : Inst11 σ) {i p : Nat} (hiS : i ∈ σ.S)
    (hpi : σ.dir p i = true) (bb : Bool) : ∀ c : Circuit,
    (∀ g ∈ c, ∀ b, g.lhs ≠ Wire.const b ∧ g.rhs ≠ Wire.const b) →
    cp145 (subCircuit145 (cleanSub145 (sect145 σ (input11 i) p bb)) c)
      = ports145 c (Wire.inp i)
  | [], _ => rfl
  | g :: t, h => by
    have h1 : subCircuit145 (cleanSub145 (sect145 σ (input11 i) p bb)) (g :: t)
        = subGate145 (cleanSub145 (sect145 σ (input11 i) p bb)) g
          :: subCircuit145 (cleanSub145 (sect145 σ (input11 i) p bb)) t := rfl
    rw [h1, cp_cons145, ports_cons145,
      cp_sub11 hi hiS hpi bb t (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')),
      cpG_sub11 hi hiS hpi bb (h g List.mem_cons_self)]

/-- A block that is the last gate makes the output constant. -/
theorem blk_last11 (t : Circuit) (hwf : WF t) (j : Nat) (hj : j + 1 = t.length)
    (hb : Blk11 t[j]) : ∃ bv, ∀ x, circuitOutput t x = bv := by
  have hjl : j < t.length := by omega
  obtain ⟨bv, hbv⟩ := blk_value11 hb
  refine ⟨bv, fun x => ?_⟩
  have h1 : circuitOutput t x = (runCircuitAux x [] t).getD j false := by
    unfold circuitOutput
    exact getLastD_eq_getD145 _ j (by rw [runCircuitAux_length]; omega) false
  rw [h1, runCircuitAux_getD_eq_evalGate t hwf x j hjl]
  exact hbv x _

/-- The final count of the cases that eliminate a block and something more: the circuit `d`
    loses three units against `σ`, the fourth being its mark. -/
theorem case4_final11 {σ τ : State145} (h : Min11 σ) (ht : Inst11 τ)
    (hf : τ.Fp.length < σ.Fp.length) (hcost : phi11 σ - phi11 τ = 4) (hp : 10 < phi11 τ)
    (d : Circuit) (hw : WF d) (hc : ∀ x, τ.Dom x → circuitOutput d x = circuitOutput τ.c x)
    (hr : ∀ i, referencesInput d i = true → referencesInput τ.c i = true)
    (hl : LiveOrFree145 d) (hcp : 1 ≤ cp145 d)
    (hwt : d.length + (τ.S.filter (referencesInput d)).length + 3 ≤ vWeight37 σ) : False := by
  have ht0 : Inst11 { τ with c := d } :=
    ht.replace hw hc (fun i hi => ht.pre.covers i (hr i hi))
  have hm := h.marks ht0 hf hl hp
  have he : phi11 { τ with c := d } = phi11 τ := rfl
  have hv : vWeight37 { τ with c := d }
      = d.length + (τ.S.filter (referencesInput d)).length := rfl
  have hcp' : cp145 ({ τ with c := d }).c = cp145 d := rfl
  omega

/-- The circuit of the restriction `x_i = bb` along the pivot `p`. -/
abbrev ct11 (σ : State145) (i p : Nat) (bb : Bool) : Circuit :=
  (clean145 (sect145 σ (input11 i) p bb)).c

/-- **Case 4** of the manual: an input `x_i` feeds an AND whose other operand `w` has outdegree
    one.  Fixing `x_i` to block the AND eliminates `x_i`, the AND, a mark and `w` (a gate, which
    dies, or an input, which is no longer read). -/
theorem Min11.case4 {σ : State145} (h : Min11 σ) {i j : Nat} (hjl : j < σ.c.length)
    (a b c0 : Bool) (hfn : σ.c[j].fn = GateFn.andLike a b c0) (w : Wire)
    (hy : (σ.c[j].lhs = Wire.inp i ∧ σ.c[j].rhs = w) ∨
      (σ.c[j].rhs = Wire.inp i ∧ σ.c[j].lhs = w))
    (hw : ports145 σ.c w = 1) : False := by
  have hop := h.operands hjl
  have hread : σ.c[j].lhs = Wire.inp i ∨ σ.c[j].rhs = Wire.inp i :=
    hy.imp (fun e => e.1) (fun e => e.1)
  have hr : referencesInput σ.c i = true :=
    referencesInput_of_wire σ.c σ.c[j] (List.getElem_mem hjl) i hread
  have hiS : i ∈ σ.S := h.inst.pre.covers i hr
  have hp1 : ports145 σ.c (Wire.inp i) = 1 := by
    have h1 := one_le_ports145 (List.getElem_mem hjl) hread
    rcases Nat.lt_or_ge (ports145 σ.c (Wire.inp i)) 2 with h2 | h2
    · omega
    · exact (h.case3 hjl a b c0 hfn hread h2).elim
  obtain ⟨bb, hblk⟩ : ∃ bb : Bool,
      (σ.c[j].lhs = Wire.inp i ∧ ∀ v, evalGate σ.c[j].fn bb v = c0) ∨
      (σ.c[j].rhs = Wire.inp i ∧ ∀ v, evalGate σ.c[j].fn v bb = c0) := by
    rcases hread with hl | hr'
    · refine ⟨a, Or.inl ⟨hl, fun v => ?_⟩⟩
      rw [hfn]
      cases a <;> cases b <;> cases c0 <;> cases v <;> rfl
    · refine ⟨b, Or.inr ⟨hr', fun v => ?_⟩⟩
      rw [hfn]
      cases a <;> cases b <;> cases c0 <;> cases v <;> rfl
  obtain ⟨p, hp, ho⟩ := h.inst.nonzero i hiS
  have hcost := (h.input hr hp ho bb).1
  have hdim := cut_dim11 (input11 i) hp bb
  have hphi := h.size.2.2.2
  unfold cost11 at hcost
  have hP : (sect145 σ (input11 i) p bb).Pre := sect145_pre h.inst.pre (input11 i) hp bb
  have hzK : ∀ j' ∈ [i], zeroCol145 (sect145 σ (input11 i) p bb).Fp
      (sect145 σ (input11 i) p bb).dir j' = true := fun j' hj' => by
    rw [List.mem_singleton.mp hj']
    exact cut_zero11 ho
  have hrK : ∀ k ∈ [i], referencesInput (sect145 σ (input11 i) p bb).c k = true :=
    fun k hk => by
      rw [List.mem_singleton.mp hk]
      exact hr
  obtain ⟨hτ, hFp, hvw⟩ := clean11 hP [i] (by simp) hrK hzK
  have hrc := reads_clean145 hP [i] (by simp) hrK hzK
  change phi11 σ - phi11 (clean145 (sect145 σ (input11 i) p bb)) = 4 at hcost
  change (clean145 (sect145 σ (input11 i) p bb)).Fp.length + 1 = σ.Fp.length at hdim
  have hp10 : 10 < phi11 (clean145 (sect145 σ (input11 i) p bb)) := by omega
  have hf : (clean145 (sect145 σ (input11 i) p bb)).Fp.length < σ.Fp.length := by omega
  have hwft : WF (ct11 σ i p bb) := hτ.pre.wf
  have hlive : LiveGates145 (ct11 σ i p bb) :=
    clean_live11 (sect145 σ (input11 i) p bb) h.live
  have hlen : (ct11 σ i p bb).length = σ.c.length := subCircuit_length145 _ _
  have hget : ∀ q (hq : q < (ct11 σ i p bb).length) (hq' : q < σ.c.length),
      (ct11 σ i p bb)[q] = subGate145 (cleanSub145 (sect145 σ (input11 i) p bb)) σ.c[q] :=
    fun q hq hq' => List.getElem_map _
  have hjt : j < (ct11 σ i p bb).length := by omega
  have hbt : Blk11 (ct11 σ i p bb)[j] := by
    rw [hget j hjt hjl]
    exact blk_sub11 h.inst hiS ho bb c0 hop.1 hop.2 hblk
  have hcpt : cp145 (ct11 σ i p bb) = 1 := by
    have e := cp_sub11 h.inst hiS ho bb σ.c (fun g hg => by
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hg
      exact (h.operands hq).1)
    rw [hp1] at e
    exact e
  have hsucc := cp_take_succ145 (ct11 σ i p bb) j hjt
  have hle := cp_take_le145 (ct11 σ i p bb) (j + 1)
  have hpre : cp145 ((ct11 σ i p bb).take j) = 0 := by
    have := hbt.1
    omega
  have hna := hτ.not_affine hp10
  have hj1 : j + 1 < (ct11 σ i p bb).length := by
    rcases Nat.lt_or_ge (j + 1) (ct11 σ i p bb).length with h' | h'
    · exact h'
    · exfalso
      obtain ⟨bv, hbv⟩ := blk_last11 _ hwft j (by omega) hbt
      exact hna ⟨[], bv, fun x => by
        show circuitOutput (ct11 σ i p bb) x = _
        rw [hbv x]
        simp [parityOver]⟩
  obtain ⟨bv, hwf1, hlen1, hout1, hread1, hcp1, hlive1, hpre1, hports1⟩ :=
    elim_block11 _ hwft hlive j hj1 hbt hpre
  have hsvw : vWeight37 σ = σ.c.length + reads145 σ := rfl
  have hreads : (σ.S.filter (referencesInput σ.c)).length ≥
      ((clean145 (sect145 σ (input11 i) p bb)).S.filter
        (referencesInput (ct11 σ i p bb))).length + 1 := by
    have := hrc
    simp only [List.length_singleton] at this
    exact this
  cases w with
  | const bw =>
    rcases hy with ⟨_, e⟩ | ⟨_, e⟩
    · exact (hop.1 bw).2 e
    · exact (hop.1 bw).1 e
  | gate q =>
    have hwfj := WFFrom_get 0 σ.c h.inst.pre.wf j hjl
    have hwl : wireRefOk j σ.c[j].lhs := by simpa using hwfj.1
    have hwr : wireRefOk j σ.c[j].rhs := by simpa using hwfj.2
    have hqj : q < j := by
      rcases hy with ⟨_, e⟩ | ⟨_, e⟩
      · rw [e] at hwr
        simpa [wireRefOk] using hwr
      · rw [e] at hwl
        simpa [wireRefOk] using hwl
    have hMports : ∀ m, (if (ct11 σ i p bb)[j].lhs = Wire.gate m then 1 else 0)
        + (if (ct11 σ i p bb)[j].rhs = Wire.gate m then 1 else 0)
        = (if m = q then 1 else 0 : Nat) := by
      intro m
      rw [hget j hjt hjl]
      show (if subWire145 (cleanSub145 (sect145 σ (input11 i) p bb)) σ.c[j].lhs
          = Wire.gate m then 1 else 0)
        + (if subWire145 (cleanSub145 (sect145 σ (input11 i) p bb)) σ.c[j].rhs
          = Wire.gate m then 1 else 0) = _
      rcases hy with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2, subWire_inp11 hiS ho bb]
        by_cases hm : m = q
        · subst hm
          simp [subWire145]
        · have hm' : ¬ (q = m) := fun e => hm e.symm
          simp [subWire145, hm, hm']
      · rw [e1, e2, subWire_inp11 hiS ho bb]
        by_cases hm : m = q
        · subst hm
          simp [subWire145]
        · have hm' : ¬ (q = m) := fun e => hm e.symm
          simp [subWire145, hm, hm']
    have hRj : (rewireCircuit j (Wire.const bv) false (ct11 σ i p bb))[j]'(by simpa using hjt)
        = (ct11 σ i p bb)[j] := by
      have hwfj' := WFFrom_get 0 (ct11 σ i p bb) hwft j hjt
      have hwl' : wireRefOk j (ct11 σ i p bb)[j].lhs := by simpa using hwfj'.1
      have hwr' : wireRefOk j (ct11 σ i p bb)[j].rhs := by simpa using hwfj'.2
      have e : (rewireCircuit j (Wire.const bv) false (ct11 σ i p bb))[j]'(by simpa using hjt)
          = rewireGate j (Wire.const bv) false (ct11 σ i p bb)[j] := by simp [rewireCircuit]
      rw [e]
      exact rewireGate_eq_self_of_le j j (Wire.const bv) false _ (Nat.le_refl j) hwl' hwr'
    have hdelp : ∀ m, m < j →
        ports145 (rewireAndDeleteGate j (Wire.const bv) false (ct11 σ i p bb)) (Wire.gate m)
          + (if m = q then 1 else 0 : Nat) = ports145 (ct11 σ i p bb) (Wire.gate m) := by
      intro m hm
      have hdel := ports_deleteGate_below11 j m
        (rewireCircuit j (Wire.const bv) false (ct11 σ i p bb)) (by simpa using hjt) hm
      rw [hRj, hMports m] at hdel
      have hrw := ports_rewire_ne145 j (Wire.const bv) false (Wire.gate m)
        (fun e => by
          have : m = j := by injection e
          omega)
        (fun e => Wire.noConfusion e) (ct11 σ i p bb)
      unfold rewireAndDeleteGate
      omega
    have hpt : ports145 (ct11 σ i p bb) (Wire.gate q) = 1 := by
      have := ports_sub_gate145 (cleanSub145 (sect145 σ (input11 i) p bb)) q σ.c
      rw [hw] at this
      exact this
    have hdq := hdelp q hqj
    simp only [ite_true] at hdq
    have hports0 : ports145 (rewireAndDeleteGate j (Wire.const bv) false (ct11 σ i p bb))
        (Wire.gate q) = 0 := by omega
    obtain ⟨hwd, hlend, houtd, hrefd, hcpd, hportsd⟩ :=
      delete_dead11 _ hwf1 q (by omega) hports0
    have hcq : ∀ hq' : q < (rewireAndDeleteGate j (Wire.const bv) false (ct11 σ i p bb)).length,
        cpG145 ((rewireAndDeleteGate j (Wire.const bv) false (ct11 σ i p bb))[q]'hq') = 0 := by
      intro hq'
      have h1 := cp_take_succ145 (rewireAndDeleteGate j (Wire.const bv) false (ct11 σ i p bb)) q
        (by omega)
      have h2 := cp_take_mono145 (rewireAndDeleteGate j (Wire.const bv) false (ct11 σ i p bb))
        (q + 1) j (by omega)
      rw [hpre1] at h2
      omega
    have hlived : LiveOrFree145
        (deleteGate q (rewireAndDeleteGate j (Wire.const bv) false (ct11 σ i p bb))) := by
      intro m hm
      by_cases hmq : m < q
      · right
        have hdt : (deleteGate q (rewireAndDeleteGate j (Wire.const bv) false
            (ct11 σ i p bb))).take q
            = (rewireAndDeleteGate j (Wire.const bv) false (ct11 σ i p bb)).take q :=
          take_eq_of_getElem145 _ _ q (by omega) (by omega) (fun q' hq1 hq2 hq3 => by
            have := get_lt_deleteGate q
              (rewireAndDeleteGate j (Wire.const bv) false (ct11 σ i p bb)) hwf1 q' hq3 hq1 hq2
            simpa using this)
        have h1 := cp_take_mono145 (deleteGate q (rewireAndDeleteGate j (Wire.const bv) false
          (ct11 σ i p bb))) (m + 1) q (by omega)
        have h2 := cp_take_mono145 (rewireAndDeleteGate j (Wire.const bv) false
          (ct11 σ i p bb)) q j (by omega)
        rw [hdt] at h1
        rw [hpre1] at h2
        omega
      · left
        rw [hportsd m (by omega)]
        by_cases hmj : m + 1 < j
        · have h1 := hdelp (m + 1) hmj
          have h2 := hlive (m + 1) (by omega)
          have hne : ¬ (m + 1 = q) := by omega
          rw [ite_eq_right hne] at h1
          omega
        · rw [hports1 (m + 1) (by omega)]
          exact hlive (m + 1 + 1) (by omega)
    have hrefs_d : ∀ k, referencesInput
        (deleteGate q (rewireAndDeleteGate j (Wire.const bv) false (ct11 σ i p bb))) k = true →
        referencesInput (ct11 σ i p bb) k = true := fun k hk => hread1 k (hrefd k hk)
    have hrd : ((clean145 (sect145 σ (input11 i) p bb)).S.filter (referencesInput
        (deleteGate q (rewireAndDeleteGate j (Wire.const bv) false (ct11 σ i p bb))))).length
        ≤ ((clean145 (sect145 σ (input11 i) p bb)).S.filter
          (referencesInput (ct11 σ i p bb))).length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      exact List.countP_mono_left (fun k _ => hrefs_d k)
    have hcq0 := hcq (by omega)
    refine case4_final11 h hτ hf hcost hp10 _ hwd (fun x _ => by rw [houtd x, hout1 x])
      hrefs_d hlived (by omega) ?_
    rw [hsvw]
    unfold reads145
    omega
  | inp k =>
    have hki : k ≠ i := by
      rcases hy with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · intro e
        apply hop.2
        rw [e1, e2, e]
      · intro e
        apply hop.2
        rw [e1, e2, e]
    have hkr : referencesInput σ.c k = true :=
      referencesInput_of_wire σ.c σ.c[j] (List.getElem_mem hjl) k
        (hy.elim (fun e => Or.inr e.2) (fun e => Or.inl e.2))
    have hkS : k ∈ σ.S := h.inst.pre.covers k hkr
    have hMi : (if σ.c[j].lhs = Wire.inp i then 1 else 0)
        + (if σ.c[j].rhs = Wire.inp i then 1 else 0) = 1 := by
      rcases hy with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
        simp [hki]
      · rw [e1, e2]
        simp [hki]
    have hMk : (if σ.c[j].lhs = Wire.inp k then 1 else 0)
        + (if σ.c[j].rhs = Wire.inp k then 1 else 0) = 1 := by
      rcases hy with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
        simp [Ne.symm hki]
      · rw [e1, e2]
        simp [Ne.symm hki]
    have hEi := ports_removeAt_eq145 (Wire.inp i) σ.c j hjl
    have hEk := ports_removeAt_eq145 (Wire.inp k) σ.c j hjl
    have hE : ∀ m, referencesInput (removeAt j σ.c) m = true →
        referencesInput σ.c m = true ∧ m ≠ i ∧ m ≠ k := by
      intro m hm
      obtain ⟨g, hg, hgm⟩ := (referencesInput_iff145 _ _).mp hm
      have hg' : g ∈ σ.c := (removeAt_sublist145 j σ.c).subset hg
      refine ⟨(referencesInput_iff145 _ _).mpr ⟨g, hg', hgm⟩, ?_, ?_⟩
      · rintro rfl
        have := one_le_ports145 hg hgm
        omega
      · rintro rfl
        have := one_le_ports145 hg hgm
        omega
    have hcnt : (σ.S.filter (referencesInput (removeAt j σ.c))).length + 2
        ≤ (σ.S.filter (referencesInput σ.c)).length := by
      have hnd : ((σ.S.filter (referencesInput (removeAt j σ.c))) ++ [i, k]).Nodup := by
        rw [List.nodup_append]
        refine ⟨h.inst.pre.Snodup.filter _, by simp [Ne.symm hki], ?_⟩
        intro a ha b hb hab
        have hm := hE a (List.mem_filter.mp ha).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact hm.2.1 hab
        · exact hm.2.2 hab
      have hsub : ∀ a ∈ (σ.S.filter (referencesInput (removeAt j σ.c))) ++ [i, k],
          a ∈ σ.S.filter (referencesInput σ.c) := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact List.mem_filter.mpr ⟨(List.mem_filter.mp ha).1,
            (hE a (List.mem_filter.mp ha).2).1⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact List.mem_filter.mpr ⟨hiS, hr⟩
          · exact List.mem_filter.mpr ⟨hkS, hkr⟩
      have := nodup_length_le145 _ _ hnd hsub
      simpa using this
    have hsubreads : ((clean145 (sect145 σ (input11 i) p bb)).S.filter
        (referencesInput (subCircuit145 (cleanSub145 (sect145 σ (input11 i) p bb))
          (removeAt j σ.c)))).length
        ≤ (σ.S.filter (referencesInput (removeAt j σ.c))).length := by
      have := reads_sub145 (cleanSub145 (sect145 σ (input11 i) p bb)) (removeAt j σ.c) σ.S
        (clean145 (sect145 σ (input11 i) p bb)).S [] hτ.pre.Snodup List.nodup_nil
        (fun m hm => h.inst.pre.covers m (hE m hm).1) (by simp) (by simp)
      simpa using this
    have hrefs_c1 : ∀ m, referencesInput
        (rewireAndDeleteGate j (Wire.const bv) false (ct11 σ i p bb)) m = true →
        referencesInput (subCircuit145 (cleanSub145 (sect145 σ (input11 i) p bb))
          (removeAt j σ.c)) m = true := fun m hm =>
      refs_elim_sub11 (cleanSub145 (sect145 σ (input11 i) p bb)) σ.c j (Wire.const bv) false m
        (fun e => Wire.noConfusion e) hm
    have hrd : ((clean145 (sect145 σ (input11 i) p bb)).S.filter (referencesInput
        (rewireAndDeleteGate j (Wire.const bv) false (ct11 σ i p bb)))).length
        ≤ ((clean145 (sect145 σ (input11 i) p bb)).S.filter (referencesInput
          (subCircuit145 (cleanSub145 (sect145 σ (input11 i) p bb))
            (removeAt j σ.c)))).length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      exact List.countP_mono_left (fun m _ => hrefs_c1 m)
    refine case4_final11 h hτ hf hcost hp10 _ hwf1 (fun x _ => hout1 x) hread1 hlive1 hcp1 ?_
    rw [hsvw]
    unfold reads145
    omega
