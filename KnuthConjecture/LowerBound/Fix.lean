import KnuthConjecture.LowerBound.Sem

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

/-- `elim_move145` on a domain `D`: the equality of the gate with `z ⊕ s` is needed only on `D`,
    and so is the equality of the outputs. -/
theorem elim_move_dom11 (c : Circuit) (hwf : WF c) (j : Nat) (hj : j + 1 < c.length) (z : Wire)
    (s : Bool) (D : (Nat → Bool) → Prop) (hzk : ∀ k, z = Wire.gate k → k < j)
    (hzr : ∀ u, z = Wire.inp u → referencesInput c u = true)
    (hval : ∀ x, D x → (runCircuitAux x [] c).getD j false
      = xor (getWire x (runCircuitAux x [] c) z) s) :
    WF (rewireAndDeleteGate j z s c) ∧
    (rewireAndDeleteGate j z s c).length + 1 = c.length ∧
    (∀ x, D x → circuitOutput (rewireAndDeleteGate j z s c) x = circuitOutput c x) ∧
    (∀ i, referencesInput (rewireAndDeleteGate j z s c) i = true → referencesInput c i = true) ∧
    cp145 (rewireAndDeleteGate j z s c) + cpG145 c[j]
      = cp145 c + (if isConstW145 z then ports145 c (Wire.gate j) else 0) ∧
    (∀ q, j ≤ q → ports145 (rewireAndDeleteGate j z s c) (Wire.gate q)
      = ports145 c (Wire.gate (q + 1))) := by
  have hjl : j < c.length := by omega
  have hz' : ∀ k, z = Wire.gate k → k ≤ j := fun k hk => by
    have := hzk k hk
    omega
  have hzne : z ≠ Wire.gate j := fun e => by
    have := hzk j e
    omega
  have hd : j < (rewireCircuit j z s c).length := by simpa using hjl
  have hno : noRefTo j (rewireCircuit j z s c) := rewireCircuit_noRefTo j z hzne s c
  have hwfj := WFFrom_get 0 c hwf j hjl
  have hwl : wireRefOk j c[j].lhs := by simpa using hwfj.1
  have hwr : wireRefOk j c[j].rhs := by simpa using hwfj.2
  have hgj : (rewireCircuit j z s c)[j] = c[j] := by
    have e : (rewireCircuit j z s c)[j] = rewireGate j z s c[j] := by simp [rewireCircuit]
    rw [e]
    exact rewireGate_eq_self_of_le j j z s c[j] (Nat.le_refl j) hwl hwr
  refine ⟨WFFrom_rewireAndDeleteGate j z s c hjl hwf hz' hzne, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rewireAndDeleteGate deleteGate
    rw [List.length_map, removeAt_length j _ hd, rewireCircuit_length]
    omega
  · intro x hx
    have h1 := output_deleteGate145 j (rewireCircuit j z s c) (by simpa using hj) hno x
    have h2 : runCircuitAux x [] c = runCircuitAux x [] (rewireCircuit j z s c) :=
      rewireCircuit_correct j z s x c hwf hjl hz' (hval x hx)
    unfold rewireAndDeleteGate
    rw [h1]
    unfold circuitOutput
    rw [← h2]
  · intro i hi
    have h1 := ValidateWeightedGENormalization.referencesInput_deleteGate_imp j
      (rewireCircuit j z s c) i hi
    exact referencesInput_rewireCircuit_imp j z s c hzr i h1
  · have h1 := cp_deleteGate145 j (rewireCircuit j z s c) hd
    rw [hgj] at h1
    have h2 := cp_rewireCircuit145 j z s c
    unfold rewireAndDeleteGate
    omega
  · intro q hq
    have hr1 : ports145 (rewireCircuit j z s c) (Wire.gate j) = 0 := ports_of_noRefTo145 j _ hno
    have hne1 : (rewireCircuit j z s c)[j].lhs ≠ Wire.gate (q + 1) := by
      rw [hgj]
      exact wireRefOk_ne_gate145 j (q + 1) _ hwl (by omega)
    have hne2 : (rewireCircuit j z s c)[j].rhs ≠ Wire.gate (q + 1) := by
      rw [hgj]
      exact wireRefOk_ne_gate145 j (q + 1) _ hwr (by omega)
    unfold rewireAndDeleteGate
    rw [ports_deleteGate_above145 j q _ hd hq hr1 hne1 hne2]
    exact ports_rewire_ne145 j z s (Wire.gate (q + 1))
      (fun e => by
        have h : q + 1 = j := by injection e
        omega)
      (fun e => by
        have h := hzk (q + 1) e.symm
        omega) c

theorem exists_highest11 (P : Nat → Prop) (n : Nat) (hn : ∀ q, P q → q < n) (q0 : Nat)
    (h0 : P q0) : ∃ q, P q ∧ ∀ q', q < q' → ¬ P q' := by
  have key : ∀ k q, n - q = k → P q → ∃ q, P q ∧ ∀ q', q < q' → ¬ P q' := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro q hk hq
      by_cases hex : ∃ q', q < q' ∧ P q'
      · obtain ⟨q', hlt, hq'⟩ := hex
        exact ih (n - q') (by have := hn q' hq'; omega) q' rfl hq'
      · exact ⟨q, hq, fun q' hlt hP => hex ⟨q', hlt, hP⟩⟩
  exact key _ q0 rfl h0

/-- A circuit whose unread gates all lie below its first constant port loses them for free: the
    result has every gate read, computes the same function, reads no new input and keeps the
    constant ports. -/
theorem discard11 : ∀ (n : Nat) (c : Circuit), c.length = n → WF c → LiveOrFree145 c →
    ∃ d : Circuit, WF d ∧ LiveGates145 d ∧ d.length ≤ c.length ∧
      (∀ x, circuitOutput d x = circuitOutput c x) ∧
      (∀ i, referencesInput d i = true → referencesInput c i = true) ∧ cp145 d = cp145 c
  | 0, c, hlen, hw, hl => ⟨c, hw, fun j hj => by omega, Nat.le_refl _, fun _ => rfl,
      fun _ h => h, rfl⟩
  | n + 1, c, hlen, hw, hl => by
    by_cases hlive : LiveGates145 c
    · exact ⟨c, hw, hlive, Nat.le_refl _, fun _ => rfl, fun _ h => h, rfl⟩
    obtain ⟨j, hj, hjp⟩ : ∃ j, j + 1 < c.length ∧ ports145 c (Wire.gate j) = 0 := by
      by_cases h : ∃ j, j + 1 < c.length ∧ ports145 c (Wire.gate j) = 0
      · exact h
      · exact absurd (fun j hj => by
          rcases Nat.eq_zero_or_pos (ports145 c (Wire.gate j)) with h0 | h0
          · exact absurd ⟨j, hj, h0⟩ h
          · exact h0) hlive
    obtain ⟨q, ⟨hq, hqp⟩, hmax⟩ := exists_highest11
      (fun q => q + 1 < c.length ∧ ports145 c (Wire.gate q) = 0) c.length
      (fun q hq => by have := hq.1; omega) j ⟨hj, hjp⟩
    have hql : q < c.length := by omega
    have hcp0 : cp145 (c.take (q + 1)) = 0 := by
      rcases hl q hq with h1 | h1
      · omega
      · exact h1
    have hcpG : cpG145 c[q] = 0 := by
      have := cp_take_succ145 c q hql
      omega
    obtain ⟨hwf1, hlen1, hout1, hread1, hcp1, hports1⟩ := delete_dead11 c hw q hq hqp
    have hlof1 : LiveOrFree145 (deleteGate q c) := by
      intro m hm
      by_cases hmq : q ≤ m
      · left
        rw [hports1 m hmq]
        rcases Nat.eq_zero_or_pos (ports145 c (Wire.gate (m + 1))) with h0 | h0
        · exact absurd ⟨by omega, h0⟩ (hmax (m + 1) (by omega))
        · exact h0
      · rcases Nat.eq_zero_or_pos (ports145 (deleteGate q c) (Wire.gate m)) with h0 | h0
        · right
          have e : (deleteGate q c).take (m + 1) = c.take (m + 1) :=
            take_eq_of_getElem145 c (deleteGate q c) (m + 1) (by omega) (by omega)
              (fun k hk hk' hkm => get_lt_deleteGate q c hw k (by omega) hk hk')
          rw [e]
          have := cp_take_mono145 c (m + 1) (q + 1) (by omega)
          omega
        · exact Or.inl h0
    obtain ⟨d, hwd, hld, hdl, hdo, hdr, hdc⟩ := discard11 n (deleteGate q c) (by omega) hwf1 hlof1
    refine ⟨d, hwd, hld, by omega, fun x => (hdo x).trans (hout1 x),
      fun i hi => hread1 i (hdr i hi), ?_⟩
    rw [hdc]
    omega

theorem cp_zero_of_noconst11 : ∀ c : Circuit,
    (∀ g ∈ c, ∀ b, g.lhs ≠ Wire.const b ∧ g.rhs ≠ Wire.const b) → cp145 c = 0
  | [], _ => rfl
  | g :: t, h => by
    have h1 := cp_zero_of_noconst11 t (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    rw [cp_cons145, h1]
    have hl : isConstW145 g.lhs = false := by
      cases hw : g.lhs with
      | const b => exact absurd hw (h g List.mem_cons_self b).1
      | inp i => rfl
      | gate k => rfl
    have hr : isConstW145 g.rhs = false := by
      cases hw : g.rhs with
      | const b => exact absurd hw (h g List.mem_cons_self b).2
      | inp i => rfl
      | gate k => rfl
    unfold cpG145
    rw [hl, hr]
    rfl

theorem Min11.cp_zero11 {σ : State145} (h : Min11 σ) : cp145 σ.c = 0 :=
  cp_zero_of_noconst11 σ.c (fun g hg b => by
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hg
    exact (h.operands hq).1 b)

theorem cpG_le_cp11 (c : Circuit) (j : Nat) (hj : j < c.length) : cpG145 c[j] ≤ cp145 c := by
  have h1 := cp_take_succ145 c j hj
  have h2 := cp_take_le145 c (j + 1)
  omega

theorem isConst_sub_ge11 (ρ : Subst145) (w : Wire) :
    (if isConstW145 w then 1 else 0) ≤ (if isConstW145 (subWire145 ρ w) then 1 else 0) := by
  cases w with
  | const b => simp [isConstW145, subWire145]
  | inp i =>
    simp only [isConstW145, subWire145]
    split <;> simp_all <;> split <;> simp
  | gate k => simp [isConstW145, subWire145]

theorem cp_sub_ge11 (ρ : Subst145) : ∀ c : Circuit, cp145 c ≤ cp145 (subCircuit145 ρ c)
  | [] => Nat.le_refl _
  | g :: t => by
    have h1 := cp_sub_ge11 ρ t
    have e : subCircuit145 ρ (g :: t) = subGate145 ρ g :: subCircuit145 ρ t := rfl
    rw [e, cp_cons145, cp_cons145]
    have h2 := isConst_sub_ge11 ρ g.lhs
    have h3 := isConst_sub_ge11 ρ g.rhs
    have h4 : cpG145 g ≤ cpG145 (subGate145 ρ g) := by
      unfold cpG145
      show (if isConstW145 g.lhs then 1 else 0) + (if isConstW145 g.rhs then 1 else 0)
        ≤ (if isConstW145 (subWire145 ρ g.lhs) then 1 else 0)
          + (if isConstW145 (subWire145 ρ g.rhs) then 1 else 0)
      omega
    omega

/-- **Fixing a linear gate, the circuit side.**  A linear gate `H = g` of outdegree at least two,
    one of whose operands is a gate `q` (the later one if both are gates): on either half of the
    section by its linear part, the two operands agree up to a constant, so `q` is replaced by
    the other operand, `H` becomes constant, and the unread gates are discarded.  Two gates go and
    all output ports of `g` become marks. -/
theorem Min11.fix_charge11 {σ : State145} (h : Min11 σ) {g q : Nat} {z : Wire}
    (hgl : g + 1 < σ.c.length) (hL : LinGate11 σ.c g)
    (hop : (σ.c[g].lhs = Wire.gate q ∧ σ.c[g].rhs = z) ∨
      (σ.c[g].rhs = Wire.gate q ∧ σ.c[g].lhs = z))
    (hzq : ∀ k, z = Wire.gate k → k < q) {p : Nat} (hp : p ∈ σ.Fp)
    (ho : lsig11 σ.c g (σ.dir p) = true)
    (e : Bool) (hc : cost11 σ (lsig11 σ.c g) p e ≤ 6) :
    2 + (ports145 σ.c (Wire.gate g) : Int) < cost11 σ (lsig11 σ.c g) p e := by
  have hjl : g < σ.c.length := by omega
  have hwf := h.inst.pre.wf
  have hlin := linGate_boolLinear11 hwf hL
  obtain ⟨a, hfn⟩ : ∃ a, σ.c[g].fn = GateFn.xorLike a := by
    cases hL with
    | mk _ _ a hfn _ _ => exact ⟨a, hfn⟩
  have hwfg := WFFrom_get 0 σ.c hwf g hjl
  have hwl : wireRefOk g σ.c[g].lhs := by simpa using hwfg.1
  have hwr : wireRefOk g σ.c[g].rhs := by simpa using hwfg.2
  have hqg : q < g := by
    rcases hop with ⟨e1, _⟩ | ⟨e1, _⟩
    · rw [e1] at hwl
      simpa [wireRefOk] using hwl
    · rw [e1] at hwr
      simpa [wireRefOk] using hwr
  have hql : q + 1 < σ.c.length := by omega
  have hzc : ∀ b, z ≠ Wire.const b := by
    intro b hz
    rcases hop with ⟨_, e2⟩ | ⟨_, e2⟩
    · exact ((h.operands hjl).1 b).2 (by rw [e2, hz])
    · exact ((h.operands hjl).1 b).1 (by rw [e2, hz])
  have hzcF : isConstW145 z = false := by
    cases hz : z with
    | const b => exact absurd hz (hzc b)
    | inp i => rfl
    | gate k => rfl
  have hzr : ∀ u, z = Wire.inp u → referencesInput σ.c u = true := by
    intro u hu
    refine referencesInput_of_wire σ.c σ.c[g] (List.getElem_mem hjl) u ?_
    rcases hop with ⟨_, e2⟩ | ⟨_, e2⟩
    · exact Or.inr (by rw [e2, hu])
    · exact Or.inl (by rw [e2, hu])
  have hP := sect145_pre h.inst.pre (lsig11 σ.c g) hp e
  have hdom : ∀ y, (sect145 σ (lsig11 σ.c g) p e).Dom y → σ.Dom y ∧ lsig11 σ.c g y = e :=
    fun y hy => (sect145_dom h.inst.pre.chart hlin hp ho e y).mp hy
  obtain ⟨ν, hνdef⟩ : ∃ ν, ν = xor e (gv11 σ.c g (fun _ => false)) := ⟨_, rfl⟩
  have hν : ∀ y, (sect145 σ (lsig11 σ.c g) p e).Dom y → gv11 σ.c g y = ν := fun y hy => by
    rw [hνdef]
    exact gv_cut11 σ.c g (hdom y hy).2
  obtain ⟨s, hs⟩ : ∃ s, ∀ y, (sect145 σ (lsig11 σ.c g) p e).Dom y →
      gv11 σ.c q y = xor (wv11 σ.c y z) s := by
    refine ⟨xor ν a, fun y hy => ?_⟩
    have h1 := hν y hy
    rw [gv_eval11 hwf hjl y, hfn] at h1
    rcases hop with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2] at h1
      have h2 : xor (xor (gv11 σ.c q y) (wv11 σ.c y z)) a = ν := h1
      generalize gv11 σ.c q y = u at h2 ⊢
      generalize wv11 σ.c y z = v at h2 ⊢
      rw [← h2]
      cases u <;> cases v <;> cases a <;> rfl
    · rw [e1, e2] at h1
      have h2 : xor (xor (wv11 σ.c y z) (gv11 σ.c q y)) a = ν := h1
      generalize gv11 σ.c q y = u at h2 ⊢
      generalize wv11 σ.c y z = v at h2 ⊢
      rw [← h2]
      cases u <;> cases v <;> cases a <;> rfl
  have hz' : ∀ k, z = Wire.gate k → k ≤ q := fun k hk => Nat.le_of_lt (hzq k hk)
  have hzne : z ≠ Wire.gate q := fun hz => by
    have := hzq q hz
    omega
  obtain ⟨hwf1, hlen1, hout1, hread1, hcp1, hports1⟩ :=
    elim_move_dom11 σ.c hwf q hql z s (sect145 σ (lsig11 σ.c g) p e).Dom hzq hzr hs
  have hrun : ∀ y, (sect145 σ (lsig11 σ.c g) p e).Dom y →
      runCircuitAux y [] (rewireAndDeleteGate q z s σ.c) = removeAt q (runCircuitAux y [] σ.c) :=
    fun y hy => rewireAndDeleteGate_correct q z s y σ.c hwf (by omega) hz' hzne (hs y hy)
  have hg1 : g - 1 + 1 < (rewireAndDeleteGate q z s σ.c).length := by omega
  obtain ⟨hwf2, hlen2, hout2, hread2, hcp2, hports2⟩ :=
    elim_move_dom11 (rewireAndDeleteGate q z s σ.c) hwf1 (g - 1) hg1 (Wire.const ν) false
      (sect145 σ (lsig11 σ.c g) p e).Dom (fun k hk => absurd hk (fun e => Wire.noConfusion e))
      (fun u hu => absurd hu (fun e => Wire.noConfusion e)) (fun y hy => by
        rw [hrun y hy, removeAt_getD_gt _ _ _ _ hqg]
        simp only [getWire, Bool.xor_false]
        exact hν y hy)
  have hcp0 := h.cp_zero11
  have hcpd1 : cp145 (rewireAndDeleteGate q z s σ.c) = 0 := by
    simp only [hzcF, Bool.false_eq_true, if_false] at hcp1
    omega
  have hcpG1 : cpG145 (rewireAndDeleteGate q z s σ.c)[g - 1] = 0 := by
    have := cpG_le_cp11 (rewireAndDeleteGate q z s σ.c) (g - 1) (by omega)
    omega
  have hgg : g - 1 + 1 = g := by omega
  have hpg : ports145 (rewireAndDeleteGate q z s σ.c) (Wire.gate (g - 1))
      = ports145 σ.c (Wire.gate g) := by
    have := hports1 (g - 1) (by omega)
    rwa [hgg] at this
  have hcpd2 : ports145 σ.c (Wire.gate g)
      ≤ cp145 (rewireAndDeleteGate (g - 1) (Wire.const ν) false (rewireAndDeleteGate q z s σ.c)) := by
    have hc2 : isConstW145 (Wire.const ν) = true := rfl
    simp only [hc2, if_true] at hcp2
    omega
  have hlof : LiveOrFree145
      (rewireAndDeleteGate (g - 1) (Wire.const ν) false (rewireAndDeleteGate q z s σ.c)) := by
    intro m hm
    by_cases hmg : g - 1 ≤ m
    · left
      rw [hports2 m hmg, hports1 (m + 1) (by omega)]
      exact h.live (m + 1 + 1) (by omega)
    · right
      have e2 : (rewireAndDeleteGate (g - 1) (Wire.const ν) false
          (rewireAndDeleteGate q z s σ.c)).take (m + 1)
          = (rewireAndDeleteGate q z s σ.c).take (m + 1) :=
        take_eq_of_getElem145 _ _ (m + 1) (by omega) (by omega)
          (fun k hk hk' hkm => get_lt_rewireAndDeleteGate (g - 1) k (Wire.const ν) false _ hwf1
            (fun k' hk' => absurd hk' (fun e => Wire.noConfusion e)) (by omega) hk hk')
      rw [e2]
      have := cp_take_le145 (rewireAndDeleteGate q z s σ.c) (m + 1)
      omega
  obtain ⟨d3, hwf3, hlive3, hlen3, hout3, hread3, hcp3⟩ :=
    discard11 _ _ rfl hwf2 hlof
  have hrd3 : ∀ i, referencesInput d3 i = true → referencesInput σ.c i = true :=
    fun i hi => hread1 i (hread2 i (hread3 i hi))
  have hc3 : ∀ y, (sect145 σ (lsig11 σ.c g) p e).Dom y →
      circuitOutput d3 y = circuitOutput σ.c y :=
    fun y hy => (hout3 y).trans ((hout2 y hy).trans (hout1 y hy))
  obtain ⟨P', hP'e⟩ : ∃ P' : State145, P' = { sect145 σ (lsig11 σ.c g) p e with c := d3 } :=
    ⟨_, rfl⟩
  have hPre : P'.Pre := by
    rw [hP'e]
    exact ⟨hwf3, hP.Snodup, hP.Renodup, hP.realSub,
      fun i hi => h.inst.pre.covers i (hrd3 i hi), hP.chart, hP.pivotsSub,
      (CorrectOnCoset_iff_pts _ _ _ _ _ _).mpr (fun y hy => (hc3 y hy).trans (hP.output hy))⟩
  have hτ := clean11 hPre [] List.nodup_nil (by simp) (by simp)
  have hFp : (clean145 P').Fp = σ.Fp.erase p := by
    rw [hP'e]
    rfl
  have hdim : (clean145 P').Fp.length + 1 = σ.Fp.length := by
    rw [hFp, List.length_erase_of_mem hp]
    have := List.length_pos_of_mem hp
    omega
  have hphi : phi11 (clean145 P') = phi11 (cut11 σ (lsig11 σ.c g) p e) := by
    rw [hP'e]
    rfl
  unfold cost11 at hc ⊢
  have hcost : phi11 σ - phi11 (clean145 P') ≤ 6 := by
    omega
  obtain ⟨_, _, _, hphi18⟩ := h.size5
  have hlofτ : LiveOrFree145 (clean145 P').c := fun m hm =>
    Or.inl (clean_live11 P' (by rw [hP'e]; exact hlive3) m hm)
  have hm := h.marks hτ.1 (by omega) hlofτ (by omega)
  have hreads : reads145 P' ≤ reads145 σ := by
    rw [hP'e]
    exact reads_mono11 σ hrd3
  have hvP : vWeight37 P' = d3.length + reads145 P' := by
    rw [hP'e]
    rfl
  have hvσ : vWeight37 σ = σ.c.length + reads145 σ := rfl
  have hcpτ : cp145 d3 ≤ cp145 (clean145 P').c := by
    have := cp_sub_ge11 (cleanSub145 P') d3
    have hc' : P'.c = d3 := by rw [hP'e]
    show cp145 d3 ≤ cp145 (subCircuit145 (cleanSub145 P') P'.c)
    rw [hc']
    exact this
  have := hτ.2.2
  omega

theorem Min11.fix_price11 {σ : State145} (h : Min11 σ) {g q : Nat} {z : Wire}
    (hgl : g + 1 < σ.c.length) (hL : LinGate11 σ.c g)
    (hop : (σ.c[g].lhs = Wire.gate q ∧ σ.c[g].rhs = z) ∨
      (σ.c[g].rhs = Wire.gate q ∧ σ.c[g].lhs = z))
    (hzq : ∀ k, z = Wire.gate k → k < q) {p : Nat} (hp : p ∈ σ.Fp)
    (ho : lsig11 σ.c g (σ.dir p) = true)
    (hports : 2 ≤ ports145 σ.c (Wire.gate g)) (e : Bool) :
    4 < cost11 σ (lsig11 σ.c g) p e := by
  by_cases hc : cost11 σ (lsig11 σ.c g) p e ≤ 6
  · have := h.fix_charge11 hgl hL hop hzq hp ho e hc
    omega
  · omega

/-- **Both halves of fixing a linear gate cost exactly six.**  The two prices exceed four, are
    even, and add up to at most twelve. -/
theorem Min11.fix_six11 {σ : State145} (h : Min11 σ) {g q : Nat} {z : Wire}
    (hgl : g + 1 < σ.c.length) (hL : LinGate11 σ.c g)
    (hop : (σ.c[g].lhs = Wire.gate q ∧ σ.c[g].rhs = z) ∨
      (σ.c[g].rhs = Wire.gate q ∧ σ.c[g].lhs = z))
    (hzq : ∀ k, z = Wire.gate k → k < q)
    (hports : 2 ≤ ports145 σ.c (Wire.gate g)) :
    ∃ p ∈ σ.Fp, lsig11 σ.c g (σ.dir p) = true ∧
      ∀ e, cost11 σ (lsig11 σ.c g) p e = 6 := by
  obtain ⟨p, hp, ho⟩ := h.lin_pivot11 (by omega) hL
  refine ⟨p, hp, ho, fun e => ?_⟩
  have h1 := h.fix_price11 hgl hL hop hzq hp ho hports e
  have h2 := h.fix_price11 hgl hL hop hzq hp ho hports (!e)
  have h3 := cost_avg11 h.inst (lsig11 σ.c g) hp e
  have h4 := cost_even11 σ (lsig11 σ.c g) p e
  have h5 := cost_even11 σ (lsig11 σ.c g) p (!e)
  omega
