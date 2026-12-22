import KnuthConjecture.LowerBound.Normal

open ValidateWeightedGENormalization (referencesInput)
open L4R3OutputBypass (flipLastGate WFFrom_flipLastGate circuitOutput_flipLastGate flipLastGate_length)
set_option autoImplicit false

/-- A gate with exactly one constant operand port, which fixes the value of the gate. -/
def Blk11 (g : GateDef) : Prop :=
  cpG145 g = 1 ∧ ∃ a b : Bool,
    (g.lhs = Wire.const a ∧ ∀ v, evalGate g.fn a v = b) ∨
    (g.rhs = Wire.const a ∧ ∀ v, evalGate g.fn v a = b)

theorem blk_value11 {g : GateDef} (h : Blk11 g) :
    ∃ b, ∀ (x : Nat → Bool) (prior : List Bool),
      evalGate g.fn (getWire x prior g.lhs) (getWire x prior g.rhs) = b := by
  obtain ⟨_, a, b, ⟨hl, hv⟩ | ⟨hr, hv⟩⟩ := h
  · exact ⟨b, fun x prior => by rw [hl]; exact hv _⟩
  · exact ⟨b, fun x prior => by rw [hr]; exact hv _⟩

theorem cpG_rewire11 (p : Nat) (z : Wire) (s : Bool) (g : GateDef)
    (hz : isConstW145 z = false) :
    cpG145 (rewireGate p z s g) = cpG145 g := by
  have e1 := isConstW_rewireWire145 p z g.lhs
  have e2 := isConstW_rewireWire145 p z g.rhs
  have hg : cpG145 (rewireGate p z s g)
      = (if isConstW145 (rewireWire p z g.lhs) then 1 else 0)
        + (if isConstW145 (rewireWire p z g.rhs) then 1 else 0) := rfl
  rw [hg]
  unfold cpG145
  simp only [hz, Bool.false_eq_true, ite_false, ite_self] at e1 e2
  omega

theorem blk_shift11 (p : Nat) {g : GateDef} (h : Blk11 g) : Blk11 (shiftGate p g) := by
  obtain ⟨hc, a, b, ⟨hl, hv⟩ | ⟨hr, hv⟩⟩ := h
  · exact ⟨by rw [cpG_shift145]; exact hc, a, b,
      Or.inl ⟨by simp [shiftGate, hl, shiftDownWire], hv⟩⟩
  · exact ⟨by rw [cpG_shift145]; exact hc, a, b,
      Or.inr ⟨by simp [shiftGate, hr, shiftDownWire], hv⟩⟩

theorem blk_rewire11 (p : Nat) (z : Wire) (s : Bool) {g : GateDef} (h : Blk11 g)
    (hz : isConstW145 z = false) : Blk11 (rewireGate p z s g) := by
  obtain ⟨hc, a, b, ⟨hl, hv⟩ | ⟨hr, hv⟩⟩ := h
  · have hne : g.lhs ≠ Wire.gate p := by
      rw [hl]
      exact fun e => Wire.noConfusion e
    refine ⟨by rw [cpG_rewire11 p z s g hz]; exact hc, a, b, Or.inl ⟨?_, ?_⟩⟩
    · show rewireWire p z g.lhs = Wire.const a
      rw [hl]
      rfl
    · intro v
      show evalGate ((if g.rhs = Wire.gate p then absorbXorSecond s else id)
        ((if g.lhs = Wire.gate p then absorbXorFirst s else id) g.fn)) a v = b
      rw [ite_eq_right hne]
      by_cases hr : g.rhs = Wire.gate p
      · rw [ite_eq_left hr]
        show evalGate (absorbXorSecond s g.fn) a v = b
        rw [evalGate_absorbXorSecond]
        exact hv _
      · rw [ite_eq_right hr]
        exact hv v
  · have hne : g.rhs ≠ Wire.gate p := by
      rw [hr]
      exact fun e => Wire.noConfusion e
    refine ⟨by rw [cpG_rewire11 p z s g hz]; exact hc, a, b, Or.inr ⟨?_, ?_⟩⟩
    · show rewireWire p z g.rhs = Wire.const a
      rw [hr]
      rfl
    · intro v
      show evalGate ((if g.rhs = Wire.gate p then absorbXorSecond s else id)
        ((if g.lhs = Wire.gate p then absorbXorFirst s else id) g.fn)) v a = b
      rw [ite_eq_right hne]
      by_cases hl : g.lhs = Wire.gate p
      · rw [ite_eq_left hl]
        show evalGate (absorbXorFirst s g.fn) v a = b
        rw [evalGate_absorbXorFirst]
        exact hv _
      · rw [ite_eq_right hl]
        exact hv v

theorem mem_removeAt11 {α : Type} (x : α) : ∀ (l : List α) (j : Nat) (hj : j < l.length),
    x ∈ l → x ≠ l[j] → x ∈ removeAt j l
  | [], _, h, _, _ => by simp at h
  | a :: rest, 0, _, hx, hne => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact absurd rfl hne
    · exact hx'
  | a :: rest, j + 1, h, hx, hne => by
    have hj : j < rest.length := by simpa using h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_removeAt11 x rest j hj hx' hne)

/-- A bypass keeps every gate at most one constant port. -/
theorem one_bypass11 (c : Circuit) (j : Nat) (z : Wire) (s : Bool) (hz : isConstW145 z = false)
    (hone : ∀ g ∈ c, cpG145 g ≤ 1) : ∀ g ∈ rewireAndDeleteGate j z s c, cpG145 g ≤ 1 := by
  intro g hg
  unfold rewireAndDeleteGate deleteGate at hg
  obtain ⟨g1, hg1, rfl⟩ := List.mem_map.mp hg
  have hg1' := (removeAt_sublist145 j _).subset hg1
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg1'
  rw [cpG_shift145, cpG_rewire11 j z s g0 hz]
  exact hone g0 hg0

/-- A bypass at another gate keeps a blocked gate. -/
theorem blk_bypass11 (c : Circuit) (hwf : WF c) (j : Nat) (hjl : j < c.length) (z : Wire)
    (s : Bool) (hz : isConstW145 z = false) (hnb : ¬ Blk11 c[j]) {g : GateDef} (hg : g ∈ c)
    (hb : Blk11 g) : ∃ g' ∈ rewireAndDeleteGate j z s c, Blk11 g' := by
  have hlen : j < (rewireCircuit j z s c).length := by simpa using hjl
  have hwfj := WFFrom_get 0 c hwf j hjl
  have hwl : wireRefOk j c[j].lhs := by simpa using hwfj.1
  have hwr : wireRefOk j c[j].rhs := by simpa using hwfj.2
  have hgj : (rewireCircuit j z s c)[j] = c[j] := by
    have e : (rewireCircuit j z s c)[j] = rewireGate j z s c[j] := by simp [rewireCircuit]
    rw [e]
    exact rewireGate_eq_self_of_le j j z s c[j] (Nat.le_refl j) hwl hwr
  have hbr : Blk11 (rewireGate j z s g) := blk_rewire11 j z s hb hz
  have hmem : rewireGate j z s g ∈ rewireCircuit j z s c := List.mem_map_of_mem hg
  have hne : rewireGate j z s g ≠ (rewireCircuit j z s c)[j] := by
    rw [hgj]
    intro e
    exact hnb (e ▸ hbr)
  refine ⟨shiftGate j (rewireGate j z s g), ?_, blk_shift11 j hbr⟩
  unfold rewireAndDeleteGate deleteGate
  exact List.mem_map_of_mem (mem_removeAt11 _ _ j hlen hmem hne)

theorem const_step11 (n : Nat) (c : Circuit) (hlen : c.length = n + 1) (hwf : WF c)
    (hlive : LiveOrFree145 c) (hna : ¬ Affine145 (fun x => circuitOutput c x))
    (j : Nat) (hjl : j < c.length) (hj : j + 1 < c.length)
    (hpre : cp145 (c.take j) = 0) (hPj : 1 ≤ cp145 (c.take (j + 1)))
    (h1 : cpG145 c[j] = 1) (z : Wire) (s : Bool) (hzc : isConstW145 z = true)
    (hzk : ∀ k, z = Wire.gate k → k < j)
    (hzin : ∀ u, z = Wire.inp u → c[j].lhs = z ∨ c[j].rhs = z)
    (hval : ∀ x, (runCircuitAux x [] c).getD j false
      = xor (getWire x (runCircuitAux x [] c) z) s) :
    ∃ (c' : Circuit) (t : Bool), WF c' ∧
      (∀ x, circuitOutput c' x = xor (circuitOutput c x) t) ∧
      (∀ i, referencesInput c' i = true → referencesInput c i = true) ∧
      c'.length + cp145 c + 1 ≤ c.length := by
  obtain ⟨hwf1, hlen1, hout1, hread1, hpp1, hcp1, hports1⟩ :=
    elim_move145 c hwf j hj z s hzk hzin hval
  have hr : 1 ≤ ports145 c (Wire.gate j) := by
    rcases hlive j hj with h | h
    · exact h
    · omega
  have hpre1 : (rewireAndDeleteGate j z s c).take j = c.take j :=
    take_eq_of_getElem145 c _ j (by omega) (by omega) (fun q hq hq' hqj => by
      have := get_lt_rewireAndDeleteGate j q z s c hwf
        (fun k hk => by have := hzk k hk; omega) hqj hq hq'
      simpa using this)
  have hlive1 : LiveOrFree145 (rewireAndDeleteGate j z s c) := by
    intro q hq
    by_cases hqj : q < j
    · right
      have h1 := cp_take_mono145 (rewireAndDeleteGate j z s c) (q + 1) j (by omega)
      rw [hpre1] at h1
      omega
    · left
      rw [hports1 q (by omega)]
      rcases hlive (q + 1) (by omega) with h | h
      · exact h
      · exfalso
        have h2 := cp_take_mono145 c (j + 1) (q + 1 + 1) (by omega)
        omega
  have hna1 : ¬ Affine145 (fun x => circuitOutput (rewireAndDeleteGate j z s c) x) := by
    have : (fun x => circuitOutput (rewireAndDeleteGate j z s c) x)
        = (fun x => circuitOutput c x) := funext hout1
    rw [this]
    exact hna
  obtain ⟨c', t, hwf', hout', hread', hineq, hcount⟩ :=
    cascade_both145 n (rewireAndDeleteGate j z s c) (by omega) hwf1 hlive1 hna1
  refine ⟨c', t, hwf', fun x => by rw [hout' x, hout1 x],
    fun i h => hread1 i (hread' i h), ?_⟩
  simp only [hzc, ite_true] at hcp1
  omega

theorem cascade_bonus11 : ∀ (n : Nat) (c : Circuit), c.length = n → WF c → LiveOrFree145 c →
    ¬ Affine145 (fun x => circuitOutput c x) → (∀ g ∈ c, cpG145 g ≤ 1) →
    (∃ g ∈ c, Blk11 g) →
    ∃ (c' : Circuit) (t : Bool), WF c' ∧
      (∀ x, circuitOutput c' x = xor (circuitOutput c x) t) ∧
      (∀ i, referencesInput c' i = true → referencesInput c i = true) ∧
      c'.length + cp145 c + 1 ≤ c.length := by
  intro n
  induction n with
  | zero =>
    intro c hlen _ _ _ _ hw
    obtain ⟨g, hg, _⟩ := hw
    have hc : c = [] := List.eq_nil_of_length_eq_zero hlen
    subst hc
    simp at hg
  | succ n ih =>
    intro c hlen hwf hlive hna hone hw
    obtain ⟨g1, hg1, hb1⟩ := hw
    obtain ⟨k1, hk1, hk1e⟩ := List.getElem_of_mem hg1
    have hbk : Blk11 c[k1] := by rw [hk1e]; exact hb1
    have hPk : 1 ≤ cp145 (c.take (k1 + 1)) := by
      have := cp_take_succ145 c k1 hk1
      have hc1 := hbk.1
      omega
    obtain ⟨j, hPj, hmin⟩ := exists_firstConst145 (fun j => 1 ≤ cp145 (c.take (j + 1)))
      ⟨k1, hPk⟩
    have hjk : j ≤ k1 := by
      rcases Nat.lt_or_ge k1 j with h | h
      · exact absurd hPk (hmin k1 h)
      · exact h
    have hjl : j < c.length := by omega
    have hpre : cp145 (c.take j) = 0 := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        simp [cp145]
      · have h1 := hmin (j - 1) (by omega)
        have e : j - 1 + 1 = j := by omega
        simp only [e] at h1
        omega
    have hgj : 1 ≤ cpG145 c[j] := by
      have := cp_take_succ145 c j hjl
      omega
    by_cases hlast : j + 1 < c.length
    · have h1 : cpG145 c[j] = 1 := by
        have := hone c[j] (List.getElem_mem hjl)
        omega
      by_cases hb0 : Blk11 c[j]
      · obtain ⟨bv, hbv⟩ := blk_value11 hb0
        refine const_step11 n c hlen hwf hlive hna j hjl hlast hpre hPj h1 (Wire.const bv)
          false rfl (fun k hk => absurd hk (fun e => Wire.noConfusion e))
          (fun u hu => absurd hu (fun e => Wire.noConfusion e)) (fun x => ?_)
        rw [runCircuitAux_getD_eq_evalGate c hwf x j hjl]
        refine (hbv x (runCircuitAux x [] c)).trans ?_
        cases bv <;> rfl
      · obtain ⟨z, s, hzk, hzin, hval, hzdisj⟩ := gate_data145 c hwf j hjl hgj
        by_cases hzc : isConstW145 z = true
        · exact const_step11 n c hlen hwf hlive hna j hjl hlast hpre hPj h1 z s hzc hzk hzin
            hval
        · have hzc' : isConstW145 z = false := by simpa using hzc
          obtain ⟨hwf1, hlen1, hout1, hread1, hpp1, hcp1, hports1⟩ :=
            elim_move145 c hwf j hlast z s hzk hzin hval
          have hpre1 : (rewireAndDeleteGate j z s c).take j = c.take j :=
            take_eq_of_getElem145 c _ j (by omega) (by omega) (fun q hq hq' hqj => by
              have := get_lt_rewireAndDeleteGate j q z s c hwf
                (fun k hk => by have := hzk k hk; omega) hqj hq hq'
              simpa using this)
          have hlive1 : LiveOrFree145 (rewireAndDeleteGate j z s c) := by
            intro q hq
            by_cases hqj : q < j
            · right
              have h1 := cp_take_mono145 (rewireAndDeleteGate j z s c) (q + 1) j (by omega)
              rw [hpre1] at h1
              omega
            · left
              rw [hports1 q (by omega)]
              rcases hlive (q + 1) (by omega) with h | h
              · exact h
              · exfalso
                have h2 := cp_take_mono145 c (j + 1) (q + 1 + 1) (by omega)
                omega
          have hna1 : ¬ Affine145 (fun x => circuitOutput (rewireAndDeleteGate j z s c) x) := by
            have : (fun x => circuitOutput (rewireAndDeleteGate j z s c) x)
                = (fun x => circuitOutput c x) := funext hout1
            rw [this]
            exact hna
          obtain ⟨c', t, hwf', hout', hread', hcount⟩ :=
            ih (rewireAndDeleteGate j z s c) (by omega) hwf1 hlive1 hna1
              (one_bypass11 c j z s hzc' hone)
              (blk_bypass11 c hwf j hjl z s hzc' hb0 hg1 hb1)
          refine ⟨c', t, hwf', fun x => by rw [hout' x, hout1 x],
            fun i h => hread1 i (hread' i h), ?_⟩
          simp only [hzc', Bool.false_eq_true, ite_false] at hcp1
          omega
    · exfalso
      have hk : k1 + 1 = c.length := by omega
      obtain ⟨bv, hbv⟩ := blk_value11 hbk
      have hout : ∀ x, circuitOutput c x = bv := by
        intro x
        have h1 : circuitOutput c x = (runCircuitAux x [] c).getD k1 false := by
          unfold circuitOutput
          exact getLastD_eq_getD145 _ k1 (by rw [runCircuitAux_length]; omega) false
        rw [h1, runCircuitAux_getD_eq_evalGate c hwf x k1 hk1]
        exact hbv x _
      exact hna ⟨[], bv, fun x => by show circuitOutput c x = _; rw [hout x]; simp [parityOver]⟩

theorem cascade_bonus_wrap11 (c : Circuit) (hw : WF c) (hl : LiveOrFree145 c)
    (ha : ¬ Affine145 (fun x => circuitOutput c x)) (hone : ∀ g ∈ c, cpG145 g ≤ 1)
    (hwit : ∃ g ∈ c, Blk11 g) :
    ∃ d : Circuit, WF d ∧ (∀ x, circuitOutput d x = circuitOutput c x) ∧
      (∀ i, referencesInput d i = true → referencesInput c i = true) ∧
      d.length + cp145 c + 1 ≤ c.length := by
  obtain ⟨d, t, hw', ho, hr, hg⟩ := cascade_bonus11 c.length c rfl hw hl ha hone hwit
  cases t
  · exact ⟨d, hw', fun x => by simpa using ho x, hr, hg⟩
  · have hn : 0 < d.length := by
      apply Nat.pos_of_ne_zero
      intro hn
      have hd := List.eq_nil_of_length_eq_zero hn
      apply ha
      refine ⟨[], true, fun x => ?_⟩
      have h := ho x
      simp [hd, circuitOutput, runCircuitAux] at h
      simpa [parityOver, circuitOutput] using h
    refine ⟨flipLastGate d, WFFrom_flipLastGate 0 d hw', fun x => ?_,
      fun i hi => hr i (referencesInput_flipLast145 _ _ hi), ?_⟩
    · rw [circuitOutput_flipLastGate d x hn, ho x]
      simp
    · rwa [flipLastGate_length]

theorem Inst11.cascade_bonus {τ : State145} (ht : Inst11 τ) (hl : LiveOrFree145 τ.c)
    (hp : 10 < phi11 τ) (hone : ∀ g ∈ τ.c, cpG145 g ≤ 1) (hwit : ∃ g ∈ τ.c, Blk11 g) :
    ∃ d : Circuit, Inst11 { τ with c := d } ∧
      vWeight37 { τ with c := d } + cp145 τ.c + 1 ≤ vWeight37 τ := by
  obtain ⟨d, hw, ho, hr, hg⟩ :=
    cascade_bonus_wrap11 τ.c ht.pre.wf hl (ht.not_affine hp) hone hwit
  have hrd := reads_mono11 τ hr
  refine ⟨d, ht.replace hw (fun x _ => ho x) (fun i hi => ht.pre.covers i (hr i hi)), ?_⟩
  unfold vWeight37
  show d.length + reads145 { τ with c := d } + cp145 τ.c + 1 ≤ τ.c.length + reads145 τ
  omega

/-- `Min11.marks` with the bonus for blocking. -/
theorem Min11.marks_bonus {σ τ : State145} (h : Min11 σ) (ht : Inst11 τ)
    (hf : τ.Fp.length < σ.Fp.length) (hl : LiveOrFree145 τ.c) (hp : 10 < phi11 τ)
    (hone : ∀ g ∈ τ.c, cpG145 g ≤ 1) (hwit : ∃ g ∈ τ.c, Blk11 g) :
    (vWeight37 σ : Int) - vWeight37 τ + cp145 τ.c + 1 < phi11 σ - phi11 τ := by
  obtain ⟨d, hd, hwt⟩ := ht.cascade_bonus hl hp hone hwit
  have hc := h.loss hd hf
  have he : phi11 { τ with c := d } = phi11 τ := rfl
  omega

/-- `Min11.fixings` with the bonus for blocking. -/
theorem Min11.fixings_bonus {σ P : State145} (h : Min11 σ) (hP : P.Pre) (hc : P.c = σ.c)
    (hs : P.S = σ.S) (hf : P.Fp.length < σ.Fp.length) (hp : 10 < phi11 (clean145 P))
    (K : List Nat) (hk : K.Nodup) (hr : ∀ i ∈ K, referencesInput σ.c i = true)
    (hz : ∀ i ∈ K, zeroCol145 P.Fp P.dir i = true)
    (hone : ∀ g ∈ (clean145 P).c, cpG145 g ≤ 1) (hwit : ∃ g ∈ (clean145 P).c, Blk11 g) :
    (K.length : Int) + pk145 K σ.c + 1 < phi11 σ - phi11 (clean145 P) := by
  have hr' : ∀ i ∈ K, referencesInput P.c i = true := hc.symm ▸ hr
  obtain ⟨ht, _, hw⟩ := clean11 hP K hk hr' hz
  have hl := clean_live11 P (by rw [hc]; exact h.live)
  have hm := h.marks_bonus ht hf (fun q hq => .inl (hl q hq)) hp hone hwit
  have hρ : ∀ i ∈ K, (cleanSub145 P i).1 = none := by
    intro i hi
    simp [cleanSub145, hP.covers i (hr' i hi), hz i hi]
  have hcp : pk145 K P.c ≤ cp145 (clean145 P).c := pk_le_cp_sub145 _ K hρ P.c
  rw [hc] at hcp
  have hw' : vWeight37 P = vWeight37 σ := by simp only [vWeight37, reads145, hc, hs]
  omega

theorem pdir11 (dir : Nat → Nat → Bool) (i p q k : Nat) :
    pivotDirection (input11 i) dir p q k
      = (if dir q i = true then xor (dir q k) (dir p k) else dir q k) := by
  by_cases h : dir q i = true
  · simp [pivotDirection, input11, h, xorDir]
  · simp [pivotDirection, input11, h]

/-- After fixing the input `i` along the pivot `p`, no other coordinate of an instance has a
    zero form: two different forms stay different, and a nonzero form stays nonzero. -/
theorem zero_only11 {σ : State145} (hi : Inst11 σ) {i p : Nat} (hiS : i ∈ σ.S)
    (hpi : σ.dir p i = true) {k : Nat} (hkS : k ∈ σ.S)
    (hz : zeroCol145 (σ.Fp.erase p) (pivotDirection (input11 i) σ.dir p) k = true) :
    k = i := by
  apply Classical.byContradiction
  intro hki
  rw [zeroCol_true145] at hz
  have hq : ∀ q ∈ σ.Fp, q ≠ p →
      (if σ.dir q i = true then xor (σ.dir q k) (σ.dir p k) else σ.dir q k) = false := by
    intro q hqF hqp
    have h0 := hz q ((List.mem_erase_of_ne hqp).mpr hqF)
    rw [pdir11] at h0
    exact h0
  cases hB : σ.dir p k with
  | false =>
    obtain ⟨q, hqF, hqk⟩ := hi.nonzero k hkS
    by_cases hqp : q = p
    · rw [hqp, hB] at hqk
      exact Bool.noConfusion hqk
    · have h1 := hq q hqF hqp
      by_cases hqi : σ.dir q i = true
      · rw [ite_eq_left hqi, hB, Bool.xor_false] at h1
        rw [h1] at hqk
        exact Bool.noConfusion hqk
      · rw [ite_eq_right hqi] at h1
        rw [h1] at hqk
        exact Bool.noConfusion hqk
  | true =>
    obtain ⟨q, hqF, hqne⟩ := hi.distinct k hkS i hiS hki
    apply hqne
    by_cases hqp : q = p
    · rw [hqp, hB, hpi]
    · have h1 := hq q hqF hqp
      by_cases hqi : σ.dir q i = true
      · rw [ite_eq_left hqi, hB] at h1
        rw [hqi]
        cases hc : σ.dir q k
        · rw [hc] at h1
          exact absurd h1 (by decide)
        · rfl
      · rw [ite_eq_right hqi] at h1
        rw [h1]
        cases hc : σ.dir q i
        · rfl
        · exact absurd hc hqi

theorem sub_inp11 {σ : State145} {i p : Nat} (hiS : i ∈ σ.S) (hpi : σ.dir p i = true)
    (bb : Bool) :
    cleanSub145 (sect145 σ (input11 i) p bb) i = (none, bb) := by
  have hz := cut_zero11 hpi
  have hx0 : pivotBase (input11 i) σ.dir p bb σ.x0 i = bb :=
    pivotBase_on_hyperplane (coordinateEvaluation_boolLinear i) σ.dir p hpi bb σ.x0
  simp [cleanSub145, sect145, hiS, hz, hx0]

theorem subWire_inp11 {σ : State145} {i p : Nat} (hiS : i ∈ σ.S) (hpi : σ.dir p i = true)
    (bb : Bool) :
    subWire145 (cleanSub145 (sect145 σ (input11 i) p bb)) (Wire.inp i) = Wire.const bb := by
  simp [subWire145, sub_inp11 hiS hpi bb]

theorem negWire_inp11 {σ : State145} {i p : Nat} (hiS : i ∈ σ.S) (hpi : σ.dir p i = true)
    (bb : Bool) :
    negWire145 (cleanSub145 (sect145 σ (input11 i) p bb)) (Wire.inp i) = false := by
  simp [negWire145, sub_inp11 hiS hpi bb]

theorem isConst_sub11 {σ : State145} (hi : Inst11 σ) {i p : Nat} (hiS : i ∈ σ.S)
    (hpi : σ.dir p i = true) (bb : Bool) {w : Wire}
    (hw : ∀ b, w ≠ Wire.const b) :
    isConstW145 (subWire145 (cleanSub145 (sect145 σ (input11 i) p bb)) w) = true
      ↔ w = Wire.inp i := by
  constructor
  · intro h
    cases w with
    | const b => exact absurd rfl (hw b)
    | gate q => simp [subWire145, isConstW145] at h
    | inp k =>
      by_cases hkS : k ∈ σ.S
      · by_cases hz : zeroCol145 (σ.Fp.erase p) (pivotDirection (input11 i) σ.dir p) k = true
        · rw [zero_only11 hi hiS hpi hkS hz]
        · exfalso
          simp [subWire145, cleanSub145, sect145, hkS, hz, isConstW145] at h
      · exfalso
        simp [subWire145, cleanSub145, sect145, hkS, isConstW145] at h
  · intro h
    rw [h, subWire_inp11 hiS hpi bb]
    rfl

/-- The constant ports after fixing the input `i`: exactly the ports that read `i`. -/
theorem cpG_sub11 {σ : State145} (hi : Inst11 σ) {i p : Nat} (hiS : i ∈ σ.S)
    (hpi : σ.dir p i = true) (bb : Bool) {g : GateDef}
    (hg : ∀ b, g.lhs ≠ Wire.const b ∧ g.rhs ≠ Wire.const b) :
    cpG145 (subGate145 (cleanSub145 (sect145 σ (input11 i) p bb)) g)
      = (if g.lhs = Wire.inp i then 1 else 0) + (if g.rhs = Wire.inp i then 1 else 0) := by
  have h1 := isConst_sub11 hi hiS hpi bb (w := g.lhs) (fun b => (hg b).1)
  have h2 := isConst_sub11 hi hiS hpi bb (w := g.rhs) (fun b => (hg b).2)
  show (if isConstW145 (subWire145 _ g.lhs) then 1 else 0)
      + (if isConstW145 (subWire145 _ g.rhs) then 1 else 0) = _
  by_cases e1 : g.lhs = Wire.inp i <;> by_cases e2 : g.rhs = Wire.inp i
  · rw [ite_eq_left (h1.mpr e1), ite_eq_left (h2.mpr e2), ite_eq_left e1, ite_eq_left e2]
  · rw [ite_eq_left (h1.mpr e1), ite_eq_right (fun h => e2 (h2.mp h)), ite_eq_left e1, ite_eq_right e2]
  · rw [ite_eq_right (fun h => e1 (h1.mp h)), ite_eq_left (h2.mpr e2), ite_eq_right e1, ite_eq_left e2]
  · rw [ite_eq_right (fun h => e1 (h1.mp h)), ite_eq_right (fun h => e2 (h2.mp h)), ite_eq_right e1,
      ite_eq_right e2]

/-- A gate that the input `i` blocks becomes a blocked gate with one constant port. -/
theorem blk_sub11 {σ : State145} (hi : Inst11 σ) {i p : Nat} (hiS : i ∈ σ.S)
    (hpi : σ.dir p i = true) (bb c0 : Bool) {g : GateDef}
    (hg : ∀ b, g.lhs ≠ Wire.const b ∧ g.rhs ≠ Wire.const b) (hne : g.lhs ≠ g.rhs)
    (hblk : (g.lhs = Wire.inp i ∧ ∀ v, evalGate g.fn bb v = c0) ∨
            (g.rhs = Wire.inp i ∧ ∀ v, evalGate g.fn v bb = c0)) :
    Blk11 (subGate145 (cleanSub145 (sect145 σ (input11 i) p bb)) g) := by
  have hcp := cpG_sub11 hi hiS hpi bb hg
  have hsub := subWire_inp11 hiS hpi bb
  have hneg := negWire_inp11 hiS hpi bb
  rcases hblk with ⟨hl, hv⟩ | ⟨hr, hv⟩
  · have e1 : (if g.lhs = Wire.inp i then 1 else 0) = 1 := ite_eq_left hl
    have e2 : (if g.rhs = Wire.inp i then 1 else 0) = 0 :=
      ite_eq_right (fun e => hne (hl.trans e.symm))
    refine ⟨by omega, bb, c0, Or.inl ⟨?_, ?_⟩⟩
    · show subWire145 _ g.lhs = Wire.const bb
      rw [hl]
      exact hsub
    · intro v
      show evalGate (flipFn145 g.fn (negWire145 _ g.lhs) (negWire145 _ g.rhs)) bb v = c0
      rw [evalGate_flip145, hl, hneg, Bool.xor_false]
      exact hv _
  · have e1 : (if g.rhs = Wire.inp i then 1 else 0) = 1 := ite_eq_left hr
    have e2 : (if g.lhs = Wire.inp i then 1 else 0) = 0 :=
      ite_eq_right (fun e => hne (e.trans hr.symm))
    refine ⟨by omega, bb, c0, Or.inr ⟨?_, ?_⟩⟩
    · show subWire145 _ g.rhs = Wire.const bb
      rw [hr]
      exact hsub
    · intro v
      show evalGate (flipFn145 g.fn (negWire145 _ g.lhs) (negWire145 _ g.rhs)) v bb = c0
      rw [evalGate_flip145, hr, hneg, Bool.xor_false]
      exact hv _

/-- **Case 3** (and its generalization to an input of any outdegree at least two): an input
    `x_i` read at least twice that blocks a gate (fixing `x_i = bb` makes the gate constant)
    does not occur in a minimum counterexample. Fixing `x_i = bb` costs `4` (Cases 1 and 2); the
    input, its two marks and the bonus for blocking give `1 + 2 + 1`. -/
theorem Min11.blocked {σ : State145} (h : Min11 σ) {i j : Nat} (hjl : j < σ.c.length)
    (bb c0 : Bool)
    (hblk : (σ.c[j].lhs = Wire.inp i ∧ ∀ v, evalGate σ.c[j].fn bb v = c0) ∨
            (σ.c[j].rhs = Wire.inp i ∧ ∀ v, evalGate σ.c[j].fn v bb = c0))
    (hports : 2 ≤ ports145 σ.c (Wire.inp i)) : False := by
  have hread : σ.c[j].lhs = Wire.inp i ∨ σ.c[j].rhs = Wire.inp i :=
    hblk.imp (fun e => e.1) (fun e => e.1)
  have hr : referencesInput σ.c i = true :=
    referencesInput_of_wire σ.c σ.c[j] (List.getElem_mem hjl) i hread
  have hiS : i ∈ σ.S := h.inst.pre.covers i hr
  obtain ⟨p, hp, ho⟩ := h.inst.nonzero i hiS
  have hcost := (h.input hr hp ho bb).1
  have hdim := cut_dim11 (input11 i) hp bb
  have hphi := h.size.2.2.2
  unfold cost11 at hcost
  have hone : ∀ g' ∈ (clean145 (sect145 σ (input11 i) p bb)).c, cpG145 g' ≤ 1 := by
    intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hg
    have hjσ : j' < σ.c.length := hj'
    have hop := h.operands hjσ
    show cpG145 (subGate145 (cleanSub145 (sect145 σ (input11 i) p bb)) σ.c[j']) ≤ 1
    rw [cpG_sub11 h.inst hiS ho bb hop.1]
    by_cases e1 : σ.c[j'].lhs = Wire.inp i
    · have e2 : σ.c[j'].rhs ≠ Wire.inp i := fun e => hop.2 (e1.trans e.symm)
      simp [e1, e2]
    · by_cases e2 : σ.c[j'].rhs = Wire.inp i <;> simp [e1, e2]
  have hwit : ∃ g ∈ (clean145 (sect145 σ (input11 i) p bb)).c, Blk11 g := by
    have hop := h.operands hjl
    exact ⟨subGate145 (cleanSub145 (sect145 σ (input11 i) p bb)) σ.c[j],
      List.mem_map_of_mem (List.getElem_mem hjl),
      blk_sub11 h.inst hiS ho bb c0 hop.1 hop.2 hblk⟩
  have key := h.fixings_bonus (sect145_pre h.inst.pre (input11 i) hp bb) rfl rfl
    (show (cut11 σ (input11 i) p bb).Fp.length < σ.Fp.length by omega)
    (show 10 < phi11 (cut11 σ (input11 i) p bb) by omega) [i] (by simp) (by simpa using hr)
    (by
      intro j hj
      rw [List.mem_singleton.mp hj]
      exact cut_zero11 ho) hone hwit
  rw [pk_cons_inp145 i [] (by simp), List.length_singleton] at key
  change _ < phi11 σ - phi11 (cut11 σ (input11 i) p bb) at key
  omega

/-- Case 3 for an AND: an input of outdegree at least two that feeds an AND gate. -/
theorem Min11.case3 {σ : State145} (h : Min11 σ) {i j : Nat} (hjl : j < σ.c.length)
    (a b c0 : Bool) (hfn : σ.c[j].fn = GateFn.andLike a b c0)
    (hread : σ.c[j].lhs = Wire.inp i ∨ σ.c[j].rhs = Wire.inp i)
    (hports : 2 ≤ ports145 σ.c (Wire.inp i)) : False := by
  rcases hread with hl | hr
  · refine h.blocked hjl a c0 (Or.inl ⟨hl, fun v => ?_⟩) hports
    rw [hfn]
    cases a <;> cases b <;> cases c0 <;> cases v <;> rfl
  · refine h.blocked hjl b c0 (Or.inr ⟨hr, fun v => ?_⟩) hports
    rw [hfn]
    cases a <;> cases b <;> cases c0 <;> cases v <;> rfl
