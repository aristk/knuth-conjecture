import KnuthConjecture.Charts.V14over5Equation
import KnuthConjecture.Small.L4R3OutputBypass

open ValidateWeightedGENormalization (referencesInput referencesInput_deleteGate_imp)
open L4R3OutputBypass (flipLastGate flipGateDef flipGateFn flipLastGate_length WFFrom_flipLastGate circuitOutput_flipLastGate)

/-- A constant wire. -/
def isConstW145 : Wire → Bool
  | .const _ => true
  | _ => false

/-- A raw input wire. -/
def isInpW145 : Wire → Bool
  | .inp _ => true
  | _ => false

/-- The number of constant operand ports of a gate. -/
def cpG145 (g : GateDef) : Nat :=
  (if isConstW145 g.lhs then 1 else 0) + (if isConstW145 g.rhs then 1 else 0)

/-- The number of raw input operand ports of a gate. -/
def ipG145 (g : GateDef) : Nat :=
  (if isInpW145 g.lhs then 1 else 0) + (if isInpW145 g.rhs then 1 else 0)

/-- The number of constant operand ports of a circuit. -/
def cp145 (c : Circuit) : Nat := (c.map cpG145).sum

theorem cp_cons145 (g : GateDef) (t : Circuit) : cp145 (g :: t) = cpG145 g + cp145 t := by
  simp [cp145]

theorem cp_ip_wire145 (w : Wire) :
    (if isConstW145 w then 1 else 0) + (if isInpW145 w then 1 else 0) ≤ 1 := by
  cases w <;> simp [isConstW145, isInpW145]

/-- A gate has at most two operand ports, constant or raw. -/
theorem cpG_ipG_le145 (g : GateDef) : cpG145 g + ipG145 g ≤ 2 := by
  have h1 := cp_ip_wire145 g.lhs
  have h2 := cp_ip_wire145 g.rhs
  unfold cpG145 ipG145
  omega

theorem isConstW_shift145 (j : Nat) (w : Wire) :
    isConstW145 (shiftDownWire j w) = isConstW145 w := by
  cases w with
  | inp k => rfl
  | const b => rfl
  | gate i =>
    simp only [shiftDownWire]
    split <;> rfl

theorem cpG_shift145 (j : Nat) (g : GateDef) : cpG145 (shiftGate j g) = cpG145 g := by
  simp [cpG145, shiftGate, isConstW_shift145]

theorem cp_map_shift145 (j : Nat) : ∀ c : Circuit, cp145 (c.map (shiftGate j)) = cp145 c
  | [] => rfl
  | g :: t => by
    rw [List.map_cons, cp_cons145, cp_cons145, cp_map_shift145 j t, cpG_shift145]

theorem cp_removeAt145 : ∀ (c : Circuit) (j : Nat) (hj : j < c.length),
    cp145 c = cp145 (removeAt j c) + cpG145 c[j]
  | [], _, h => by simp at h
  | g :: t, 0, _ => by
    show cp145 (g :: t) = cp145 t + cpG145 g
    rw [cp_cons145]
    omega
  | g :: t, j + 1, h => by
    have hj : j < t.length := by simpa using h
    show cp145 (g :: t) = cp145 (g :: removeAt j t) + cpG145 t[j]
    rw [cp_cons145, cp_cons145, cp_removeAt145 t j hj]
    omega

/-- Deleting a gate removes exactly its constant ports. -/
theorem cp_deleteGate145 (j : Nat) (c : Circuit) (hj : j < c.length) :
    cp145 (deleteGate j c) + cpG145 c[j] = cp145 c := by
  unfold deleteGate
  rw [cp_map_shift145, cp_removeAt145 c j hj]

theorem isConstW_rewireWire145 (p : Nat) (z : Wire) (w : Wire) :
    (if isConstW145 (rewireWire p z w) then 1 else 0)
      = (if isConstW145 w then 1 else 0)
        + (if w = Wire.gate p then (if isConstW145 z then 1 else 0) else 0) := by
  by_cases h : w = Wire.gate p
  · rw [rewireWire_eq_of p z w h, ite_eq_left h]
    subst h
    simp [isConstW145]
  · rw [rewireWire_eq_self p z w h, ite_eq_right h]
    omega

theorem cp_rewireCircuit145 (p : Nat) (z : Wire) (s : Bool) : ∀ c : Circuit,
    cp145 (rewireCircuit p z s c)
      = cp145 c + (if isConstW145 z then ports145 c (Wire.gate p) else 0)
  | [] => by simp [rewireCircuit, cp145, ports145]
  | g :: t => by
    have ih := cp_rewireCircuit145 p z s t
    have h1 : rewireCircuit p z s (g :: t) = rewireGate p z s g :: rewireCircuit p z s t := rfl
    have e1 := isConstW_rewireWire145 p z g.lhs
    have e2 := isConstW_rewireWire145 p z g.rhs
    have hg : cpG145 (rewireGate p z s g)
        = (if isConstW145 (rewireWire p z g.lhs) then 1 else 0)
          + (if isConstW145 (rewireWire p z g.rhs) then 1 else 0) := rfl
    rw [h1, cp_cons145, cp_cons145, ports_cons145, ih, hg]
    unfold cpG145
    cases hzc : isConstW145 z
    · simp only [hzc, Bool.false_eq_true, ite_false, ite_self] at e1 e2 ⊢
      omega
    · simp only [hzc, ite_true] at e1 e2 ⊢
      omega

theorem ports_rewire_ne145 (p : Nat) (z : Wire) (s : Bool) (w : Wire) (hwp : w ≠ Wire.gate p)
    (hwz : w ≠ z) : ∀ c : Circuit, ports145 (rewireCircuit p z s c) w = ports145 c w
  | [] => rfl
  | g :: t => by
    have h1 : rewireCircuit p z s (g :: t) = rewireGate p z s g :: rewireCircuit p z s t := rfl
    have hside : ∀ u : Wire,
        (if rewireWire p z u = w then 1 else 0) = (if u = w then 1 else 0 : Nat) := by
      intro u
      by_cases hu : u = Wire.gate p
      · rw [rewireWire_eq_of p z u hu]
        have h2 : ¬ (u = w) := by
          rw [hu]
          exact fun h => hwp h.symm
        have h3 : ¬ (z = w) := fun h => hwz h.symm
        simp [h2, h3]
      · rw [rewireWire_eq_self p z u hu]
    rw [h1, ports_cons145, ports_cons145, ports_rewire_ne145 p z s w hwp hwz t]
    show ((if rewireWire p z g.lhs = w then 1 else 0) + (if rewireWire p z g.rhs = w then 1 else 0))
      + ports145 t w = _
    rw [hside, hside]

theorem ports_rewire_self145 (p : Nat) (z : Wire) (s : Bool) (hzp : z ≠ Wire.gate p) :
    ∀ c : Circuit,
      ports145 (rewireCircuit p z s c) z = ports145 c z + ports145 c (Wire.gate p)
  | [] => rfl
  | g :: t => by
    have ih := ports_rewire_self145 p z s hzp t
    have hside : ∀ u : Wire, (if rewireWire p z u = z then 1 else 0)
        = (if u = z then 1 else 0) + (if u = Wire.gate p then 1 else 0 : Nat) := by
      intro u
      by_cases hu : u = Wire.gate p
      · rw [rewireWire_eq_of p z u hu]
        subst hu
        simp [Ne.symm hzp]
      · rw [rewireWire_eq_self p z u hu]
        simp [hu]
    have e1 : ports145 (rewireCircuit p z s (g :: t)) z
        = ((if rewireWire p z g.lhs = z then 1 else 0)
          + (if rewireWire p z g.rhs = z then 1 else 0)) + ports145 (rewireCircuit p z s t) z :=
      ports_cons145 (rewireGate p z s g) (rewireCircuit p z s t) z
    rw [e1, ports_cons145 g t z, ports_cons145 g t (Wire.gate p), hside g.lhs, hside g.rhs, ih]
    omega

theorem ports_of_noRefTo145 (j : Nat) : ∀ c : Circuit, noRefTo j c → ports145 c (Wire.gate j) = 0
  | [], _ => rfl
  | g :: t, h => by
    obtain ⟨h1, h2, h3⟩ := h
    rw [ports_cons145, ite_eq_right h1, ite_eq_right h2, ports_of_noRefTo145 j t h3]

theorem ports_map_shift_gate145 (j q : Nat) (hjq : j ≤ q) : ∀ L : Circuit, noRefTo j L →
    ports145 (L.map (shiftGate j)) (Wire.gate q) = ports145 L (Wire.gate (q + 1))
  | [], _ => rfl
  | g :: t, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have hside : ∀ w : Wire, w ≠ Wire.gate j →
        (if shiftDownWire j w = Wire.gate q then 1 else 0)
          = (if w = Wire.gate (q + 1) then 1 else 0 : Nat) := by
      intro w hw
      cases w with
      | inp k => simp [shiftDownWire]
      | const b => simp [shiftDownWire]
      | gate i =>
        have hij : i ≠ j := fun e => hw (by rw [e])
        by_cases hi : i > j
        · have hs : shiftDownWire j (Wire.gate i) = Wire.gate (i - 1) := by
            simp [shiftDownWire, hi]
          rw [hs]
          by_cases e : i = q + 1
          · subst e
            simp
          · have h4 : ¬ (i - 1 = q) := by omega
            simp [h4, e]
        · have hs : shiftDownWire j (Wire.gate i) = Wire.gate i := by
            simp [shiftDownWire, hi]
          rw [hs]
          have h4 : i ≠ q := by omega
          have h5 : i ≠ q + 1 := by omega
          simp [h4, h5]
    rw [List.map_cons, ports_cons145, ports_cons145, ports_map_shift_gate145 j q hjq t h3]
    show ((if shiftDownWire j g.lhs = Wire.gate q then 1 else 0)
      + (if shiftDownWire j g.rhs = Wire.gate q then 1 else 0)) + _ = _
    rw [hside g.lhs h1, hside g.rhs h2]

/-- The readers of a gate above the deleted one are the readers of its successor. -/
theorem ports_deleteGate_above145 (j q : Nat) (d : Circuit) (hj : j < d.length) (hjq : j ≤ q)
    (hno : ports145 d (Wire.gate j) = 0)
    (hne1 : d[j].lhs ≠ Wire.gate (q + 1)) (hne2 : d[j].rhs ≠ Wire.gate (q + 1)) :
    ports145 (deleteGate j d) (Wire.gate q) = ports145 d (Wire.gate (q + 1)) := by
  have h1 := ports_removeAt_eq145 (Wire.gate j) d j hj
  have h2 := ports_removeAt_eq145 (Wire.gate (q + 1)) d j hj
  have hno' : noRefTo j (removeAt j d) := noRefTo_of_ports145 j _ (by omega)
  unfold deleteGate
  rw [ports_map_shift_gate145 j q hjq _ hno']
  rw [ite_eq_right hne1, ite_eq_right hne2] at h2
  omega

/-- Rewiring the readers of a gate onto a wire `z` creates no private pair, as long as `z`, if a
    raw input, is read by some gate already (the rewired readers then make it read at least
    twice). -/
theorem privPairB_rewire145 (p : Nat) (z : Wire) (s : Bool) (c : Circuit) (hzp : z ≠ Wire.gate p)
    (hz : ∀ u, z = Wire.inp u → 1 ≤ ports145 c z) (g : GateDef) (hg : g ∈ c)
    (h : privPairB145 (rewireCircuit p z s c) (rewireGate p z s g) = true) :
    privPairB145 c g = true := by
  obtain ⟨a, b, d, u, v, hfn, hl, hr, huv, hu, hv⟩ := privPairB_unpack145 _ _ h
  have hl' : rewireWire p z g.lhs = Wire.inp u := hl
  have hr' : rewireWire p z g.rhs = Wire.inp v := hr
  have hmono : ∀ w : Wire, w ≠ Wire.gate p →
      ports145 c w ≤ ports145 (rewireCircuit p z s c) w := by
    intro w hw
    by_cases hwz : w = z
    · rw [hwz, ports_rewire_self145 p z s hzp c]
      omega
    · rw [ports_rewire_ne145 p z s w hw hwz c]
      exact Nat.le_refl _
  have hgl : g.lhs = Wire.inp u := by
    by_cases e : g.lhs = Wire.gate p
    · exfalso
      rw [rewireWire_eq_of p z g.lhs e] at hl'
      subst hl'
      have h1 := hz u rfl
      have h2 := one_le_ports145 hg (Or.inl e)
      have h3 := ports_rewire_self145 p (Wire.inp u) s hzp c
      omega
    · rwa [rewireWire_eq_self p z g.lhs e] at hl'
  have hgr : g.rhs = Wire.inp v := by
    by_cases e : g.rhs = Wire.gate p
    · exfalso
      rw [rewireWire_eq_of p z g.rhs e] at hr'
      subst hr'
      have h1 := hz v rfl
      have h2 := one_le_ports145 hg (Or.inr e)
      have h3 := ports_rewire_self145 p (Wire.inp v) s hzp c
      omega
    · rwa [rewireWire_eq_self p z g.rhs e] at hr'
  have hgf : g.fn = GateFn.andLike a b d := by
    have e : (rewireGate p z s g).fn = g.fn := by
      have hl2 : g.lhs ≠ Wire.gate p := by rw [hgl]; exact fun e => Wire.noConfusion e
      have hr2 : g.rhs ≠ Wire.gate p := by rw [hgr]; exact fun e => Wire.noConfusion e
      simp [rewireGate, hl2, hr2]
    rw [← e]
    exact hfn
  have hcu : ports145 c (Wire.inp u) = 1 := by
    have h1 := hmono (Wire.inp u) (fun e => Wire.noConfusion e)
    have h2 := one_le_ports145 hg (Or.inl hgl)
    omega
  have hcv : ports145 c (Wire.inp v) = 1 := by
    have h1 := hmono (Wire.inp v) (fun e => Wire.noConfusion e)
    have h2 := one_le_ports145 hg (Or.inr hgr)
    omega
  simp [privPairB145, hgf, hgl, hgr, huv, hcu, hcv]

theorem privPairs_rewireCircuit145 (p : Nat) (z : Wire) (s : Bool) (c : Circuit)
    (hzp : z ≠ Wire.gate p) (hz : ∀ u, z = Wire.inp u → 1 ≤ ports145 c z) :
    privPairs145 (rewireCircuit p z s c) ≤ privPairs145 c := by
  unfold privPairs145
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  have : (rewireCircuit p z s c).countP (privPairB145 (rewireCircuit p z s c))
      = c.countP (privPairB145 (rewireCircuit p z s c) ∘ rewireGate p z s) := by
    rw [← List.countP_map]
    rfl
  rw [this]
  exact List.countP_mono_left (fun g hg h => privPairB_rewire145 p z s c hzp hz g hg h)

/-- Deleting a gate creates private pairs only at its raw input operands: at most one for each. -/
theorem privPairs_deleteGate_ip145 (j : Nat) (c : Circuit) (hj : j < c.length) :
    privPairs145 (deleteGate j c) ≤ privPairs145 c + ipG145 c[j] := by
  have hbound : ∀ w : Wire, (removeAt j c).countP (fun g =>
      decide (isInpW145 w = true ∧ (g.lhs = w ∨ g.rhs = w) ∧ ports145 (removeAt j c) w = 1))
        ≤ (if isInpW145 w then 1 else 0) := by
    intro w
    by_cases hw : isInpW145 w = true
    · rw [ite_eq_left hw, List.countP_eq_length_filter]
      by_cases h : ports145 (removeAt j c) w = 1
      · have e : (removeAt j c).filter (fun g =>
              decide (isInpW145 w = true ∧ (g.lhs = w ∨ g.rhs = w) ∧
                ports145 (removeAt j c) w = 1))
            = (removeAt j c).filter (fun g => decide (g.lhs = w ∨ g.rhs = w)) :=
          List.filter_congr (fun g _ => by simp [hw, h])
        rw [e]
        exact Nat.le_trans (ports_filter_le145 w _) (Nat.le_of_eq h)
      · rw [List.filter_eq_nil_iff.mpr (fun g _ => by simp [h])]
        exact Nat.zero_le _
    · rw [ite_eq_right hw, List.countP_eq_length_filter]
      rw [List.filter_eq_nil_iff.mpr (fun g _ => by simp [hw])]
      exact Nat.le_refl _
  have e : privPairs145 (deleteGate j c)
      = (removeAt j c).countP (privPairB145 (deleteGate j c)) := by
    unfold privPairs145
    rw [← List.countP_eq_length_filter]
    show ((removeAt j c).map (shiftGate j)).countP (privPairB145 (deleteGate j c)) = _
    rw [List.countP_map]
    exact List.countP_congr (fun g _ => by
      show privPairB145 (deleteGate j c) (shiftGate j g) = true
        ↔ privPairB145 (deleteGate j c) g = true
      rw [privPairB_shift145])
  have hsub : ∀ g ∈ removeAt j c, privPairB145 (deleteGate j c) g = true →
      privPairB145 c g = true ∨
      decide (isInpW145 c[j].lhs = true ∧ (g.lhs = c[j].lhs ∨ g.rhs = c[j].lhs) ∧
        ports145 (removeAt j c) c[j].lhs = 1) = true ∨
      decide (isInpW145 c[j].rhs = true ∧ (g.lhs = c[j].rhs ∨ g.rhs = c[j].rhs) ∧
        ports145 (removeAt j c) c[j].rhs = 1) = true := by
    intro g _ h
    obtain ⟨a, b, d, u, v, hfn, hl, hr, huv, hu, hv⟩ := privPairB_unpack145 _ g h
    have hu' : ports145 (removeAt j c) (Wire.inp u) = 1 :=
      (ports_map_shift145 j u (removeAt j c)).symm.trans hu
    have hv' : ports145 (removeAt j c) (Wire.inp v) = 1 :=
      (ports_map_shift145 j v (removeAt j c)).symm.trans hv
    have use : ∀ w : Wire, isInpW145 w = true → (g.lhs = w ∨ g.rhs = w) →
        ports145 (removeAt j c) w = 1 → ports145 c w ≠ 1 →
        decide (isInpW145 c[j].lhs = true ∧ (g.lhs = c[j].lhs ∨ g.rhs = c[j].lhs) ∧
          ports145 (removeAt j c) c[j].lhs = 1) = true ∨
        decide (isInpW145 c[j].rhs = true ∧ (g.lhs = c[j].rhs ∨ g.rhs = c[j].rhs) ∧
          ports145 (removeAt j c) c[j].rhs = 1) = true := by
      intro w hwi hg h1 h2
      have h3 := ports_removeAt_eq145 w c j hj
      by_cases e1 : c[j].lhs = w
      · exact Or.inl (decide_eq_true (by rw [e1]; exact ⟨hwi, hg, h1⟩))
      by_cases e2 : c[j].rhs = w
      · exact Or.inr (decide_eq_true (by rw [e2]; exact ⟨hwi, hg, h1⟩))
      rw [ite_eq_right e1, ite_eq_right e2] at h3
      omega
    by_cases hcu : ports145 c (Wire.inp u) = 1
    · by_cases hcv : ports145 c (Wire.inp v) = 1
      · exact Or.inl (by simp [privPairB145, hfn, hl, hr, huv, hcu, hcv])
      · exact Or.inr (use _ rfl (Or.inr hr) hv' hcv)
    · exact Or.inr (use _ rfl (Or.inl hl) hu' hcu)
  have h1 := countP_le_three145 _ _ _ _ (removeAt j c) hsub
  have h2 : (removeAt j c).countP (privPairB145 c) ≤ privPairs145 c := by
    unfold privPairs145
    rw [← List.countP_eq_length_filter]
    exact (removeAt_sublist145 j c).countP_le
  have h3 := hbound c[j].lhs
  have h4 := hbound c[j].rhs
  unfold ipG145
  omega

theorem wireRefOk_ne_gate145 (off q : Nat) (w : Wire) (h : wireRefOk off w) (hq : off ≤ q) :
    w ≠ Wire.gate q := by
  cases w with
  | inp i => exact fun e => Wire.noConfusion e
  | const b => exact fun e => Wire.noConfusion e
  | gate i =>
    intro e
    have h1 : i = q := by injection e
    have h2 : i < off := h
    omega

/-- **One move of the cascade.**  A gate `j` other than the output that computes `z ⊕ s` for a
    wire `z` below it (a constant, a raw input operand of `j`, or an earlier gate) is deleted and
    its readers are rewired onto `z`: the function is kept, no input is added, the gate count
    drops by one, at most `ipG` private pairs appear, the constant ports change as stated, and
    the readers of the gates above `j` are kept. -/
theorem elim_move145 (c : Circuit) (hwf : WF c) (j : Nat) (hj : j + 1 < c.length) (z : Wire)
    (s : Bool) (hzk : ∀ k, z = Wire.gate k → k < j)
    (hzin : ∀ u, z = Wire.inp u → c[j].lhs = z ∨ c[j].rhs = z)
    (hval : ∀ x, (runCircuitAux x [] c).getD j false
      = xor (getWire x (runCircuitAux x [] c) z) s) :
    WF (rewireAndDeleteGate j z s c) ∧
    (rewireAndDeleteGate j z s c).length + 1 = c.length ∧
    (∀ x, circuitOutput (rewireAndDeleteGate j z s c) x = circuitOutput c x) ∧
    (∀ i, referencesInput (rewireAndDeleteGate j z s c) i = true → referencesInput c i = true) ∧
    privPairs145 (rewireAndDeleteGate j z s c) ≤ privPairs145 c + ipG145 c[j] ∧
    cp145 (rewireAndDeleteGate j z s c) + cpG145 c[j]
      = cp145 c + (if isConstW145 z then ports145 c (Wire.gate j) else 0) ∧
    (∀ q, j ≤ q →
      ports145 (rewireAndDeleteGate j z s c) (Wire.gate q) = ports145 c (Wire.gate (q + 1))) := by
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
  refine ⟨WFFrom_rewireAndDeleteGate j z s c hjl hwf hz' hzne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rewireAndDeleteGate deleteGate
    rw [List.length_map, removeAt_length j _ hd, rewireCircuit_length]
    omega
  · intro x
    have h1 := output_deleteGate145 j (rewireCircuit j z s c) (by simpa using hj) hno x
    have h2 : runCircuitAux x [] c = runCircuitAux x [] (rewireCircuit j z s c) :=
      rewireCircuit_correct j z s x c hwf hjl hz' (hval x)
    unfold rewireAndDeleteGate
    rw [h1]
    unfold circuitOutput
    rw [← h2]
  · intro i hi
    have h1 := referencesInput_deleteGate_imp j (rewireCircuit j z s c) i hi
    exact referencesInput_rewireCircuit_imp j z s c (fun k hk => by
      have h := hzin k hk
      rw [hk] at h
      exact referencesInput_of_wire c c[j] (List.getElem_mem hjl) k h) i h1
  · have hR := privPairs_rewireCircuit145 j z s c hzne
      (fun u hu => one_le_ports145 (List.getElem_mem hjl) (hzin u hu))
    have hD := privPairs_deleteGate_ip145 j (rewireCircuit j z s c) hd
    rw [hgj] at hD
    unfold rewireAndDeleteGate
    omega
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

/-- The second-argument counterpart of `evalGate_degenerate`. -/
theorem evalGate_degenerate2 (g : GateFn) (v : Bool) :
    (∃ b, ∀ y, evalGate g y v = b) ∨ (∃ s, ∀ y, evalGate g y v = xor y s) := by
  cases g with
  | xorLike a =>
    refine Or.inr ⟨xor v a, fun y => ?_⟩
    cases v <;> cases y <;> cases a <;> rfl
  | andLike a b c =>
    by_cases hv : v = b
    · refine Or.inl ⟨c, fun y => ?_⟩
      rw [hv]
      cases a <;> cases b <;> cases c <;> cases y <;> rfl
    · refine Or.inr ⟨xor a c, fun y => ?_⟩
      have hvb : v = !b := by cases v <;> cases b <;> simp_all
      rw [hvb]
      cases a <;> cases b <;> cases c <;> cases y <;> rfl

/-- A gate with a constant operand port computes a constant or a literal of its other operand. -/
theorem gate_simplify145 (g : GateDef) (h : 1 ≤ cpG145 g) :
    (∃ b, ∀ (x : Nat → Bool) (prior : List Bool),
        evalGate g.fn (getWire x prior g.lhs) (getWire x prior g.rhs) = b) ∨
    (∃ z s, (g.lhs = z ∨ g.rhs = z) ∧ isConstW145 z = false ∧
        ∀ (x : Nat → Bool) (prior : List Bool),
          evalGate g.fn (getWire x prior g.lhs) (getWire x prior g.rhs)
            = xor (getWire x prior z) s) := by
  obtain ⟨fn, lhs, rhs⟩ := g
  cases lhs with
  | const a =>
    cases rhs with
    | const b' => exact Or.inl ⟨evalGate fn a b', fun x prior => rfl⟩
    | inp i =>
      rcases evalGate_degenerate fn a with ⟨b, hb⟩ | ⟨s, hs⟩
      · exact Or.inl ⟨b, fun x prior => hb _⟩
      · exact Or.inr ⟨Wire.inp i, s, Or.inr rfl, rfl, fun x prior => hs _⟩
    | gate i =>
      rcases evalGate_degenerate fn a with ⟨b, hb⟩ | ⟨s, hs⟩
      · exact Or.inl ⟨b, fun x prior => hb _⟩
      · exact Or.inr ⟨Wire.gate i, s, Or.inr rfl, rfl, fun x prior => hs _⟩
  | inp i =>
    cases rhs with
    | const b' =>
      rcases evalGate_degenerate2 fn b' with ⟨b, hb⟩ | ⟨s, hs⟩
      · exact Or.inl ⟨b, fun x prior => hb _⟩
      · exact Or.inr ⟨Wire.inp i, s, Or.inl rfl, rfl, fun x prior => hs _⟩
    | inp k => simp [cpG145, isConstW145] at h
    | gate k => simp [cpG145, isConstW145] at h
  | gate i =>
    cases rhs with
    | const b' =>
      rcases evalGate_degenerate2 fn b' with ⟨b, hb⟩ | ⟨s, hs⟩
      · exact Or.inl ⟨b, fun x prior => hb _⟩
      · exact Or.inr ⟨Wire.gate i, s, Or.inl rfl, rfl, fun x prior => hs _⟩
    | inp k => simp [cpG145, isConstW145] at h
    | gate k => simp [cpG145, isConstW145] at h

theorem operand_data145 (g : GateDef) (z : Wire) (hzo : g.lhs = z ∨ g.rhs = z)
    (hg : 1 ≤ cpG145 g) (hz : isConstW145 z = false) :
    (g.lhs = z ∧ isConstW145 g.rhs = true) ∨ (g.rhs = z ∧ isConstW145 g.lhs = true) := by
  obtain ⟨fn, l, r⟩ := g
  rcases hzo with h | h
  · refine Or.inl ⟨h, ?_⟩
    simp only at h
    subst h
    cases r <;> simp_all [cpG145, isConstW145]
  · refine Or.inr ⟨h, ?_⟩
    simp only at h
    subst h
    cases l <;> simp_all [cpG145, isConstW145]

theorem cpG_ipG_of_disj145 (g : GateDef) (z : Wire) (hz : isConstW145 z = false)
    (h : (g.lhs = z ∧ isConstW145 g.rhs = true) ∨ (g.rhs = z ∧ isConstW145 g.lhs = true)) :
    cpG145 g = 1 ∧ ipG145 g = (if isInpW145 z then 1 else 0) := by
  obtain ⟨fn, l, r⟩ := g
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    subst h1
    cases r <;> simp_all [cpG145, ipG145, isConstW145, isInpW145]
  · simp only at h1 h2
    subst h1
    cases l <;> simp_all [cpG145, ipG145, isConstW145, isInpW145]

/-- The data of one move at a gate with a constant operand port: a wire `z` below the gate and a
    phase `s` with `gate = z ⊕ s` (`z` is the constant itself when the gate is constant); a
    non-constant `z` is the other operand of the gate. -/
theorem gate_data145 (c : Circuit) (hwf : WF c) (j : Nat) (hjl : j < c.length)
    (hg : 1 ≤ cpG145 c[j]) :
    ∃ (z : Wire) (s : Bool),
      (∀ k, z = Wire.gate k → k < j) ∧
      (∀ u, z = Wire.inp u → c[j].lhs = z ∨ c[j].rhs = z) ∧
      (∀ x, (runCircuitAux x [] c).getD j false
        = xor (getWire x (runCircuitAux x [] c) z) s) ∧
      (isConstW145 z = false →
        (c[j].lhs = z ∧ isConstW145 c[j].rhs = true) ∨
        (c[j].rhs = z ∧ isConstW145 c[j].lhs = true)) := by
  have hwfj := WFFrom_get 0 c hwf j hjl
  have hwl : wireRefOk j c[j].lhs := by simpa using hwfj.1
  have hwr : wireRefOk j c[j].rhs := by simpa using hwfj.2
  have hv : ∀ x, (runCircuitAux x [] c).getD j false
      = evalGate c[j].fn (getWire x (runCircuitAux x [] c) c[j].lhs)
        (getWire x (runCircuitAux x [] c) c[j].rhs) :=
    fun x => runCircuitAux_getD_eq_evalGate c hwf x j hjl
  rcases gate_simplify145 c[j] hg with ⟨b, hb⟩ | ⟨z, s, hzo, hzc, hs⟩
  · refine ⟨Wire.const b, false, ?_, ?_, ?_, ?_⟩
    · intro k hk
      exact absurd hk (fun e => Wire.noConfusion e)
    · intro u hu
      exact absurd hu (fun e => Wire.noConfusion e)
    · intro x
      rw [hv x, hb x]
      simp [getWire]
    · intro h
      simp [isConstW145] at h
  · refine ⟨z, s, ?_, ?_, ?_, fun hz => operand_data145 c[j] z hzo hg hz⟩
    · intro k hk
      rcases hzo with h | h
      · rw [h, hk] at hwl
        exact hwl
      · rw [h, hk] at hwr
        exact hwr
    · intro u hu
      rcases hzo with h | h
      · exact Or.inl h
      · exact Or.inr h
    · intro x
      rw [hv x]
      exact hs x _

theorem exists_firstConst145 (P : Nat → Prop) (h : ∃ j, P j) :
    ∃ j, P j ∧ ∀ q, q < j → ¬ P q := by
  obtain ⟨j, hj⟩ := h
  have key : ∀ n, (∃ i, i ≤ n ∧ P i) → ∃ j, P j ∧ ∀ q, q < j → ¬ P q := by
    intro n
    induction n with
    | zero =>
      rintro ⟨i, hi, hPi⟩
      have : i = 0 := by omega
      subst this
      exact ⟨0, hPi, fun q hq => absurd hq (by omega)⟩
    | succ n ih =>
      rintro ⟨i, hi, hPi⟩
      by_cases h : ∃ i', i' ≤ n ∧ P i'
      · exact ih h
      · exact ⟨i, hPi, fun q hq hPq => h ⟨q, by omega, hPq⟩⟩
  exact key j ⟨j, Nat.le_refl j, hj⟩

theorem cp_take_succ145 : ∀ (c : Circuit) (j : Nat) (hj : j < c.length),
    cp145 (c.take (j + 1)) = cp145 (c.take j) + cpG145 c[j]
  | [], _, h => by simp at h
  | g :: t, 0, _ => by
    simp [cp145]
  | g :: t, j + 1, h => by
    have hj : j < t.length := by simpa using h
    have ih := cp_take_succ145 t j hj
    simp only [List.take_succ_cons, cp_cons145]
    show cpG145 g + cp145 (t.take (j + 1)) = cpG145 g + cp145 (t.take j) + cpG145 t[j]
    omega

theorem cp_take_le145 : ∀ (c : Circuit) (m : Nat), cp145 (c.take m) ≤ cp145 c
  | [], _ => by simp [cp145]
  | g :: t, 0 => by simp [cp145]
  | g :: t, m + 1 => by
    have ih := cp_take_le145 t m
    simp only [List.take_succ_cons, cp_cons145]
    omega

theorem cp_take_mono145 (c : Circuit) (m m' : Nat) (h : m ≤ m') :
    cp145 (c.take m) ≤ cp145 (c.take m') := by
  have e : (c.take m').take m = c.take m := by
    rw [List.take_take]
    congr 1
    omega
  rw [← e]
  exact cp_take_le145 _ _

theorem take_eq_of_getElem145 (c c' : Circuit) (j : Nat) (h1 : j ≤ c.length) (h2 : j ≤ c'.length)
    (h : ∀ q (hq : q < c.length) (hq' : q < c'.length), q < j → c'[q] = c[q]) :
    c'.take j = c.take j := by
  apply List.ext_getElem
  · simp only [List.length_take]
    omega
  · intro q hq hq'
    simp only [List.length_take] at hq hq'
    simp only [List.getElem_take]
    exact h q (by omega) (by omega) (by omega)

theorem getLastD_eq_getD145 (l : List Bool) (j : Nat) (h : l.length = j + 1) (d : Bool) :
    l.getLastD d = l.getD j d := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  have : l.length - 1 = j := by omega
  rw [this]

theorem getLastD_removeAt_last145 : ∀ (l : List Bool) (L : Nat) (d : Bool), l.length = L + 2 →
    (removeAt (L + 1) l).getLastD d = l.getD L d
  | [], _, _, h => by simp at h
  | a :: l, 0, d, h => by
    cases l with
    | nil => simp at h
    | cons b t =>
      have ht : t = [] := by
        have : t.length = 0 := by simpa using h
        exact List.eq_nil_of_length_eq_zero this
      subst ht
      rfl
  | a :: l, L + 1, d, h => by
    show (a :: removeAt (L + 1) l).getLastD d = (a :: l).getD (L + 1) d
    have ih := getLastD_removeAt_last145 l L a (by simpa using h)
    have hne : removeAt (L + 1) l ≠ [] := by
      intro e
      have h1 := removeAt_length (L + 1) l (by simp at h; omega)
      rw [e] at h1
      simp at h1 h
      omega
    obtain ⟨b, t, hbt⟩ := List.exists_cons_of_ne_nil hne
    rw [hbt] at ih ⊢
    rw [List.getLastD_cons]
    rw [← hbt] at ih ⊢
    rw [ih]
    have hL : L < l.length := by
      simp at h
      omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL]

theorem noRefTo_of_forall145 (m : Nat) : ∀ c : Circuit,
    (∀ g ∈ c, g.lhs ≠ Wire.gate m ∧ g.rhs ≠ Wire.gate m) → noRefTo m c
  | [], _ => trivial
  | g :: t, h =>
    ⟨(h g List.mem_cons_self).1, (h g List.mem_cons_self).2,
      noRefTo_of_forall145 m t (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))⟩

/-- Only the gates at positions `≥ m` can read gate `m`. -/
theorem noRefTo_of_wf145 (c : Circuit) (hwf : WF c) (m : Nat)
    (h : ∀ q (hq : q < c.length), m ≤ q → c[q].lhs ≠ Wire.gate m ∧ c[q].rhs ≠ Wire.gate m) :
    noRefTo m c := by
  apply noRefTo_of_forall145
  intro g hg
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hg
  by_cases hmq : m ≤ q
  · exact h q hq hmq
  · have hwfq := WFFrom_get 0 c hwf q hq
    exact ⟨wireRefOk_ne_gate145 q m _ (by simpa using hwfq.1) (by omega),
      wireRefOk_ne_gate145 q m _ (by simpa using hwfq.2) (by omega)⟩

theorem wf_operands145 (c : Circuit) (hwf : WF c) (q : Nat) (hq : q < c.length) :
    wireRefOk q c[q].lhs ∧ wireRefOk q c[q].rhs := by
  have h := WFFrom_get 0 c hwf q hq
  simpa using h

theorem deleteGate_length145 (j : Nat) (c : Circuit) (hj : j < c.length) :
    (deleteGate j c).length + 1 = c.length := by
  unfold deleteGate
  rw [List.length_map, removeAt_length j c hj]
  omega

/-- Every gate other than the output is read, or has no constant port at or below it. -/
def LiveOrFree145 (c : Circuit) : Prop :=
  ∀ q, q + 1 < c.length → 1 ≤ ports145 c (Wire.gate q) ∨ cp145 (c.take (q + 1)) = 0

/-- **The cascade.**  Starting from a circuit whose non-output gates are read except possibly
    below the first constant port, one removes gates one at a time, each paying `36` per constant
    port that disappears: the result computes the same function up to a phase, reads no new input,
    `45 G' + 9 p' + 36 cp ≤ 45 G + 9 p`, and `G' + cp ≤ G`. -/
theorem cascade_both145 : ∀ (n : Nat) (c : Circuit), c.length = n → WF c → LiveOrFree145 c →
    ¬ Affine145 (fun x => circuitOutput c x) →
    ∃ (c' : Circuit) (t : Bool), WF c' ∧
      (∀ x, circuitOutput c' x = xor (circuitOutput c x) t) ∧
      (∀ i, referencesInput c' i = true → referencesInput c i = true) ∧
      45 * c'.length + 9 * privPairs145 c' + 36 * cp145 c
        ≤ 45 * c.length + 9 * privPairs145 c ∧
      c'.length + cp145 c ≤ c.length := by
  intro n
  induction n with
  | zero =>
    intro c hlen _ _ hna
    exfalso
    have hc : c = [] := List.eq_nil_of_length_eq_zero hlen
    subst hc
    exact hna ⟨[], false, fun x => by simp [circuitOutput, runCircuitAux, parityOver]⟩
  | succ n ih =>
    intro c hlen hwf hlive hna
    by_cases hcp : cp145 c = 0
    · exact ⟨c, false, hwf, fun x => by simp, fun i h => h, by omega, by omega⟩
    have hPn : 1 ≤ cp145 (c.take (n + 1)) := by
      have h1 : c.take (n + 1) = c := by
        have := List.take_length (l := c)
        rwa [hlen] at this
      rw [h1]
      omega
    obtain ⟨j, hPj, hmin⟩ := exists_firstConst145 (fun j => 1 ≤ cp145 (c.take (j + 1))) ⟨n, hPn⟩
    have hjn : j ≤ n := by
      rcases Nat.lt_or_ge n j with h | h
      · exact absurd hPn (hmin n h)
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
    obtain ⟨z, s, hzk, hzin, hval, hzdisj⟩ := gate_data145 c hwf j hjl hgj
    by_cases hlast : j + 1 < c.length
    · -- a gate other than the output: one move
      have hr : 1 ≤ ports145 c (Wire.gate j) := by
        rcases hlive j hlast with h | h
        · exact h
        · omega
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
      obtain ⟨c', t, hwf', hout', hread', hineq, hcount⟩ :=
        ih (rewireAndDeleteGate j z s c) (by omega) hwf1 hlive1 hna1
      refine ⟨c', t, hwf', fun x => by rw [hout' x, hout1 x],
        fun i h => hread1 i (hread' i h), ?_⟩
      have hle := cpG_ipG_le145 c[j]
      cases hzc : isConstW145 z
      · have hcpG := (cpG_ipG_of_disj145 c[j] z hzc (hzdisj hzc)).1
        simp only [hzc, Bool.false_eq_true, ite_false] at hcp1
        omega
      · simp only [hzc, ite_true] at hcp1
        omega
    · -- the first constant port is at the output gate
      have hjn' : j + 1 = c.length := by omega
      have hout : ∀ x, circuitOutput c x = xor (getWire x (runCircuitAux x [] c) z) s := by
        intro x
        have h1 : circuitOutput c x = (runCircuitAux x [] c).getD j false := by
          unfold circuitOutput
          exact getLastD_eq_getD145 _ j (by rw [runCircuitAux_length]; omega) false
        rw [h1]
        exact hval x
      cases z with
      | const b =>
        exfalso
        exact hna ⟨[], xor b s, fun x => by
          show circuitOutput c x = _
          rw [hout x]
          simp [parityOver, getWire]⟩
      | inp u =>
        exfalso
        exact hna ⟨[u], s, fun x => by
          show circuitOutput c x = _
          rw [hout x]
          simp [parityOver, getWire]⟩
      | gate k =>
        have hk : k < j := hzk k rfl
        have hdisj := hzdisj rfl
        obtain ⟨hcpG, hipG⟩ := cpG_ipG_of_disj145 c[j] (Wire.gate k) rfl hdisj
        have hip0 : ipG145 c[j] = 0 := by
          rw [hipG]
          rfl
        have hcpc : cp145 c = 1 := by
          have h1 := cp_take_succ145 c j hjl
          have h2 : c.take (j + 1) = c := by
            have := List.take_length (l := c)
            rwa [← hjn'] at this
          rw [h2] at h1
          omega
        by_cases hk1 : k + 1 = j
        · -- the output reads the gate below it: delete the output gate, keep the phase
          subst hk1
          have hno : noRefTo (k + 1) c := noRefTo_of_wf145 c hwf (k + 1) (fun q hq hjq => by
            have hqj : q = k + 1 := by omega
            subst hqj
            exact ⟨wireRefOk_ne_gate145 (k + 1) (k + 1) _ (wf_operands145 c hwf (k + 1) hq).1
                (Nat.le_refl _),
              wireRefOk_ne_gate145 (k + 1) (k + 1) _ (wf_operands145 c hwf (k + 1) hq).2
                (Nat.le_refl _)⟩)
          refine ⟨deleteGate (k + 1) c, s, WFFrom_deleteGate (k + 1) c hjl hwf hno, ?_,
            fun i h => referencesInput_deleteGate_imp (k + 1) c i h, ?_⟩
          · intro x
            have h1 : circuitOutput (deleteGate (k + 1) c) x
                = (runCircuitAux x [] c).getD k false := by
              unfold circuitOutput
              rw [deleteGate_correct (k + 1) x c hjl hno]
              exact getLastD_removeAt_last145 (runCircuitAux x [] c) k false
                (by rw [runCircuitAux_length]; omega)
            have h2 := hout x
            have h3 : getWire x (runCircuitAux x [] c) (Wire.gate k)
                = (runCircuitAux x [] c).getD k false := rfl
            rw [h3] at h2
            rw [h1, h2]
            generalize (runCircuitAux x [] c).getD k false = v
            cases v <;> cases s <;> rfl
          · have h1 := privPairs_deleteGate_ip145 (k + 1) c hjl
            have h2 := deleteGate_length145 (k + 1) c hjl
            omega
        · -- an unread gate lies between: delete it and continue
          obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
          subst hm
          have hml : m < c.length := by omega
          have hmlt : m + 1 < c.length := by omega
          have hno : noRefTo m c := noRefTo_of_wf145 c hwf m (fun q hq hmq => by
            rcases Nat.lt_or_ge m q with h | h
            · have hqm : q = m + 1 := by omega
              subst hqm
              rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · refine ⟨?_, ?_⟩
                · rw [h1]
                  intro e
                  have : k = m := by injection e
                  omega
                · intro e
                  rw [e] at h2
                  simp [isConstW145] at h2
              · refine ⟨?_, ?_⟩
                · intro e
                  rw [e] at h2
                  simp [isConstW145] at h2
                · rw [h1]
                  intro e
                  have : k = m := by injection e
                  omega
            · have hqm : q = m := by omega
              exact ⟨wireRefOk_ne_gate145 q m _ (wf_operands145 c hwf q hq).1 (by omega),
                wireRefOk_ne_gate145 q m _ (wf_operands145 c hwf q hq).2 (by omega)⟩)
          have hwf1 : WF (deleteGate m c) := WFFrom_deleteGate m c hml hwf hno
          have hlen1 := deleteGate_length145 m c hml
          have hout1 : ∀ x, circuitOutput (deleteGate m c) x = circuitOutput c x :=
            fun x => output_deleteGate145 m c hmlt hno x
          have hcp1 := cp_deleteGate145 m c hml
          have hcpm : cpG145 c[m] = 0 := by
            have := cp_take_succ145 c m hml
            omega
          have hpp1 := privPairs_deleteGate_ip145 m c hml
          have hip2 := cpG_ipG_le145 c[m]
          have hpre1 : (deleteGate m c).take m = c.take m :=
            take_eq_of_getElem145 c _ m (by omega) (by omega) (fun q hq hq' hqm => by
              simpa using get_lt_deleteGate m c hwf q hqm hq hq')
          have hlive1 : LiveOrFree145 (deleteGate m c) := by
            intro q hq
            right
            have h1 := cp_take_mono145 (deleteGate m c) (q + 1) m (by omega)
            rw [hpre1] at h1
            have h2 := cp_take_mono145 c m (m + 1) (by omega)
            omega
          have hna1 : ¬ Affine145 (fun x => circuitOutput (deleteGate m c) x) := by
            have : (fun x => circuitOutput (deleteGate m c) x)
                = (fun x => circuitOutput c x) := funext hout1
            rw [this]
            exact hna
          obtain ⟨c', t, hwf', hout', hread', hineq, hcount⟩ :=
            ih (deleteGate m c) (by omega) hwf1 hlive1 hna1
          refine ⟨c', t, hwf', fun x => by rw [hout' x, hout1 x],
            fun i h => referencesInput_deleteGate_imp m c i (hread' i h), ?_⟩
          omega

theorem flipLast_mem145 : ∀ (d : Circuit) (g : GateDef), g ∈ flipLastGate d →
    ∃ g0 ∈ d, g.lhs = g0.lhs ∧ g.rhs = g0.rhs
  | [], g, h => by simp [flipLastGate] at h
  | gd :: rest, g, h => by
    cases rest with
    | nil =>
      have h1 : flipLastGate [gd] = [flipGateDef gd] := rfl
      rw [h1] at h
      have h2 : g = flipGateDef gd := by simpa using h
      subst h2
      exact ⟨gd, List.mem_cons_self, rfl, rfl⟩
    | cons gd2 rest2 =>
      have h1 : flipLastGate (gd :: gd2 :: rest2) = gd :: flipLastGate (gd2 :: rest2) := rfl
      rw [h1] at h
      rcases List.mem_cons.mp h with h2 | h2
      · exact ⟨gd, List.mem_cons_self, by rw [h2], by rw [h2]⟩
      · obtain ⟨g0, hg0, e1, e2⟩ := flipLast_mem145 (gd2 :: rest2) g h2
        exact ⟨g0, List.mem_cons_of_mem _ hg0, e1, e2⟩

theorem referencesInput_flipLast145 (d : Circuit) (i : Nat)
    (h : referencesInput (flipLastGate d) i = true) : referencesInput d i = true := by
  obtain ⟨g, hg, hr⟩ := (referencesInput_iff145 _ _).mp h
  obtain ⟨g0, hg0, e1, e2⟩ := flipLast_mem145 d g hg
  refine (referencesInput_iff145 _ _).mpr ⟨g0, hg0, ?_⟩
  rcases hr with hr | hr
  · exact Or.inl (e1 ▸ hr)
  · exact Or.inr (e2 ▸ hr)

/-- A wire is a raw input of the list `K`. -/
def inKW145 (K : List Nat) : Wire → Bool
  | .inp i => decide (i ∈ K)
  | _ => false

/-- The number of operand ports that read an input of `K`. -/
def pk145 (K : List Nat) (c : Circuit) : Nat :=
  (c.map (fun g => (if inKW145 K g.lhs then 1 else 0) + (if inKW145 K g.rhs then 1 else 0))).sum

theorem pk_cons145 (K : List Nat) (g : GateDef) (t : Circuit) :
    pk145 K (g :: t)
      = ((if inKW145 K g.lhs then 1 else 0) + (if inKW145 K g.rhs then 1 else 0)) + pk145 K t := by
  simp [pk145]

theorem pk_le_cp_sub145 (ρ : Subst145) (K : List Nat) (hρ : ∀ i ∈ K, (ρ i).1 = none) :
    ∀ c : Circuit, pk145 K c ≤ cp145 (subCircuit145 ρ c)
  | [] => by simp [pk145, cp145, subCircuit145]
  | g :: t => by
    have ih := pk_le_cp_sub145 ρ K hρ t
    have hside : ∀ w : Wire, (if inKW145 K w then 1 else 0)
        ≤ (if isConstW145 (subWire145 ρ w) then 1 else 0 : Nat) := by
      intro w
      cases w with
      | inp i =>
        by_cases hi : i ∈ K
        · have h1 := hρ i hi
          rcases hr : ρ i with ⟨_ | j, b⟩
          · simp [inKW145, hi, subWire145, hr, isConstW145]
          · rw [hr] at h1
            simp at h1
        · simp [inKW145, hi]
      | gate i => simp [inKW145]
      | const b => simp [inKW145]
    have h1 : subCircuit145 ρ (g :: t) = subGate145 ρ g :: subCircuit145 ρ t := rfl
    rw [h1, pk_cons145, cp_cons145]
    have h2 : cpG145 (subGate145 ρ g)
        = (if isConstW145 (subWire145 ρ g.lhs) then 1 else 0)
          + (if isConstW145 (subWire145 ρ g.rhs) then 1 else 0) := rfl
    rw [h2]
    have h3 := hside g.lhs
    have h4 := hside g.rhs
    omega

theorem pk_cons_inp145 (i : Nat) (K : List Nat) (hi : i ∉ K) : ∀ c : Circuit,
    pk145 (i :: K) c = ports145 c (Wire.inp i) + pk145 K c
  | [] => by simp [pk145, ports145]
  | g :: t => by
    have hside : ∀ w : Wire, (if inKW145 (i :: K) w then 1 else 0)
        = (if w = Wire.inp i then 1 else 0) + (if inKW145 K w then 1 else 0 : Nat) := by
      intro w
      cases w with
      | inp k =>
        by_cases h1 : k = i
        · subst h1
          simp [inKW145, hi]
        · have h2 : ¬ (Wire.inp k = Wire.inp i) := fun e => h1 (by injection e)
          simp [inKW145, h1, h2]
      | gate k => simp [inKW145]
      | const b => simp [inKW145]
    rw [pk_cons145, pk_cons145, ports_cons145, pk_cons_inp145 i K hi t, hside, hside]
    omega

theorem length_le_pk145 (c : Circuit) :
    ∀ K : List Nat, K.Nodup → (∀ i ∈ K, 1 ≤ ports145 c (Wire.inp i)) → K.length ≤ pk145 K c
  | [], _, _ => Nat.zero_le _
  | i :: K, hnd, hr => by
    have hi : i ∉ K := (List.nodup_cons.mp hnd).1
    rw [pk_cons_inp145 i K hi c]
    have h1 := length_le_pk145 c K (List.nodup_cons.mp hnd).2
      (fun a ha => hr a (List.mem_cons_of_mem _ ha))
    have h2 := hr i List.mem_cons_self
    simp only [List.length_cons]
    omega

theorem subWire_eq_gate145 (ρ : Subst145) (w : Wire) (q : Nat) :
    subWire145 ρ w = Wire.gate q ↔ w = Wire.gate q := by
  cases w with
  | inp i =>
    simp only [subWire145]
    rcases ρ i with ⟨_ | j, b⟩ <;> simp
  | gate k => simp [subWire145]
  | const b => simp [subWire145]

theorem ports_sub_gate145 (ρ : Subst145) (q : Nat) : ∀ c : Circuit,
    ports145 (subCircuit145 ρ c) (Wire.gate q) = ports145 c (Wire.gate q)
  | [] => rfl
  | g :: t => by
    have h1 : subCircuit145 ρ (g :: t) = subGate145 ρ g :: subCircuit145 ρ t := rfl
    rw [h1, ports_cons145, ports_cons145, ports_sub_gate145 ρ q t]
    show ((if subWire145 ρ g.lhs = Wire.gate q then 1 else 0)
      + (if subWire145 ρ g.rhs = Wire.gate q then 1 else 0)) + _ = _
    simp only [subWire_eq_gate145]
