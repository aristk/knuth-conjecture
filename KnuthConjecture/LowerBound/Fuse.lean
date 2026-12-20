import KnuthConjecture.LowerBound.Marks

open ValidateWeightedGENormalization (referencesInput referencesInput_deleteGate_imp)
set_option autoImplicit false

def binaryGate11 (h : GateDef) (f : Bool → Bool → Bool) : GateDef :=
  embedGate ⟨f false false, f false true, f true false, f true true, h.lhs, h.rhs⟩

def gateValue11 (x : Nat → Bool) (vs : List Bool) (g : GateDef) : Bool :=
  evalGate g.fn (getWire x vs g.lhs) (getWire x vs g.rhs)

theorem binaryGate_value11 (h : GateDef) (f : Bool → Bool → Bool)
    (x : Nat → Bool) (vs : List Bool) :
    gateValue11 x vs (binaryGate11 h f) = f (getWire x vs h.lhs) (getWire x vs h.rhs) := by
  have eta : ∀ (p : Bool → Bool) (b : Bool), (if b then p true else p false) = p b := by
    intro p b
    rw [← apply_ite p (b = true) true false]
    simp
  simp only [gateValue11, binaryGate11, embedGate, getWire_keepWire, evalGate_tableFn,
    tableEval, eta]
  exact eta (fun u => f u (getWire x vs h.rhs)) _

def fuseReader11 (j : Nat) (h g : GateDef) : GateDef :=
  if g.lhs = Wire.gate j then
    binaryGate11 h fun u v => evalGate g.fn (evalGate h.fn u v) (if g.rhs = h.lhs then u else v)
  else if g.rhs = Wire.gate j then
    binaryGate11 h fun u v => evalGate g.fn (if g.lhs = h.lhs then u else v) (evalGate h.fn u v)
  else g

theorem fuseReader_value11 (j : Nat) (h g : GateDef) (x : Nat → Bool) (vs : List Bool)
    (hj : getWire x vs (.gate j) = gateValue11 x vs h)
    (hl : g.lhs = Wire.gate j → g.rhs = h.lhs ∨ g.rhs = h.rhs)
    (hr : g.rhs = Wire.gate j → g.lhs = h.lhs ∨ g.lhs = h.rhs) :
    gateValue11 x vs (fuseReader11 j h g) = gateValue11 x vs g := by
  have other (w : Wire) (hw : w = h.lhs ∨ w = h.rhs) :
      (if w = h.lhs then getWire x vs h.lhs else getWire x vs h.rhs) = getWire x vs w := by
    split
    · subst w; rfl
    · rw [hw.resolve_left (by assumption)]
  unfold fuseReader11
  split
  · next e =>
      rw [binaryGate_value11, other _ (hl e)]
      unfold gateValue11
      rw [e, hj]
      rfl
  · split
    · next e =>
        rw [binaryGate_value11, other _ (hr e)]
        unfold gateValue11
        rw [e, hj]
        rfl
    · rfl

theorem run_map_values11 (x : Nat → Bool) (f : GateDef → GateDef) (c : Circuit)
    (prior : List Bool) (hw : WFFrom prior.length c) (hw' : WFFrom prior.length (c.map f))
    (he : ∀ g ∈ c, gateValue11 x (prior ++ runCircuitAux x prior c) (f g) =
      gateValue11 x (prior ++ runCircuitAux x prior c) g) :
    runCircuitAux x prior (c.map f) = runCircuitAux x prior c := by
  induction c generalizing prior with
  | nil => rfl
  | cons g t ih =>
    obtain ⟨hl, hr, ht⟩ := hw
    rw [List.map_cons] at hw' ⊢
    obtain ⟨hl', hr', ht'⟩ := hw'
    have ext (w : Wire) (ok : wireRefOk prior.length w) :
        getWire x (prior ++ runCircuitAux x prior (g :: t)) w = getWire x prior w := by
      cases w with
      | gate k => exact getD_append_left _ _ _ k ok
      | _ => rfl
    have hv := he g List.mem_cons_self
    unfold gateValue11 at hv
    rw [ext _ hl', ext _ hr', ext _ hl, ext _ hr] at hv
    simp only [runCircuitAux, hv, List.cons.injEq, true_and]
    apply ih _ (by simpa using ht) (by simpa using ht')
    intro a ha
    simpa only [runCircuitAux, List.append_assoc, List.singleton_append] using
      he a (List.mem_cons_of_mem g ha)

theorem fuseReader_ports11 (j : Nat) (h g : GateDef) (P : Wire → Prop)
    (hc : P (.const false))
    (hh : (g.lhs = .gate j ∨ g.rhs = .gate j) → P h.lhs ∧ P h.rhs)
    (hg : g.lhs ≠ .gate j → g.rhs ≠ .gate j → P g.lhs ∧ P g.rhs) :
    P (fuseReader11 j h g).lhs ∧ P (fuseReader11 j h g).rhs := by
  have keep (b : Bool) (w : Wire) (hw : P w) : P (keepWire b w) := by
    unfold keepWire
    split <;> assumption
  have bin (f : Bool → Bool → Bool) (e : g.lhs = .gate j ∨ g.rhs = .gate j) :
      P (binaryGate11 h f).lhs ∧ P (binaryGate11 h f).rhs :=
    ⟨keep _ _ (hh e).1, keep _ _ (hh e).2⟩
  unfold fuseReader11
  split
  · exact bin _ (.inl ‹_›)
  · split
    · exact bin _ (.inr ‹_›)
    · exact hg ‹_› ‹_›

theorem fuse_consumers11 (c : Circuit) (hwf : WF c) (j : Nat) (hj : j + 1 < c.length)
    (hlocal : ∀ g ∈ c,
      (g.lhs = Wire.gate j → g.rhs = c[j].lhs ∨ g.rhs = c[j].rhs) ∧
      (g.rhs = Wire.gate j → g.lhs = c[j].lhs ∨ g.lhs = c[j].rhs)) :
    ∃ d : Circuit, WF d ∧ d.length + 1 = c.length ∧
      (∀ x, circuitOutput d x = circuitOutput c x) ∧
      ∀ i, referencesInput d i = true → referencesInput c i = true := by
  have jlt : j < c.length := by omega
  have hjw : wireRefOk j c[j].lhs ∧ wireRefOk j c[j].rhs := by
    simpa using WFFrom_get 0 c hwf j jlt
  let f := fuseReader11 j c[j]
  have safe (t : Circuit) (k : Nat) (ht : WFFrom k t) :
      WFFrom k (t.map f) ∧ noRefTo j (t.map f) := by
    induction t generalizing k with
    | nil => exact ⟨trivial, trivial⟩
    | cons g t ih =>
      obtain ⟨hl, hr, ht⟩ := ht
      obtain ⟨wt, nt⟩ := ih _ ht
      have ports := fuseReader_ports11 j c[j] g (fun w => wireRefOk k w ∧ w ≠ .gate j)
        ⟨trivial, by simp⟩ (by
          intro he
          have hjk : j < k := by
            rcases he with e | e
            · rw [e] at hl; exact hl
            · rw [e] at hr; exact hr
          have ok (w : Wire) (hw : wireRefOk j w) : wireRefOk k w ∧ w ≠ .gate j := by
            cases w with
            | gate a => exact ⟨Nat.lt_trans hw hjk, fun e => Nat.ne_of_lt hw (Wire.gate.inj e)⟩
            | _ => exact ⟨trivial, by simp⟩
          exact ⟨ok _ hjw.1, ok _ hjw.2⟩)
        (fun l r => ⟨⟨hl, l⟩, ⟨hr, r⟩⟩)
      exact ⟨⟨ports.1.1, ports.2.1, wt⟩, ⟨ports.1.2, ports.2.2, nt⟩⟩
  obtain ⟨wf, hn⟩ := safe c 0 hwf
  have hlen : j + 1 < (c.map f).length := by simpa using hj
  refine ⟨deleteGate j (c.map f), WFFrom_deleteGate j _ (by omega) wf hn, ?_, ?_, ?_⟩
  · rw [deleteGate_length _ _ (by omega), List.length_map]
    omega
  · intro x
    rw [output_deleteGate145 j _ hlen hn]
    unfold circuitOutput
    congr 1
    apply run_map_values11 x f c [] hwf wf
    intro g hg
    rw [List.nil_append]
    exact fuseReader_value11 j c[j] g x _ (runCircuitAux_getD_eq_evalGate c hwf x j jlt)
      (hlocal g hg).1 (hlocal g hg).2
  · intro i hi
    have hm := referencesInput_deleteGate_imp j _ i hi
    simp only [referencesInput, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hm ⊢
    obtain ⟨a, ha, he⟩ := hm
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    apply Classical.byContradiction
    intro hnone
    have absent (b : GateDef) (hb : b ∈ c) : b.lhs ≠ .inp i ∧ b.rhs ≠ .inp i :=
      ⟨fun e => hnone ⟨b, hb, .inl e⟩, fun e => hnone ⟨b, hb, .inr e⟩⟩
    have hne := fuseReader_ports11 j c[j] g (· ≠ .inp i) (by simp)
      (fun _ => absent _ (List.getElem_mem jlt)) (fun _ _ => absent g hg)
    exact he.elim hne.1 hne.2

theorem Min11.fresh {σ : State145} (h : Min11 σ) {j : Nat} (hj : j + 1 < σ.c.length) :
    ∃ g ∈ σ.c, ∃ w : Wire, ((g.lhs = .gate j ∧ g.rhs = w) ∨
      (g.rhs = .gate j ∧ g.lhs = w)) ∧ w ≠ σ.c[j].lhs ∧ w ≠ σ.c[j].rhs := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨d, hw, hl, ho, hr⟩ := fuse_consumers11 σ.c h.inst.pre.wf j hj (by
    intro g hg
    have aux : ∀ w : Wire, (g.lhs = .gate j ∧ g.rhs = w) ∨
        (g.rhs = .gate j ∧ g.lhs = w) → w = σ.c[j].lhs ∨ w = σ.c[j].rhs := by
      intro w hw
      by_cases e : w = σ.c[j].lhs
      · exact .inl e
      exact .inr (Classical.byContradiction (fun en => hn ⟨g, hg, w, hw, e, en⟩))
    exact ⟨fun e => aux _ (.inl ⟨e, rfl⟩), fun e => aux _ (.inr ⟨e, rfl⟩)⟩)
  exact h.no_deletion hw (by omega) (fun x _ => ho x) hr
