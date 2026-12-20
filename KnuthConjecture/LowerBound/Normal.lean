import KnuthConjecture.Charts.OutputTruncStep
import KnuthConjecture.LowerBound.Fuse

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

theorem Min11.separate {σ : State145} (h : Min11 σ) {j : Nat} (hj : j < σ.c.length)
    (z : Wire) (hz : wireRefOk j z) (hi : ∀ i, z = Wire.inp i → i ∈ σ.S) (s : Bool) :
    ¬ ∀ x, σ.Dom x → (runCircuitAux x [] σ.c).getD j false =
      xor (getWire x (runCircuitAux x [] σ.c) z) s := by
  intro he
  have hp := h.inst.pre
  have shorter (d : Circuit) (hw : WF d)
      (hc : ∀ x, σ.Dom x → circuitOutput d x = circuitOutput σ.c x)
      (hl : d.length < σ.c.length)
      (hr : ∀ i, referencesInput d i = true → referencesInput σ.c i = true ∨ z = Wire.inp i) :
      False := by
    apply h.no_shorter d hw hc (fun i e => (hr i e).elim (hp.covers i) (hi i)) hl
    let k := match z with | .inp i => i | _ => 0
    have hb : (σ.S.filter (referencesInput d)).length ≤
        (k :: σ.S.filter (referencesInput σ.c)).length := by
      apply nodup_length_le145 _ _ (hp.Snodup.filter _)
      intro i e
      obtain ⟨hiS, hir⟩ := List.mem_filter.mp e
      rcases hr i hir with ho | hn
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hiS, ho⟩)
      · exact List.mem_cons.mpr (.inl (by simp [k, hn]))
    rw [List.length_cons] at hb
    unfold vWeight37 reads145
    omega
  by_cases hn : j + 1 < σ.c.length
  · have hzk : ∀ k, z = Wire.gate k → k < j := by
      rintro k rfl
      exact hz
    have hle : ∀ k, z = Wire.gate k → k ≤ j := fun k e => Nat.le_of_lt (hzk k e)
    have hne : z ≠ Wire.gate j := fun e => Nat.lt_irrefl _ (hzk j e)
    refine shorter (rewireAndDeleteGate j z s σ.c)
      (WFFrom_rewireAndDeleteGate j z s σ.c hj hp.wf hle hne) ?_ ?_ ?_
    · intro x hx
      have ho := output_deleteGate145 j (rewireCircuit j z s σ.c) (by simpa using hn)
        (rewireCircuit_noRefTo j z hne s σ.c) x
      unfold rewireAndDeleteGate
      rw [ho]
      unfold circuitOutput
      rw [← rewireCircuit_correct j z s x σ.c hp.wf hj hle (he x hx)]
    · unfold rewireAndDeleteGate deleteGate
      rw [List.length_map, removeAt_length j _ (by simpa using hj), rewireCircuit_length]
      omega
    · intro i hir
      have hr := ValidateWeightedGENormalization.referencesInput_deleteGate_imp j
        (rewireCircuit j z s σ.c) i hir
      unfold referencesInput rewireCircuit at hr
      rw [List.any_map, Function.comp_def, List.any_eq_true] at hr
      obtain ⟨g, hg, hr⟩ := hr
      simp only [rewireGate, Bool.or_eq_true, beq_iff_eq] at hr
      have orig (w : Wire) (hw : rewireWire j z w = Wire.inp i) :
          w = Wire.inp i ∨ z = Wire.inp i := by
        by_cases e : w = Wire.gate j
        · exact .inr (by rwa [rewireWire_eq_of j z w e] at hw)
        · exact .inl (by rwa [rewireWire_eq_self j z w e] at hw)
      rcases hr with hl | hr
      · exact (orig _ hl).imp_left (fun e => referencesInput_of_wire σ.c g hg i (.inl e))
      · exact (orig _ hr).imp_left (fun e => referencesInput_of_wire σ.c g hg i (.inr e))
  have hout (x : Nat → Bool) (hx : σ.Dom x) :
      circuitOutput σ.c x = xor (getWire x (runCircuitAux x [] σ.c) z) s :=
    (getLastD_eq_getD145 (runCircuitAux x [] σ.c) j
      (by rw [runCircuitAux_length]; omega) false).trans (he x hx)
  cases z with
  | gate k =>
    change k < j at hz
    have hk := Nat.lt_trans hz hj
    refine shorter _ (WFFrom_truncBias σ.c hp.wf k hk s) ?_ ?_
      (fun i e => .inl (referencesInput_truncBias_imp σ.c k hk s i e))
    · intro x hx
      rw [circuitOutput_truncBias x σ.c hp.wf k hk s, hout x hx]
      rfl
    · rw [truncBias_length _ _ _ _ (Nat.le_of_lt hk)]
      omega
  | const b =>
    apply nonaffine11 h.inst h.bad
    refine ⟨zerosM145 σ.Fp.length, xor b s, length_zerosM145 _, fun y _ => ?_⟩
    rw [hout (σ.point y) ⟨y, rfl⟩, dotB_zerosM145, Bool.xor_false]
    rfl
  | inp i =>
    apply nonaffine11 h.inst h.bad
    refine ⟨form37 σ.Fp σ.dir i, xor (σ.x0 i) s, length_form37 _ _ _, fun y _ => ?_⟩
    rw [hout (σ.point y) ⟨y, rfl⟩]
    simp only [getWire, State145.point, spanShift_chart37, Bool.xor_assoc]
    rw [Bool.xor_comm _ s]

theorem Min11.nonconstant {σ : State145} (h : Min11 σ) {j : Nat} (hj : j < σ.c.length)
    (b : Bool) : ¬ ∀ x, σ.Dom x → (runCircuitAux x [] σ.c).getD j false = b := by
  intro he
  exact h.separate hj (.const b) trivial (by simp) false (fun x hx => by
    rw [he x hx, Bool.xor_false]; rfl)

/-- All gates, including the output, have distinct nonconstant operands. -/
theorem Min11.operands {σ : State145} (h : Min11 σ) {j : Nat} (hj : j < σ.c.length) :
    (∀ b, σ.c[j].lhs ≠ .const b ∧ σ.c[j].rhs ≠ .const b) ∧ σ.c[j].lhs ≠ σ.c[j].rhs := by
  have excl (z : Wire) (ho : σ.c[j].lhs = z ∨ σ.c[j].rhs = z)
      (hv : (∃ b, ∀ x, (runCircuitAux x [] σ.c).getD j false = b) ∨
            (∃ s, ∀ x, (runCircuitAux x [] σ.c).getD j false =
              xor (getWire x (runCircuitAux x [] σ.c) z) s)) : False := by
    rcases hv with ⟨b, hb⟩ | ⟨s, hs⟩
    · exact h.nonconstant hj b (fun x _ => hb x)
    obtain ⟨hl, hr⟩ := wf_operands145 σ.c h.inst.pre.wf j hj
    have hz : wireRefOk j z := ho.elim (fun e => e ▸ hl) (fun e => e ▸ hr)
    apply h.separate hj z hz _ s (fun x _ => hs x)
    rintro i rfl
    exact h.inst.pre.covers i (referencesInput_of_wire _ _ (List.getElem_mem hj) i ho)
  have nc (b : Bool) (e : σ.c[j].lhs = .const b ∨ σ.c[j].rhs = .const b) : False := by
    obtain ⟨z, hz, hv⟩ := degenerate_of_const_operand σ.c h.inst.pre.wf j hj b e
    exact excl z hz hv
  refine ⟨fun b => ⟨fun e => nc b (.inl e), fun e => nc b (.inr e)⟩, fun e => ?_⟩
  obtain ⟨z, hz, hv⟩ := degenerate_of_diag σ.c h.inst.pre.wf j hj e
  exact excl z hz hv
