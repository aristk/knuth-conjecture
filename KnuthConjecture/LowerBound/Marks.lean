import KnuthConjecture.Charts.V14over5Marks
import KnuthConjecture.LowerBound.Unused

open ValidateWeightedGENormalization (referencesInput referencesInput_deleteGate_imp)
open L4R3OutputBypass (flipLastGate WFFrom_flipLastGate circuitOutput_flipLastGate flipLastGate_length)
set_option autoImplicit false

theorem linear_dot11 {l : Signal11} (hl : BoolLinearForm l)
    (D : List (Nat → Bool)) (y : List Bool) :
    l (spanShift D y) = dotB (D.map l) y := by
  induction D generalizing y with
  | nil => cases y <;> exact hl.zero
  | cons d D ih =>
    cases y with
    | nil => exact hl.zero
    | cons b y =>
      cases b
      · exact ih y
      · exact (hl.map_xor d (spanShift D y)).trans (congrArg (xor (l d)) (ih y))

/-- A globally affine circuit remains affine in the parameters of its chart. -/
theorem outAffine_of_linear11 {σ : State145} {l : Signal11} (hl : BoolLinearForm l)
    (s : Bool) (he : ∀ x, σ.Dom x → circuitOutput σ.c x = xor (l x) s) :
    OutAffine37 σ := by
  refine ⟨(chartDirs σ.Fp σ.dir).map l, xor (l σ.x0) s, by simp [chartDirs], ?_⟩
  intro y _
  rw [he (σ.point y) ⟨y, rfl⟩]
  change xor (l (xorDir σ.x0 (spanShift (chartDirs σ.Fp σ.dir) y))) s = _
  rw [hl.map_xor, linear_dot11 hl, Bool.xor_assoc, Bool.xor_assoc, Bool.xor_comm _ s]

theorem Inst11.not_affine {σ : State145} (hi : Inst11 σ) (hp : 10 < phi11 σ) :
    ¬ Affine145 (circuitOutput σ.c) := by
  rintro ⟨l, b, he⟩
  exact (Int.not_le.mpr hp) (affine11_out σ hi
    (outAffine_of_linear11 (parityOver_boolLinear l) b (fun x _ => he x)))

theorem Inst11.accepts {σ : State145} (hi : Inst11 σ) (hp : 10 < phi11 σ) :
    σ.Accepting := by
  apply Classical.byContradiction
  intro hn
  apply Int.not_le.mpr hp
  refine affine11_out σ hi ⟨zerosM145 _, false, length_zerosM145 _, ?_⟩
  intro y _
  rw [dotB_zerosM145, Bool.false_xor]
  exact Bool.eq_false_iff.mpr (fun h => hn ⟨y, h⟩)

/-- An internal replacement may also be used on a proper restriction. -/
theorem Inst11.replace {σ : State145} (hi : Inst11 σ) {d : Circuit} (hw : WF d)
    (hc : ∀ x, σ.Dom x → circuitOutput d x = circuitOutput σ.c x)
    (hcov : ∀ i, referencesInput d i = true → i ∈ σ.S) :
    Inst11 { σ with c := d } :=
  ⟨⟨hw, hi.pre.Snodup, hi.pre.Renodup, hi.pre.realSub, hcov, hi.pre.chart,
    hi.pre.pivotsSub, (CorrectOnCoset_iff_pts _ _ _ _ _ _).mpr
      (fun x hx => (hc x hx).trans (hi.pre.output hx))⟩, hi.nonzero, hi.distinct⟩

theorem reads_mono11 (σ : State145) {d : Circuit}
    (hr : ∀ i, referencesInput d i = true → referencesInput σ.c i = true) :
    reads145 { σ with c := d } ≤ reads145 σ := by
  change (σ.S.filter (referencesInput d)).length ≤ (σ.S.filter (referencesInput σ.c)).length
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left (fun i _ => hr i)

/-- Minimality transfers through a semantics-preserving rewiring with the same
    gate and read counts. -/
theorem Min11.rewire {σ : State145} (h : Min11 σ) {d : Circuit} (hw : WF d)
    (hc : ∀ x, σ.Dom x → circuitOutput d x = circuitOutput σ.c x)
    (hcov : ∀ i, referencesInput d i = true → i ∈ σ.S)
    (hg : d.length = σ.c.length) (hr : reads145 { σ with c := d } = reads145 σ) :
    Min11 { σ with c := d } := by
  have hv : vWeight37 { σ with c := d } = vWeight37 σ := by
    unfold vWeight37
    rw [hr]
    exact congrArg (· + reads145 σ) hg
  refine ⟨h.inst.replace hw hc hcov, ?_, fun τ ht hlt => h.ih τ ht ?_⟩
  · unfold pot11
    rw [hv]
    exact h.bad
  · unfold Lt11 at hlt
    rw [hv] at hlt
    simp only [hg] at hlt
    exact hlt

/-- The gate-count tie breaker allows one new read for each saved gate. -/
theorem Min11.no_shorter {σ : State145} (h : Min11 σ) (d : Circuit) (hw : WF d)
    (hc : ∀ x, σ.Dom x → circuitOutput d x = circuitOutput σ.c x)
    (hcov : ∀ i, referencesInput d i = true → i ∈ σ.S)
    (hlen : d.length < σ.c.length)
    (hwt : d.length + (σ.S.filter (referencesInput d)).length ≤ vWeight37 σ) : False := by
  let τ := { σ with c := d }
  change vWeight37 τ ≤ vWeight37 σ at hwt
  have hlt : Lt11 τ σ := by
    refine .inr ⟨rfl, .inr ⟨rfl, ?_⟩⟩
    exact (Nat.lt_or_eq_of_le hwt).imp_right (fun he => ⟨he, hlen⟩)
  have h1 := rule1_11 h.bad h.ih (h.inst.replace hw hc hcov) hlt
  have he : phi11 τ = phi11 σ := rfl
  change (vWeight37 σ : Int) - vWeight37 τ < phi11 σ - phi11 τ at h1
  omega

theorem Min11.no_deletion {σ : State145} (h : Min11 σ) {d : Circuit}
    (hw : WF d) (hg : d.length < σ.c.length)
    (hc : ∀ x, σ.Dom x → circuitOutput d x = circuitOutput σ.c x)
    (hr : ∀ i, referencesInput d i = true → referencesInput σ.c i = true) : False := by
  exact h.no_shorter d hw hc (fun i hi => h.inst.pre.covers i (hr i hi)) hg
    (Nat.add_le_add (Nat.le_of_lt hg) (reads_mono11 σ hr))

theorem Min11.live {σ : State145} (h : Min11 σ) : LiveGates145 σ.c := by
  intro j hj
  rcases Nat.eq_zero_or_pos (ports145 σ.c (.gate j)) with he | he
  · have hn := noRefTo_of_ports145 j σ.c he
    have hl := deleteGate_length145 j σ.c (by omega)
    exact (h.no_deletion (WFFrom_deleteGate j σ.c (by omega) h.inst.pre.wf hn)
      (by omega) (fun x _ => output_deleteGate145 j σ.c hj hn x)
      (referencesInput_deleteGate_imp j σ.c)).elim
  · exact he

/-- Restore the output phase for free after the last bypass. -/
theorem cascade11 (c : Circuit) (hw : WF c) (hl : LiveOrFree145 c)
    (ha : ¬ Affine145 (circuitOutput c)) :
    ∃ d : Circuit, WF d ∧ (∀ x, circuitOutput d x = circuitOutput c x) ∧
      (∀ i, referencesInput d i = true → referencesInput c i = true) ∧
      d.length + cp145 c ≤ c.length := by
  obtain ⟨d, t, hw', ho, hr, _, hg⟩ := cascade_both145 c.length c rfl hw hl ha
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

theorem Inst11.cascade {τ : State145} (ht : Inst11 τ) (hl : LiveOrFree145 τ.c)
    (hp : 10 < phi11 τ) :
    ∃ d : Circuit, Inst11 { τ with c := d } ∧
      vWeight37 { τ with c := d } + cp145 τ.c ≤ vWeight37 τ := by
  obtain ⟨d, hw, ho, hr, hg⟩ := cascade11 τ.c ht.pre.wf hl (ht.not_affine hp)
  have hrd := reads_mono11 τ hr
  refine ⟨d, ht.replace hw (fun x _ => ho x) (fun i hi => ht.pre.covers i (hr i hi)), ?_⟩
  unfold vWeight37
  change d.length + _ + _ ≤ _
  omega

/-- The pending-mark rule. A marked output would contradict `Φ > 10`.
    Other pending marks pay one gate each, including two marks that meet. -/
theorem Min11.marks {σ τ : State145} (h : Min11 σ) (ht : Inst11 τ)
    (hf : τ.Fp.length < σ.Fp.length) (hl : LiveOrFree145 τ.c) (hp : 10 < phi11 τ) :
    (vWeight37 σ : Int) - vWeight37 τ + cp145 τ.c < phi11 σ - phi11 τ := by
  obtain ⟨d, hd, hwt⟩ := ht.cascade hl hp
  have hc := h.loss hd hf
  have he : phi11 { τ with c := d } = phi11 τ := rfl
  omega

theorem clean_live11 (σ : State145) (hl : LiveGates145 σ.c) :
    LiveGates145 (clean145 σ).c := by
  intro j hj
  change 1 ≤ ports145 (subCircuit145 (cleanSub145 σ) σ.c) _
  rw [ports_sub_gate145]
  have hlen : (clean145 σ).c.length = σ.c.length := subCircuit_length145 _ _
  exact hl j (by omega)

/-- Simultaneous accounting for any list of used variables made constant on a
    subspace. Each variable and each of its ports contributes one unit. -/
theorem Min11.fixings {σ P : State145} (h : Min11 σ) (hP : P.Pre) (hc : P.c = σ.c)
    (hs : P.S = σ.S) (hf : P.Fp.length < σ.Fp.length) (hp : 10 < phi11 (clean145 P))
    (K : List Nat) (hk : K.Nodup) (hr : ∀ i ∈ K, referencesInput σ.c i = true)
    (hz : ∀ i ∈ K, zeroCol145 P.Fp P.dir i = true) :
    (K.length : Int) + pk145 K σ.c < phi11 σ - phi11 (clean145 P) := by
  have hr' : ∀ i ∈ K, referencesInput P.c i = true := hc.symm ▸ hr
  obtain ⟨ht, _, hw⟩ := clean11 hP K hk hr' hz
  have hl := clean_live11 P (by rw [hc]; exact h.live)
  have hm := h.marks ht hf (fun q hq => .inl (hl q hq)) hp
  have hρ : ∀ i ∈ K, (cleanSub145 P i).1 = none := by
    intro i hi
    simp [cleanSub145, hP.covers i (hr' i hi), hz i hi]
  have hcp : pk145 K P.c ≤ cp145 (clean145 P).c := pk_le_cp_sub145 _ K hρ P.c
  rw [hc] at hcp
  have hw' : vWeight37 P = vWeight37 σ := by simp only [vWeight37, reads145, hc, hs]
  omega

theorem Min11.input_lower {σ : State145} (h : Min11 σ) {i p : Nat}
    (hr : referencesInput σ.c i = true) (hp : p ∈ σ.Fp) (ho : σ.dir p i = true)
    (b : Bool) (hle : cost11 σ (input11 i) p b ≤ 4) :
    1 + (ports145 σ.c (.inp i) : Int) < cost11 σ (input11 i) p b := by
  have hdim := cut_dim11 (input11 i) hp b
  have hphi := h.size.2.2.2
  unfold cost11 at hle ⊢
  have h1 := h.fixings (sect145_pre h.inst.pre (input11 i) hp b) rfl rfl
    (show (cut11 σ (input11 i) p b).Fp.length < σ.Fp.length by omega)
    (show 10 < phi11 (cut11 σ (input11 i) p b) by omega) [i] (by simp)
    (by simpa using hr) (by
      intro j hj
      rw [List.mem_singleton.mp hj]
      exact cut_zero11 ho)
  rw [pk_cons_inp145 i [] (by simp), List.length_singleton] at h1
  unfold cut11
  omega

/-- Cases 1 and 2. Both halves cost exactly four, and the input has at
    most two outgoing ports. -/
theorem Min11.input {σ : State145} (h : Min11 σ) {i p : Nat}
    (hr : referencesInput σ.c i = true) (hp : p ∈ σ.Fp) (ho : σ.dir p i = true) (b : Bool) :
    cost11 σ (input11 i) p b = 4 ∧ ports145 σ.c (.inp i) ≤ 2 := by
  have ha := cost_input11 h.inst (h.inst.pre.covers i hr) hp ho b
  have hge : 1 ≤ ports145 σ.c (.inp i) := by
    obtain ⟨g, hg, hi⟩ := (referencesInput_iff145 _ _).mp hr
    exact one_le_ports145 hg hi
  have hlow : ∀ t, 4 ≤ cost11 σ (input11 i) p t := by
    intro t
    rcases Int.le_total 4 (cost11 σ (input11 i) p t) with ht | ht
    · exact ht
    · have := h.input_lower hr hp ho t ht
      have := cost_even11 σ (input11 i) p t
      omega
  have h1 := hlow b
  have h2 := hlow (!b)
  have he : cost11 σ (input11 i) p b = 4 := by split at ha <;> omega
  have := h.input_lower hr hp ho b (by omega)
  exact ⟨he, by omega⟩

theorem ports_zero11 {w : Wire} {c : Circuit}
    (hz : ∀ g ∈ c, g.lhs ≠ w ∧ g.rhs ≠ w) : ports145 c w = 0 := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    obtain ⟨hl, hr⟩ := hz g List.mem_cons_self
    rw [ports_cons145, ih (fun a ha => hz a (List.mem_cons_of_mem g ha))]
    simp [hl, hr]

theorem Min11.ports {σ : State145} (h : Min11 σ) (i : Nat) :
    ports145 σ.c (.inp i) ≤ 2 := by
  by_cases hr : referencesInput σ.c i = true
  · obtain ⟨p, hp, ho⟩ := h.inst.nonzero i (h.inst.pre.covers i hr)
    exact (h.input hr hp ho false).2
  · have hz : ∀ g ∈ σ.c, g.lhs ≠ Wire.inp i ∧ g.rhs ≠ Wire.inp i := by
      intro g hg
      exact ⟨fun he => hr ((referencesInput_iff145 _ _).mpr ⟨g, hg, .inl he⟩),
        fun he => hr ((referencesInput_iff145 _ _).mpr ⟨g, hg, .inr he⟩)⟩
    rw [ports_zero11 hz]
    omega

theorem reads_le_ports11 (σ : State145) (hS : σ.S.Nodup) : reads145 σ ≤ 2 * σ.c.length := by
  have hcount : ∀ (c : Circuit) (K : List Nat), pk145 K c ≤ 2 * c.length := by
    intro c K
    induction c with
    | nil => simp [pk145]
    | cons g c ih =>
      rw [pk_cons145, List.length_cons]
      split <;> split <;> omega
  have h1 := length_le_pk145 σ.c _ (hS.filter (referencesInput σ.c)) (by
    intro i hi
    obtain ⟨g, hg, hi'⟩ := (referencesInput_iff145 _ _).mp (List.mem_filter.mp hi).2
    exact one_le_ports145 hg hi')
  exact Nat.le_trans h1 (hcount _ _)

/-- Fixing one input leaves a nonaffine output; at least two other reads
    survive. This is the `μ ≥ 5` threshold before the first AND. -/
theorem Min11.size5 {σ : State145} (h : Min11 σ) :
    3 ≤ reads145 σ ∧ 2 ≤ σ.c.length ∧ 5 ≤ vWeight37 σ ∧ 18 ≤ phi11 σ := by
  obtain ⟨_, hu, _, hphi⟩ := h.size
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _
    (List.ne_nil_of_length_pos (show 0 < (σ.S.filter (referencesInput σ.c)).length from
      Nat.lt_of_lt_of_le (by omega) hu))
  obtain ⟨hiS, hr⟩ := List.mem_filter.mp hi
  obtain ⟨p, hp, ho⟩ := h.inst.nonzero i hiS
  have hc := (h.input hr hp ho false).1
  unfold cost11 at hc
  have ht := cut_inst11 h.inst (input11 i) hp false
  have h2 : 2 ≤ reads145 (cut11 σ (input11 i) p false) := by
    rcases Nat.le_total 2 (reads145 (cut11 σ (input11 i) p false)) with h2 | h2
    · exact h2
    · by_cases he : reads145 (cut11 σ (input11 i) p false) = 2
      · omega
      have := affine11_out _ ht (affine_of_reads_covered37 _ ht.pre.covers (by omega))
      omega
  have h3 := reads_clean145 (sect145_pre h.inst.pre (input11 i) hp false) [i] (by simp)
    (by simp [sect145, hr]) (by
      intro j hj
      rw [List.mem_singleton.mp hj]
      exact cut_zero11 ho)
  change reads145 (cut11 σ (input11 i) p false) + 1 ≤ reads145 σ at h3
  have h4 := reads_le_ports11 σ h.inst.pre.Snodup
  have h5 := h.bad
  have h6 := phi_even11 σ
  unfold pot11 at h5
  unfold vWeight37 at h5 ⊢
  omega
