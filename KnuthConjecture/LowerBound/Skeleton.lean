import KnuthConjecture.Charts.AffineChartState
import KnuthConjecture.Charts.Size23by9B2
import KnuthConjecture.Charts.V14over5Normalize
import KnuthConjecture.Charts.V3n7Skeleton

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

/-- An instance of Theorem 1: a sound chart and target whose coordinates are nonconstant and
    pairwise distinct as forms, so that every coordinate is a group of its own. -/
structure Inst11 (σ : State145) : Prop where
  pre : σ.Pre
  nonzero : ∀ i ∈ σ.S, ∃ p ∈ σ.Fp, σ.dir p i = true
  distinct : ∀ i ∈ σ.S, ∀ j ∈ σ.S, i ≠ j → ∃ p ∈ σ.Fp, σ.dir p i ≠ σ.dir p j

theorem inst11_of_normal {σ : State145} (h : σ.Normal) : Inst11 σ :=
  ⟨h.pre, h.nonzero, h.distinct⟩

/-- `Φ = 6 dim S - 2 a - 6 b` (`eq:potential`): `a = m` groups with nonconstant sum (the real
    coordinates) and `b` groups with constant sum (the auxiliary ones). -/
def phi11 (σ : State145) : Int :=
  6 * (σ.Fp.length : Int) - 2 * (σ.Re.length : Int) - 6 * (aux145 σ : Int)

/-- `Φ - μ` with `μ = G + U` (`vWeight37`). -/
def pot11 (σ : State145) : Int := phi11 σ - (vWeight37 σ : Int)

/-- The order of the minimum counterexample: `(dim S, n, μ, G)`, lexicographically. -/
def Lt11 (τ σ : State145) : Prop :=
  τ.Fp.length < σ.Fp.length ∨ (τ.Fp.length = σ.Fp.length ∧
    (τ.S.length < σ.S.length ∨ (τ.S.length = σ.S.length ∧
      (vWeight37 τ < vWeight37 σ ∨ (vWeight37 τ = vWeight37 σ ∧ τ.c.length < σ.c.length)))))

/-- At `b = 0` every pivot is real, so the real forms have rank `f`: an instance is normal. -/
theorem normal_of_inst11 {σ : State145} (h : Inst11 σ) (h0 : aux145 σ = 0) : σ.Normal := by
  have hpr : ∀ p ∈ σ.Fp, p ∈ σ.Re := by
    intro p hp
    have hpS := h.pre.pivotsSub p hp
    by_cases hpR : p ∈ σ.Re
    · exact hpR
    · exfalso
      have hsub : ∀ x ∈ σ.Re, x ∈ σ.S.erase p := by
        intro x hx
        have hxp : x ≠ p := fun e => hpR (e ▸ hx)
        exact (List.mem_erase_of_ne hxp).mpr (h.pre.realSub x hx)
      have hle := chartList_length_le_of_nodup_subset σ.Re (σ.S.erase p) h.pre.Renodup hsub
      have hlen := List.length_erase_of_mem hpS
      have hpos : 0 < σ.S.length := List.length_pos_of_mem hpS
      unfold aux145 at h0
      omega
  exact
    { wf := h.pre.wf, Snodup := h.pre.Snodup, Renodup := h.pre.Renodup,
      realSub := h.pre.realSub, covers := h.pre.covers, chart := h.pre.chart,
      pivotsSub := h.pre.pivotsSub, nonzero := h.nonzero, distinct := h.distinct,
      realSpan := fun _ hm p hp => hm p (hpr p hp), correct := h.pre.correct }

theorem inst11_of_inst37 {σ : State145} (h : Inst37 σ) : Inst11 σ := inst11_of_normal h.normal

/-- At `b = 0` an accepting instance of Theorem 1 is an instance of Theorem 2 of the `3n-7`
    paper. -/
theorem inst37_of_inst11 {σ : State145} (h : Inst11 σ) (ha : σ.Accepting) (h0 : aux145 σ = 0) :
    Inst37 σ :=
  ⟨normal_of_inst11 h h0, ha, h0⟩

theorem pot11_eq_pot37 {σ : State145} (h0 : aux145 σ = 0) : pot11 σ = pot37 σ := by
  unfold pot11 phi11 pot37
  rw [h0]
  omega

/-- Theorem 1 (`thm:main`): `μ ≥ Φ - 11` at every instance. -/
def HMain11 : Prop := ∀ σ : State145, Inst11 σ → pot11 σ ≤ 11

/-- The induction step: an instance with `Φ - μ ≥ 12` all of whose smaller instances satisfy
    Theorem 1 does not exist. -/
def HStep11 : Prop :=
  ∀ σ : State145, Inst11 σ → 12 ≤ pot11 σ →
    (∀ τ : State145, Inst11 τ → Lt11 τ σ → pot11 τ ≤ 11) → False

/-- Rule 1 of the manual: at a minimum counterexample, an instance below it loses less of `μ`
    than of `Φ`. -/
theorem rule1_11 {σ τ : State145} (hp : 12 ≤ pot11 σ)
    (ih : ∀ τ : State145, Inst11 τ → Lt11 τ σ → pot11 τ ≤ 11) (hτ : Inst11 τ)
    (hlt : Lt11 τ σ) :
    (vWeight37 σ : Int) - (vWeight37 τ : Int) < phi11 σ - phi11 τ := by
  have h := ih τ hτ hlt
  unfold pot11 at hp h
  omega

/-- Theorem 1 from the step, by induction on `(dim S, n, μ, G)`. -/
theorem main11_of_step (hstep : HStep11) (σ : State145) (hi : Inst11 σ) : pot11 σ ≤ 11 := by
  by_cases h : pot11 σ ≤ 11
  · exact h
  have ih : ∀ τ : State145, Inst11 τ → Lt11 τ σ → pot11 τ ≤ 11 :=
    fun τ h1 _ => main11_of_step hstep τ h1
  exact (hstep σ hi (by omega) ih).elim
termination_by (σ.Fp.length, σ.S.length, vWeight37 σ, σ.c.length)
decreasing_by
  rename_i h
  rcases h with h | ⟨e1, h | ⟨e2, h | ⟨e3, h⟩⟩⟩
  · exact Prod.Lex.left _ _ h
  · rw [e1]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ h)
  · rw [e1, e2]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h))
  · rw [e1, e2, e3]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ h))

/-- The full cube of a correct circuit is an instance; no accepting point is needed. -/
theorem inst11_fullState (n : Nat) (c : Circuit) (sign : Nat → Bool) (r : Nat)
    (x0 : Nat → Bool) (hwf : WF c) (hinp : InputsInUniverse c n)
    (hcorrect : CorrectOnCoset sign r (List.range n) c x0 (fullDirs n)) :
    Inst11 (fullState145 c sign r x0 n) :=
  inst11_of_normal (fullState145_normal n c sign r x0 hwf hinp hcorrect)

/-- On the full cube `Φ = 6 n - 2 n = 4 n`. -/
theorem phi11_fullState (c : Circuit) (sign : Nat → Bool) (r : Nat) (x0 : Nat → Bool) (n : Nat) :
    phi11 (fullState145 c sign r x0 n) = 4 * (n : Int) := by
  have h1 : (fullState145 c sign r x0 n).Fp.length = n := by simp [fullState145]
  have h2 : (fullState145 c sign r x0 n).Re.length = n := by simp [fullState145]
  have h3 : aux145 (fullState145 c sign r x0 n) = 0 := by simp [aux145, fullState145]
  unfold phi11
  rw [h1, h2, h3]
  omega

theorem pot11_fullState (c : Circuit) (sign : Nat → Bool) (r : Nat) (x0 : Nat → Bool) (n : Nat) :
    pot11 (fullState145 c sign r x0 n) =
      4 * (n : Int) - (c.length : Int) - (reads145 (fullState145 c sign r x0 n) : Int) := by
  have h3 : (fullState145 c sign r x0 n).c.length = c.length := rfl
  unfold pot11 vWeight37
  rw [phi11_fullState, h3]
  omega

/-- Theorem 1 on the full cube: `4 n ≤ G + U + 11` with `U ≤ n`, so `3 n ≤ G + 11`. -/
theorem fullcube11_bound (hmain : HMain11) (sign : Nat → Bool) (n : Nat)
    (c : Circuit) (r : Nat) (x0 : Nat → Bool) (hwf : WF c) (hinp : InputsInUniverse c n)
    (hcorrect : CorrectOnCoset sign r (List.range n) c x0 (fullDirs n)) :
    3 * n ≤ c.length + 11 := by
  have h := hmain _ (inst11_fullState n c sign r x0 hwf hinp hcorrect)
  rw [pot11_fullState] at h
  have hu : reads145 (fullState145 c sign r x0 n) ≤ n := by
    unfold reads145 fullState145
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  omega

/-- **`3 n - 11` OVER `B_2`, FROM THEOREM 1.**  Any well-formed fan-in-two circuit with
    arbitrary gate functions and any designated output that computes `GMOD3 sign r` on
    `x_0, ..., x_{n-1}` has `G + 11 ≥ 3 n`. -/
theorem size_ge_3n_11_GMOD3_B2_of_main (hmain : HMain11) (sign : Nat → Bool) (n : Nat)
    (C : B2Circuit) (r : Nat) (hwf : C.WF)
    (hcorrect : ∀ x, C.output x = GMOD3 sign r (List.range n) x) :
    C.gates.length + 11 ≥ 3 * n := by
  by_cases hn : 3 ≤ n
  · obtain ⟨hgates, hout⟩ := hwf
    have hnd : (List.range n).Nodup := List.nodup_range
    have h0 : 0 ∈ List.range n := List.mem_range.mpr (by omega)
    have h1 : 1 ∈ List.range n := List.mem_range.mpr (by omega)
    have h2 : 2 ∈ List.range n := List.mem_range.mpr (by omega)
    cases hC : C.out with
    | gate j =>
        rw [hC] at hout
        have hj : j < C.gates.length := by simpa [wireRefOk] using hout
        let c := (C.gates.take (j + 1)).map embedGate
        have hlen : c.length = j + 1 := by
          simp only [c, List.length_map, List.length_take]
          omega
        have hwfc : WF c := WFFrom_embed 0 _ (B2WFFrom_take (j + 1) 0 C.gates hgates)
        have hcor : CorrectOn sign r (List.range n) c := by
          intro x
          have hx := hcorrect x
          unfold B2Circuit.output at hx
          rw [hC] at hx
          unfold circuitOutput
          rw [runCircuitAux_embed, runB2Aux_take,
            getLastD_take_succ _ j (by rw [runB2Aux_length]; exact hj)]
          exact hx
        have hwf' := WFFrom_clampInputs n 0 c hwfc
        have hcor' := correctOn_clampInputs sign r n c hcor
        have h := fullcube11_bound hmain sign n (clampInputs n c) r (fun _ => false)
          hwf' (inputsInUniverse_clampInputs n c)
          (CorrectOnCoset_of_CorrectOn sign r (List.range n) (clampInputs n c)
            (fun _ => false) (fullDirs n) hcor')
        rw [clampInputs_length, hlen] at h
        omega
    | inp i =>
        exfalso
        have hfun : GMOD3 sign r (List.range n) = fun x => x i := by
          funext x
          rw [← hcorrect x]
          unfold B2Circuit.output
          rw [hC]
          rfl
        have hd : HasDegLE (GMOD3 sign r (List.range n)) 1 := by
          rw [hfun]
          exact hasDegLE_inp i
        exact not_hasDegLE_one_GMOD3 sign r (List.range n) hnd 0 1 2 (by omega) (by omega)
          (by omega) h0 h1 h2 hd
    | const b =>
        exfalso
        have hfun : GMOD3 sign r (List.range n) = fun _ => b := by
          funext x
          rw [← hcorrect x]
          unfold B2Circuit.output
          rw [hC]
          rfl
        have hd : HasDegLE (GMOD3 sign r (List.range n)) 1 := by
          rw [hfun]
          exact hasDegLE_mono (hasDegLE_const b) (by decide)
        exact not_hasDegLE_one_GMOD3 sign r (List.range n) hnd 0 1 2 (by omega) (by omega)
          (by omega) h0 h1 h2 hd
  · omega
