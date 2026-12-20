import KnuthConjecture.LowerBound.Linear

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

/-- The bonus for blocking together with `sec:linear` (L721-735 and L786-789).  `H = g` is a
    linear gate read by the gate `M = gd` which the value `bb` of `H` blocks, and the other
    factor of `M` is a later gate `y` of outdegree at least two.  Then the preferred value
    `H = bb` either arrives and gains the unit for blocking `M` (`d <= 3 - 1`), or the opposite
    one arrives with `d <= 2`; in both cases two units remain. -/
structure HBlock11 : Prop where
  block : ∀ σ : State145, Min11 σ → ∀ (g m y : Nat) (gd : GateDef) (bb c0 : Bool),
    LinGate11 σ.c g → σ.c[m]? = some gd → g < y →
    2 ≤ ports145 σ.c (Wire.gate y) →
    ((gd.lhs = Wire.gate g ∧ gd.rhs = Wire.gate y ∧ ∀ v, evalGate gd.fn bb v = c0) ∨
      (gd.rhs = Wire.gate g ∧ gd.lhs = Wire.gate y ∧ ∀ v, evalGate gd.fn v bb = c0)) →
    ∃ τ : State145, Paid11 σ τ g 2

theorem linGate_of_prefix11 {c : Circuit} (hwf : WF c) (m : Nat)
    (hfirst : ∀ j (hj : j < c.length), j < m → ∃ a, c[j].fn = GateFn.xorLike a) :
    ∀ g, g < m → g < c.length → LinGate11 c g := by
  intro g
  induction g using Nat.strongRecOn with
  | _ g ih =>
    intro hgm hgl
    obtain ⟨a, hfn⟩ := hfirst g hgl hgm
    have hwfg := WFFrom_get 0 c hwf g hgl
    have hwl : wireRefOk g c[g].lhs := by simpa using hwfg.1
    have hwr : wireRefOk g c[g].rhs := by simpa using hwfg.2
    refine LinGate11.mk g hgl a hfn (fun k hk => ?_) (fun k hk => ?_)
    · rw [hk] at hwl
      simp only [wireRefOk] at hwl
      exact ih k hwl (by omega) (by omega)
    · rw [hk] at hwr
      simp only [wireRefOk] at hwr
      exact ih k hwr (by omega) (by omega)

/-- **Case 8, the first half**: a factor `H` of the first AND which is a gate of outdegree two,
    the other factor having outdegree at least two. -/
theorem Min11.case8a (hL : HLinear11) (hB : HBlock11) {σ : State145} (h : Min11 σ) {m g : Nat}
    (hml : m < σ.c.length)
    (hfirst : ∀ j (hj : j < σ.c.length), j < m → ∃ a, σ.c[j].fn = GateFn.xorLike a)
    (a b c0 : Bool) (hfn : σ.c[m].fn = GateFn.andLike a b c0) (w : Wire)
    (hy : (σ.c[m].lhs = Wire.gate g ∧ σ.c[m].rhs = w) ∨
      (σ.c[m].rhs = Wire.gate g ∧ σ.c[m].lhs = w))
    (hg2 : 2 ≤ ports145 σ.c (Wire.gate g)) (hw2 : 2 ≤ ports145 σ.c w)
    (hearly : ∀ y, (σ.c[m].lhs = Wire.gate y ∨ σ.c[m].rhs = Wire.gate y) →
      ports145 σ.c (Wire.gate y) = 2 → g ≤ y) : False := by
  have hop := h.operands hml
  have hwfm := WFFrom_get 0 σ.c h.inst.pre.wf m hml
  have hwl : wireRefOk m σ.c[m].lhs := by simpa using hwfm.1
  have hwr : wireRefOk m σ.c[m].rhs := by simpa using hwfm.2
  have hgm : g < m := by
    rcases hy with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e] at hwl
      simpa [wireRefOk] using hwl
    · rw [e] at hwr
      simpa [wireRefOk] using hwr
  have hLin : ∀ k, k < m → LinGate11 σ.c k := fun k hk =>
    linGate_of_prefix11 h.inst.pre.wf m hfirst k hk (by omega)
  have hmem : ∀ k : Nat, k < m → k < σ.c.length := fun k hk => by omega
  cases hww : w with
  | const bw =>
    rcases hy with ⟨_, e⟩ | ⟨_, e⟩
    · exact (hop.1 bw).2 (by rw [e, hww])
    · exact (hop.1 bw).1 (by rw [e, hww])
  | inp i =>
    have hread : σ.c[m].lhs = Wire.inp i ∨ σ.c[m].rhs = Wire.inp i := by
      rcases hy with ⟨_, e⟩ | ⟨_, e⟩
      · exact Or.inr (by rw [e, hww])
      · exact Or.inl (by rw [e, hww])
    rw [hww] at hw2
    exact h.case3 hml a b c0 hfn hread hw2
  | gate y =>
    have hyr : σ.c[m].lhs = Wire.gate y ∨ σ.c[m].rhs = Wire.gate y := by
      rcases hy with ⟨_, e⟩ | ⟨_, e⟩
      · exact Or.inr (by rw [e, hww])
      · exact Or.inl (by rw [e, hww])
    have hym : y < m := by
      rcases hyr with e | e
      · rw [e] at hwl
        simpa [wireRefOk] using hwl
      · rw [e] at hwr
        simpa [wireRefOk] using hwr
    rw [hww] at hw2
    have hy2 : ports145 σ.c (Wire.gate y) = 2 := by
      rcases Nat.lt_or_ge (ports145 σ.c (Wire.gate y)) 3 with h3 | h3
      · omega
      · exact (h.case6 hL (hLin y hym) h3).elim
    have hgy : g ≤ y := hearly y hyr hy2
    have hne : g ≠ y := by
      intro e
      rcases hy with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hop.2 (by rw [e1, e2, hww, e])
      · exact hop.2 (by rw [e1, e2, hww, e])
    have hgy' : g < y := by omega
    have hblk : (∀ v, evalGate σ.c[m].fn a v = c0) ∧ (∀ v, evalGate σ.c[m].fn v b = c0) := by
      constructor <;> intro v <;> rw [hfn] <;> cases a <;> cases b <;> cases c0 <;> cases v <;> rfl
    have hgd : σ.c[m]? = some σ.c[m] := List.getElem?_eq_getElem hml
    rcases hy with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · obtain ⟨τ, hP⟩ := hB.block σ h g m y σ.c[m] a c0 (hLin g hgm) hgd hgy' (by omega)
        (Or.inl ⟨e1, by rw [e2, hww], hblk.1⟩)
      exact hP.false h hg2
    · obtain ⟨τ, hP⟩ := hB.block σ h g m y σ.c[m] b c0 (hLin g hgm) hgd hgy' (by omega)
        (Or.inr ⟨e1, by rw [e2, hww], hblk.2⟩)
      exact hP.false h hg2
