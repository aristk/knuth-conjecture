import KnuthConjecture.LowerBound.Case5Second

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

/-- A gate is linear if it and all its ancestor gates are XORs (L518). -/
inductive LinGate11 (c : Circuit) : Nat → Prop
  | mk (g : Nat) (hg : g < c.length) (a : Bool) (hfn : c[g].fn = GateFn.xorLike a)
      (hl : ∀ m, c[g].lhs = Wire.gate m → LinGate11 c m)
      (hr : ∀ m, c[g].rhs = Wire.gate m → LinGate11 c m) : LinGate11 c g

theorem LinGate11.xor {c : Circuit} {g : Nat} (h : LinGate11 c g) :
    ∃ hg : g < c.length, ∃ a, c[g].fn = GateFn.xorLike a := by
  cases h with
  | mk _ hg a hfn _ _ => exact ⟨hg, a, hfn⟩

/-- The number of directed paths from the gate `r` to the gate `g`, the wires counted separately
    (L571); the empty path from `r` to itself counts once.  `n` is the fuel. -/
def paths11 (c : Circuit) (r : Nat) : Nat → Nat → Nat
  | 0, g => if g = r then 1 else 0
  | n + 1, g =>
    if g = r then 1 else
      match c[g]? with
      | none => 0
      | some gd =>
        (match gd.lhs with | .gate m => paths11 c r n m | _ => 0) +
        (match gd.rhs with | .gate m => paths11 c r n m | _ => 0)

/-- The wires into the gate `r`. -/
def preds11 (c : Circuit) (r : Nat) : List Wire :=
  match c[r]? with
  | none => []
  | some gd => [gd.lhs, gd.rhs]

/-- Reversal is unavailable for `H = g`: no gate with a unique path to `H` (possibly of length
    zero) has a predecessor of outdegree one (L773). -/
def NoReversal11 (c : Circuit) (g : Nat) : Prop :=
  ∀ r, r < c.length → paths11 c r c.length g = 1 → ∀ w ∈ preds11 c r, ports145 c w ≠ 1

theorem paths_self11 (c : Circuit) (g : Nat) : paths11 c g c.length g = 1 := by
  cases hn : c.length with
  | zero => simp [paths11]
  | succ n => simp [paths11]

/-- `τ` is the restriction and rewrite of the linear gate `g` of `σ`, with `d` units left for the
    marks of `g`: the decrease of `Φ` is the eliminated nodes (`μ`) plus all the marks of `τ`,
    minus the marks that are the uses of `g` itself, plus `d`.  The rewrite is live and keeps
    `Φ > 10`, as `Min11.marks` needs. -/
def Paid11 (σ τ : State145) (g d : Nat) : Prop :=
  Inst11 τ ∧ τ.Fp.length < σ.Fp.length ∧ LiveOrFree145 τ.c ∧ 10 < phi11 τ ∧
    phi11 σ - phi11 τ ≤
      (vWeight37 σ : Int) - vWeight37 τ + cp145 τ.c - ports145 σ.c (Wire.gate g) + d

/-- `sec:linear` (L550-558 and L707-712), taken from the paper.  `general`: for each preferred
    bit `b` the restriction makes `H = c` with `d <= 3` if `c = b` and `d <= 2` otherwise.
    `strong`: if reversal is unavailable and a predecessor of `H` is a gate, `d <= 2`. -/
structure HLinear11 : Prop where
  general : ∀ σ : State145, Min11 σ → ∀ (g : Nat) (b : Bool), LinGate11 σ.c g → g + 1 < σ.c.length →
    ∃ (τ : State145) (c : Bool), Paid11 σ τ g (if c = b then 3 else 2)
  strong : ∀ σ : State145, Min11 σ → ∀ g : Nat, LinGate11 σ.c g → g + 1 < σ.c.length →
    NoReversal11 σ.c g → (∃ m, Wire.gate m ∈ preds11 σ.c g) → ∃ τ : State145, Paid11 σ τ g 2

/-- The marks of `g` pay `d`: contradiction with the minimum. -/
theorem Paid11.false {σ τ : State145} {g d : Nat} (h : Min11 σ) (hP : Paid11 σ τ g d)
    (hd : d ≤ ports145 σ.c (Wire.gate g)) : False := by
  obtain ⟨ht, hf, hl, hp, hineq⟩ := hP
  have hm := h.marks ht hf hl hp
  omega

theorem reader_of_ports11 : ∀ (c : Circuit) (w : Wire), 1 ≤ ports145 c w →
    ∃ gd ∈ c, gd.lhs = w ∨ gd.rhs = w
  | [], w, h => by simp [ports145] at h
  | g :: t, w, h => by
    rw [ports_cons145] at h
    by_cases e1 : g.lhs = w
    · exact ⟨g, List.mem_cons_self, Or.inl e1⟩
    · by_cases e2 : g.rhs = w
      · exact ⟨g, List.mem_cons_self, Or.inr e2⟩
      · simp only [e1, e2, ite_false] at h
        obtain ⟨gd, hgd, hr⟩ := reader_of_ports11 t w (by omega)
        exact ⟨gd, List.mem_cons_of_mem _ hgd, hr⟩

theorem Min11.not_last11 {σ : State145} (h : Min11 σ) {g : Nat}
    (hp : 1 ≤ ports145 σ.c (Wire.gate g)) : g + 1 < σ.c.length := by
  obtain ⟨gd, hgd, hr⟩ := reader_of_ports11 σ.c _ hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hgd
  have hwf := WFFrom_get 0 σ.c h.inst.pre.wf j hj
  have hwl : wireRefOk j σ.c[j].lhs := by simpa using hwf.1
  have hwr : wireRefOk j σ.c[j].rhs := by simpa using hwf.2
  rcases hr with hr | hr
  · rw [hr] at hwl
    simp [wireRefOk] at hwl
    omega
  · rw [hr] at hwr
    simp [wireRefOk] at hwr
    omega

/-- **Case 6** of the manual: a linear gate of outdegree at least three does not occur. -/
theorem Min11.case6 (hL : HLinear11) {σ : State145} (h : Min11 σ) {g : Nat}
    (hg : LinGate11 σ.c g) (hports : 3 ≤ ports145 σ.c (Wire.gate g)) : False := by
  have hgl : g + 1 < σ.c.length := h.not_last11 (by omega)
  obtain ⟨τ, c, hP⟩ := hL.general σ h g false hg hgl
  refine hP.false h ?_
  split <;> omega

/-- **Case 7** of the manual: a linear gate of outdegree two for which reversal is unavailable
    does not occur. -/
theorem Min11.case7 (hL : HLinear11) {σ : State145} (h : Min11 σ) {g : Nat}
    (hg : LinGate11 σ.c g) (hports : 2 ≤ ports145 σ.c (Wire.gate g))
    (hno : NoReversal11 σ.c g) : False := by
  have hgl : g + 1 < σ.c.length := h.not_last11 (by omega)
  have hjl : g < σ.c.length := by omega
  obtain ⟨_, a, hfn⟩ := hg.xor
  have hop := h.operands hjl
  have hpr : preds11 σ.c g = [σ.c[g].lhs, σ.c[g].rhs] := by
    unfold preds11
    rw [List.getElem?_eq_getElem hjl]
  by_cases hgate : ∃ m, Wire.gate m ∈ preds11 σ.c g
  · obtain ⟨τ, hP⟩ := hL.strong σ h g hg hgl hno hgate
    exact hP.false h hports
  · have hl : ∃ i, σ.c[g].lhs = Wire.inp i := by
      cases hh : σ.c[g].lhs with
      | inp i => exact ⟨i, rfl⟩
      | const b => exact absurd hh (hop.1 b).1
      | gate m =>
        exact absurd ⟨m, by rw [hpr, hh]; simp⟩ hgate
    have hr : ∃ j, σ.c[g].rhs = Wire.inp j := by
      cases hh : σ.c[g].rhs with
      | inp j => exact ⟨j, rfl⟩
      | const b => exact absurd hh (hop.1 b).2
      | gate m =>
        exact absurd ⟨m, by rw [hpr, hh]; simp⟩ hgate
    obtain ⟨i, hli⟩ := hl
    obtain ⟨j, hrj⟩ := hr
    have hgd : σ.c[g] = ⟨GateFn.xorLike a, Wire.inp i, Wire.inp j⟩ := by
      have e : σ.c[g] = ⟨σ.c[g].fn, σ.c[g].lhs, σ.c[g].rhs⟩ := rfl
      rw [hfn, hli, hrj] at e
      exact e
    have hij : i ≠ j := fun e => hop.2 (by rw [hli, hrj, e])
    have hir : referencesInput σ.c i = true :=
      referencesInput_of_wire σ.c σ.c[g] (List.getElem_mem hjl) i (Or.inl hli)
    have hjr : referencesInput σ.c j = true :=
      referencesInput_of_wire σ.c σ.c[g] (List.getElem_mem hjl) j (Or.inr hrj)
    obtain ⟨p, hp, hpl⟩ := h.inst.distinct i (h.inst.pre.covers i hir) j
      (h.inst.pre.covers j hjr) hij
    exact h.case5 a hgl hgd hij hp hpl hports
