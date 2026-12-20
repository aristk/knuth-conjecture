import KnuthConjecture.LowerBound.Case8

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

/-- The value of the wire `w` in the run of `c` on `x`. -/
def wv11 (c : Circuit) (x : Nat → Bool) (w : Wire) : Bool := getWire x (runCircuitAux x [] c) w

/-- The value of the gate `g` in the run of `c` on `x`. -/
def gv11 (c : Circuit) (g : Nat) (x : Nat → Bool) : Bool := (runCircuitAux x [] c).getD g false

/-- The linear part of the gate `g`: its value minus its value on the zero input. -/
def lsig11 (c : Circuit) (g : Nat) : Signal11 :=
  fun x => xor (gv11 c g x) (gv11 c g (fun _ => false))

theorem wv_gate11 (c : Circuit) (x : Nat → Bool) (k : Nat) :
    wv11 c x (Wire.gate k) = gv11 c k x := rfl

theorem gv_eval11 {c : Circuit} (hwf : WF c) {g : Nat} (hg : g < c.length) (x : Nat → Bool) :
    gv11 c g x = evalGate c[g].fn (wv11 c x c[g].lhs) (wv11 c x c[g].rhs) :=
  runCircuitAux_getD_eq_evalGate c hwf x g hg

/-- The affine law of a wire. -/
def AffWire11 (c : Circuit) (w : Wire) : Prop :=
  ∀ x y, wv11 c (xorDir x y) w = xor (wv11 c x w) (xor (wv11 c y w) (wv11 c (fun _ => false) w))

theorem affWire_inp11 (c : Circuit) (i : Nat) : AffWire11 c (Wire.inp i) := by
  intro x y
  simp [wv11, getWire, xorDir]

theorem affWire_const11 (c : Circuit) (b : Bool) : AffWire11 c (Wire.const b) := by
  intro x y
  cases b <;> rfl

/-- The value of a linear gate obeys the affine law. -/
theorem linGate_affine11 {c : Circuit} (hwf : WF c) {g : Nat} (h : LinGate11 c g) :
    ∀ x y, gv11 c g (xorDir x y)
      = xor (gv11 c g x) (xor (gv11 c g y) (gv11 c g (fun _ => false))) := by
  induction h with
  | mk g hg a hfn hl hr ihl ihr =>
    have hw : ∀ w : Wire, (∀ m, w = Wire.gate m → LinGate11 c m) →
        (∀ m, w = Wire.gate m → ∀ x y, gv11 c m (xorDir x y)
          = xor (gv11 c m x) (xor (gv11 c m y) (gv11 c m (fun _ => false)))) →
        AffWire11 c w := by
      intro w _ ih
      cases w with
      | inp i => exact affWire_inp11 c i
      | const b => exact affWire_const11 c b
      | gate m => exact ih m rfl
    have hL := hw c[g].lhs hl ihl
    have hR := hw c[g].rhs hr ihr
    intro x y
    rw [gv_eval11 hwf hg, gv_eval11 hwf hg, gv_eval11 hwf hg, gv_eval11 hwf hg, hfn, hL x y,
      hR x y]
    show xor (xor _ _) a = _
    generalize wv11 c x c[g].lhs = u1
    generalize wv11 c y c[g].lhs = u2
    generalize wv11 c (fun _ => false) c[g].lhs = u3
    generalize wv11 c x c[g].rhs = v1
    generalize wv11 c y c[g].rhs = v2
    generalize wv11 c (fun _ => false) c[g].rhs = v3
    cases u1 <;> cases u2 <;> cases u3 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases a <;> rfl

theorem linGate_boolLinear11 {c : Circuit} (hwf : WF c) {g : Nat} (h : LinGate11 c g) :
    BoolLinearForm (lsig11 c g) := by
  constructor
  · unfold lsig11
    exact Bool.xor_self _
  · intro x y
    unfold lsig11
    rw [linGate_affine11 hwf h x y]
    cases gv11 c g x <;> cases gv11 c g y <;> cases gv11 c g (fun _ => false) <;> rfl

/-- A Boolean linear form that vanishes on the directions vanishes on their span. -/
theorem lin_span_zero11 {l : (Nat → Bool) → Bool} (hl : BoolLinearForm l) :
    ∀ (D : List (Nat → Bool)), (∀ d ∈ D, l d = false) → ∀ mask : List Bool,
      l (spanShift D mask) = false
  | [], _, mask => by
    have : spanShift [] mask = fun _ => false := by
      cases mask <;> rfl
    rw [this]
    exact hl.zero
  | d :: ds, hD, mask => by
    cases mask with
    | nil =>
      have : spanShift (d :: ds) [] = fun _ => false := rfl
      rw [this]
      exact hl.zero
    | cons m ms =>
      have ih := lin_span_zero11 hl ds (fun e he => hD e (List.mem_cons_of_mem _ he)) ms
      cases m
      · have : spanShift (d :: ds) (false :: ms) = spanShift ds ms := by
          funext i
          rfl
        rw [this]
        exact ih
      · have : spanShift (d :: ds) (true :: ms) = xorDir d (spanShift ds ms) := by
          funext i
          rfl
        rw [this, hl.map_xor, hD d List.mem_cons_self, ih]
        rfl

/-- On the domain, the gate is its linear part plus its value at zero. -/
theorem gv_dom11 (c : Circuit) (g : Nat) (y : Nat → Bool) :
    gv11 c g y = xor (lsig11 c g y) (gv11 c g (fun _ => false)) := by
  unfold lsig11
  cases gv11 c g y <;> cases gv11 c g (fun _ => false) <;> rfl

/-- A linear gate of a minimum counterexample has a pivot on which its linear part is true. -/
theorem Min11.lin_pivot11 {σ : State145} (h : Min11 σ) {g : Nat} (hg : g < σ.c.length)
    (hL : LinGate11 σ.c g) : ∃ p ∈ σ.Fp, lsig11 σ.c g (σ.dir p) = true := by
  by_cases hex : ∃ p ∈ σ.Fp, lsig11 σ.c g (σ.dir p) = true
  · exact hex
  exfalso
  have hlin := linGate_boolLinear11 h.inst.pre.wf hL
  have hzero : ∀ d ∈ chartDirs σ.Fp σ.dir, lsig11 σ.c g d = false := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    cases hv : lsig11 σ.c g (σ.dir p)
    · rfl
    · exact absurd ⟨p, hp, hv⟩ hex
  refine h.nonconstant hg (gv11 σ.c g σ.x0) (fun x hx => ?_)
  obtain ⟨mask, rfl⟩ := hx
  have hs := lin_span_zero11 hlin _ hzero mask
  have hA := linGate_affine11 h.inst.pre.wf hL σ.x0 (spanShift (chartDirs σ.Fp σ.dir) mask)
  show gv11 σ.c g (fun i => xor (σ.x0 i) (spanShift (chartDirs σ.Fp σ.dir) mask i)) = _
  change gv11 σ.c g (xorDir σ.x0 (spanShift (chartDirs σ.Fp σ.dir) mask)) = _
  rw [hA]
  unfold lsig11 at hs
  generalize gv11 σ.c g (spanShift (chartDirs σ.Fp σ.dir) mask) = a at hs ⊢
  generalize gv11 σ.c g (fun _ => false) = b at hs ⊢
  generalize gv11 σ.c g σ.x0 = c0
  cases a <;> cases b <;> cases c0 <;> simp_all

/-- On the half `l = e` of the domain, the gate takes the constant value `e ⊕ gv 0`. -/
theorem gv_cut11 (c : Circuit) (g : Nat) {y : Nat → Bool} {e : Bool}
    (hy : lsig11 c g y = e) : gv11 c g y = xor e (gv11 c g (fun _ => false)) := by
  rw [gv_dom11 c g y, hy]
