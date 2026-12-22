import KnuthConjecture.Foundations.GateEliminationSubstitution

/-- **The dichotomy claimed in the file header, made precise.** Fixing
    the FIRST argument of any `GateFn` to any value `v` always leaves
    either a genuine constant (only possible for `andLike`, at
    `v = a`) or a "wire" `y ↦ xor y s` (`xorLike`, always; `andLike`,
    at `v ≠ a`) — never anything else. -/
theorem evalGate_degenerate (g : GateFn) (v : Bool) :
    (∃ b, ∀ y, evalGate g v y = b) ∨ (∃ s, ∀ y, evalGate g v y = xor y s) := by
  cases g with
  | xorLike a =>
    refine Or.inr ⟨xor v a, fun y => ?_⟩
    cases v <;> cases y <;> cases a <;> rfl
  | andLike a b c =>
    by_cases hv : v = a
    · refine Or.inl ⟨c, fun y => ?_⟩
      rw [hv]
      cases a <;> cases b <;> cases c <;> cases y <;> rfl
    · refine Or.inr ⟨xor b c, fun y => ?_⟩
      have hva : v = !a := by cases v <;> cases a <;> simp_all
      rw [hva]
      cases a <;> cases b <;> cases c <;> cases y <;> rfl

/-- Absorb "this wire's true value is `xor raw s`" into a `GateFn`'s
    bias for its FIRST argument: `evalGate (absorbXorFirst s g) raw y =
    evalGate g (xor raw s) y` for every `raw y` (see
    `evalGate_absorbXorFirst`). Works uniformly for both gate kinds —
    `xorLike`'s single bias and `andLike`'s first-slot bias `a` both
    just get XORed with `s`. -/
def absorbXorFirst (s : Bool) : GateFn → GateFn
  | .xorLike a     => .xorLike (xor a s)
  | .andLike a b c => .andLike (xor a s) b c

/-- Same as `absorbXorFirst`, but for the SECOND argument — hits `b`
    instead of `a` for `andLike` (recall `evalGate` is NOT symmetric in
    its two `andLike` slots, same asymmetry already noted in
    `GateElimination73.lean`). -/
def absorbXorSecond (s : Bool) : GateFn → GateFn
  | .xorLike a     => .xorLike (xor a s)
  | .andLike a b c => .andLike a (xor b s) c

theorem evalGate_absorbXorFirst (s raw y : Bool) (g : GateFn) :
    evalGate (absorbXorFirst s g) raw y = evalGate g (xor raw s) y := by
  cases g <;> simp [absorbXorFirst, evalGate] <;> cases s <;> cases raw <;> simp [Bool.xor_comm]

theorem evalGate_absorbXorSecond (s raw y : Bool) (g : GateFn) :
    evalGate (absorbXorSecond s g) y raw = evalGate g y (xor raw s) := by
  cases g <;> simp [absorbXorSecond, evalGate] <;> cases s <;> cases y <;> simp [Bool.xor_comm]

/-- Rewire wire references: any `Wire.gate p` becomes `z`; everything
    else is untouched. -/
def rewireWire (p : Nat) (z : Wire) : Wire → Wire
  | .gate q => if q = p then z else .gate q
  | w       => w

/-- Rewire a consumer gate: if it reads `Wire.gate p` on `lhs` and/or
    `rhs`, redirect that side to `z` and absorb the flip `s` into the
    corresponding bias slot(s). Both sides are checked independently —
    a gate CAN reference `p` on both sides at once. -/
def rewireGate (p : Nat) (z : Wire) (s : Bool) (gd : GateDef) : GateDef :=
  let fn' := (if gd.rhs = Wire.gate p then absorbXorSecond s else id)
             ((if gd.lhs = Wire.gate p then absorbXorFirst s else id) gd.fn)
  { fn := fn', lhs := rewireWire p z gd.lhs, rhs := rewireWire p z gd.rhs }

def rewireCircuit (p : Nat) (z : Wire) (s : Bool) (c : Circuit) : Circuit :=
  c.map (rewireGate p z s)

@[simp] theorem rewireCircuit_length (p : Nat) (z : Wire) (s : Bool) (c : Circuit) :
    (rewireCircuit p z s c).length = c.length := by
  simp [rewireCircuit]

/-- No leftover reference to `p` after rewiring, as long as `z` itself
    isn't literally `Wire.gate p` (it never is in the intended use:
    `z` is `p`'s OWN sibling input, which under `WF` sits strictly
    before `p`). -/
theorem rewireCircuit_noRefTo (p : Nat) (z : Wire) (hz : z ≠ Wire.gate p) (s : Bool) (c : Circuit) :
    noRefTo p (rewireCircuit p z s c) := by
  have hw : ∀ w : Wire, rewireWire p z w ≠ Wire.gate p := by
    intro w
    cases w with
    | inp i => simp [rewireWire]
    | const b => simp [rewireWire]
    | gate q =>
      by_cases hq : q = p
      · simp [rewireWire, hq, hz]
      · simp [rewireWire, hq]
  induction c with
  | nil => trivial
  | cons gd rest ih => exact ⟨hw gd.lhs, hw gd.rhs, ih⟩

theorem rewireWire_eq_of (p : Nat) (z : Wire) (w : Wire) (h : w = Wire.gate p) :
    rewireWire p z w = z := by
  subst h; simp [rewireWire]

theorem rewireWire_eq_self (p : Nat) (z : Wire) (w : Wire) (h : w ≠ Wire.gate p) :
    rewireWire p z w = w := by
  cases w with
  | inp i => simp [rewireWire]
  | const b => simp [rewireWire]
  | gate q =>
    simp only [rewireWire]
    by_cases hq : q = p
    · exact absurd (hq ▸ rfl) h
    · simp [hq]

/-- **Per-gate correctness.** If position `p`'s own value (as read from
    `prior`) really is `xor (z's value) s`, a single gate evaluates the
    same before and after `rewireGate`. Handles all four combinations
    of `lhs`/`rhs` referencing `p` (including both at once). -/
theorem evalGate_rewireGate (p : Nat) (z : Wire) (s : Bool) (x : Nat → Bool) (prior : List Bool)
    (hp : prior.getD p false = xor (getWire x prior z) s) (gd : GateDef) :
    evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) =
    evalGate (rewireGate p z s gd).fn
      (getWire x prior (rewireGate p z s gd).lhs) (getWire x prior (rewireGate p z s gd).rhs) := by
  have hgp : getWire x prior (Wire.gate p) = xor (getWire x prior z) s := hp
  show evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) =
    evalGate ((if gd.rhs = Wire.gate p then absorbXorSecond s else id)
                ((if gd.lhs = Wire.gate p then absorbXorFirst s else id) gd.fn))
      (getWire x prior (rewireWire p z gd.lhs)) (getWire x prior (rewireWire p z gd.rhs))
  by_cases hl : gd.lhs = Wire.gate p <;> by_cases hr : gd.rhs = Wire.gate p
  · rw [ite_eq_left hl, ite_eq_left hr, rewireWire_eq_of p z gd.lhs hl, rewireWire_eq_of p z gd.rhs hr,
      hl, hr, hgp]
    simp [evalGate_absorbXorFirst, evalGate_absorbXorSecond]
  · rw [ite_eq_left hl, ite_eq_right hr, rewireWire_eq_of p z gd.lhs hl, rewireWire_eq_self p z gd.rhs hr,
      hl, hgp]
    simp [evalGate_absorbXorFirst]
  · rw [ite_eq_right hl, ite_eq_left hr, rewireWire_eq_self p z gd.lhs hl, rewireWire_eq_of p z gd.rhs hr,
      hr, hgp]
    simp [evalGate_absorbXorSecond]
  · simp [ite_eq_right hl, ite_eq_right hr, rewireWire_eq_self p z gd.lhs hl, rewireWire_eq_self p z gd.rhs hr]

/-- `z`'s value is stable once `prior` is long enough to already contain
    it — needed because, unlike `substCircuit`'s flat constant `b`,
    `xor (getWire x prior z) s` genuinely depends on `prior`. -/
theorem getWire_z_stable (x : Nat → Bool) (z : Wire) (p : Nat)
    (hz : ∀ k, z = Wire.gate k → k ≤ p) (prior : List Bool) (hlen : p < prior.length) (v : Bool) :
    getWire x prior z = getWire x (prior ++ [v]) z := by
  cases z with
  | inp i => rfl
  | const b => rfl
  | gate k =>
    have hkp : k ≤ p := hz k rfl
    simp only [getWire]
    rw [getD_append_lt prior v false k (by omega)]

/-- **Elimination-step machinery, phase "after `p`".** Once the
    recursion has passed position `p` (`p < prior.length`, so `prior`
    already carries gate `p`'s true value), rewiring every later
    reference to `p` onto `z` (absorbing `s`) changes nothing — proved
    by structural induction on the remaining gate list, using
    `evalGate_rewireGate` at each gate and `getWire_z_stable` to carry
    the "value" hypothesis forward as `prior` grows. No `WF` needed here
    (that's only used to justify the hypothesis itself, and by callers
    establishing the "before `p`" phase — not yet done, see file
    header). -/
theorem rewireCircuit_after (p : Nat) (z : Wire) (s : Bool) (x : Nat → Bool)
    (hz : ∀ k, z = Wire.gate k → k ≤ p) :
    ∀ (prior : List Bool) (c : Circuit),
      p < prior.length →
      prior.getD p false = xor (getWire x prior z) s →
      runCircuitAux x prior c = runCircuitAux x prior (rewireCircuit p z s c) := by
  intro prior c
  induction c generalizing prior with
  | nil => intro _ _; rfl
  | cons gd rest ih =>
    intro hplt hpval
    have hv := evalGate_rewireGate p z s x prior hpval gd
    show evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) ::
          runCircuitAux x
            (prior ++ [evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs)]) rest =
        evalGate (rewireGate p z s gd).fn
            (getWire x prior (rewireGate p z s gd).lhs) (getWire x prior (rewireGate p z s gd).rhs) ::
          runCircuitAux x
            (prior ++ [evalGate (rewireGate p z s gd).fn
              (getWire x prior (rewireGate p z s gd).lhs)
              (getWire x prior (rewireGate p z s gd).rhs)])
            (rewireCircuit p z s rest)
    rw [← hv]
    refine congrArg (evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) :: ·) ?_
    apply ih
    · simp; omega
    · rw [getD_append_lt prior _ false p hplt, hpval,
        getWire_z_stable x z p hz prior hplt _]

theorem runCircuitAux_length (x : Nat → Bool) (prior : List Bool) (c : Circuit) :
    (runCircuitAux x prior c).length = c.length := by
  induction c generalizing prior with
  | nil => rfl
  | cons gd rest ih => simp [runCircuitAux, ih]

theorem runCircuitAux_split (x : Nat → Bool) (prior : List Bool) (c : Circuit) :
    ∀ n, n ≤ c.length →
      runCircuitAux x prior c =
        runCircuitAux x prior (c.take n) ++
          runCircuitAux x (prior ++ runCircuitAux x prior (c.take n)) (c.drop n) := by
  induction c generalizing prior with
  | nil =>
    intro n hn
    have : n = 0 := Nat.le_zero.mp hn
    subst this
    rfl
  | cons gd rest ih =>
    intro n hn
    cases n with
    | zero => simp [runCircuitAux]
    | succ m =>
      simp only [List.take_succ_cons, List.drop_succ_cons, runCircuitAux, List.cons_append]
      have hm : m ≤ rest.length := by simpa using hn
      rw [ih (prior ++ [evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs)]) m hm,
        List.append_assoc, List.singleton_append]

/-- **The "before `p`" phase, structurally.** A gate whose wires are
    `wireRefOk off` for `off <= p` cannot possibly reference `Wire.gate
    p` (that would need `p < off <= p`), so `rewireGate` is the
    identity on it. This is the WF fact that makes the "before" phase
    need no value reasoning at all. -/
theorem rewireGate_eq_self_of_le (p off : Nat) (z : Wire) (s : Bool) (gd : GateDef)
    (hoff : off ≤ p) (hl : wireRefOk off gd.lhs) (hr : wireRefOk off gd.rhs) :
    rewireGate p z s gd = gd := by
  have hlne : gd.lhs ≠ Wire.gate p := by
    cases hgl : gd.lhs with
    | gate j =>
      intro h
      rw [hgl] at hl
      simp only [wireRefOk] at hl
      injection h with hjp
      omega
    | _ => simp
  have hrne : gd.rhs ≠ Wire.gate p := by
    cases hgr : gd.rhs with
    | gate j =>
      intro h
      rw [hgr] at hr
      simp only [wireRefOk] at hr
      injection h with hjp
      omega
    | _ => simp
  simp [rewireGate, rewireWire_eq_self p z gd.lhs hlne, rewireWire_eq_self p z gd.rhs hrne,
    ite_eq_right hlne, ite_eq_right hrne]

/-- Lifted to the whole circuit: the first `n` gates are untouched by
    `rewireCircuit`, as long as `n` doesn't reach past `p + 1` gates
    beyond the starting offset `off`. -/
theorem rewireCircuit_take_eq (p : Nat) (z : Wire) (s : Bool) :
    ∀ (n off : Nat) (c : Circuit), n + off ≤ p + 1 → WFFrom off c →
      (rewireCircuit p z s c).take n = c.take n := by
  intro n
  induction n with
  | zero => intro off c _ _; simp
  | succ m ih =>
    intro off c hn hwf
    cases c with
    | nil => simp [rewireCircuit]
    | cons gd rest =>
      obtain ⟨hl, hr, hwfrest⟩ := hwf
      have hoff : off ≤ p := by omega
      have heq : rewireGate p z s gd = gd := rewireGate_eq_self_of_le p off z s gd hoff hl hr
      simp only [rewireCircuit, List.map_cons, heq, List.take_succ_cons]
      congr 1
      exact ih (off + 1) rest (by omega) hwfrest

/-- **Main theorem.** Under well-formedness, if position `p`'s own
    FINAL computed value equals `xor (z's FINAL value) s`, then
    rewiring every reference to gate `p` onto `z` throughout the whole
    circuit changes nothing about any computed value. Combines the
    structural "before `p`" fact (`rewireCircuit_take_eq`) with the
    algebraic "after `p`" fact (`rewireCircuit_after`) via
    `runCircuitAux_split`. -/
theorem rewireCircuit_correct (p : Nat) (z : Wire) (s : Bool) (x : Nat → Bool) (c : Circuit)
    (hwf : WFFrom 0 c) (hp : p < c.length) (hz : ∀ k, z = Wire.gate k → k ≤ p)
    (hval : (runCircuitAux x [] c).getD p false = xor (getWire x (runCircuitAux x [] c) z) s) :
    runCircuitAux x [] c = runCircuitAux x [] (rewireCircuit p z s c) := by
  have htake : (rewireCircuit p z s c).take (p + 1) = c.take (p + 1) :=
    rewireCircuit_take_eq p z s (p + 1) 0 c (by omega) hwf
  have hsplit1 := runCircuitAux_split x [] c (p + 1) (by omega)
  have hsplit2 := runCircuitAux_split x [] (rewireCircuit p z s c) (p + 1)
    (by rw [rewireCircuit_length]; omega)
  rw [htake] at hsplit2
  rw [hsplit1, hsplit2]
  refine congrArg (runCircuitAux x [] (c.take (p + 1)) ++ ·) ?_
  have hdrop : (rewireCircuit p z s c).drop (p + 1) = rewireCircuit p z s (c.drop (p + 1)) := by
    simp [rewireCircuit, List.map_drop]
  rw [hdrop]
  apply rewireCircuit_after p z s x hz
  · simp only [List.nil_append]
    rw [runCircuitAux_length]
    simp
    omega
  · simp only [List.nil_append]
    have hVlen : (runCircuitAux x [] (c.take (p + 1))).length = p + 1 := by
      rw [runCircuitAux_length]; simp; omega
    have getD_append_left : ∀ (l1 l2 : List Bool) (d : Bool) (i : Nat), i < l1.length →
        (l1 ++ l2).getD i d = l1.getD i d := by
      intro l1
      induction l1 with
      | nil => intro _ _ i h; simp at h
      | cons a l1 ih =>
        intro l2 d i h
        cases i with
        | zero => rfl
        | succ i => simp only [List.cons_append, List.getD_cons_succ]; exact ih l2 d i (by simpa using h)
    rw [hsplit1, getD_append_left _ _ _ p (by omega)] at hval
    cases z with
    | inp i => exact hval
    | const b => exact hval
    | gate k =>
      have hk : k ≤ p := hz k rfl
      simp only [getWire] at hval ⊢
      rw [getD_append_left _ _ _ k (by omega)] at hval
      exact hval

/-- **Top-level operation.** Rewire every reference to gate `p` onto
    `z` (absorbing `s`), then delete now-dead gate `p` and reindex —
    reusing `deleteGate` as-is, no new deletion machinery needed. -/
def rewireAndDeleteGate (p : Nat) (z : Wire) (s : Bool) (c : Circuit) : Circuit :=
  deleteGate p (rewireCircuit p z s c)

/-- Composes `rewireCircuit_correct` with the EXISTING
    `deleteGate_correct`: collapsing gate `p` into wire `z` and
    removing it gives exactly the original computation with position
    `p` deleted. -/
theorem rewireAndDeleteGate_correct (p : Nat) (z : Wire) (s : Bool) (x : Nat → Bool) (c : Circuit)
    (hwf : WFFrom 0 c) (hp : p < c.length) (hz : ∀ k, z = Wire.gate k → k ≤ p)
    (hzne : z ≠ Wire.gate p)
    (hval : (runCircuitAux x [] c).getD p false = xor (getWire x (runCircuitAux x [] c) z) s) :
    runCircuitAux x [] (rewireAndDeleteGate p z s c) = removeAt p (runCircuitAux x [] c) := by
  unfold rewireAndDeleteGate
  rw [deleteGate_correct p x (rewireCircuit p z s c)
      (by rw [rewireCircuit_length]; exact hp) (rewireCircuit_noRefTo p z hzne s c),
    ← rewireCircuit_correct p z s x c hwf hp hz hval]

theorem mu_cons (gd : GateDef) (rest : Circuit) : mu (gd :: rest) = weight gd.fn + mu rest := by
  simp [mu]

/-- `removeAt` drops exactly the weight of the removed gate from `mu`. -/
theorem mu_removeAt (c : Circuit) (p : Nat) (h : p < c.length) :
    mu (removeAt p c) + weight (c.get ⟨p, h⟩).fn = mu c := by
  induction c generalizing p with
  | nil => simp at h
  | cons gd rest ih =>
    cases p with
    | zero => simp [removeAt, mu_cons]; omega
    | succ q =>
      have hq : q < rest.length := by simpa using h
      have hstep := ih q hq
      simp only [removeAt, List.get_cons_succ, mu_cons]
      omega

/-- `deleteGate` (delete + reindex) tracks `mu` the same way `removeAt`
    does, since `shiftGate` never touches `.fn`. -/
theorem mu_deleteGate (c : Circuit) (p : Nat) (h : p < c.length) :
    mu (deleteGate p c) + weight (c.get ⟨p, h⟩).fn = mu c := by
  have hmap : mu (deleteGate p c) = mu (removeAt p c) := by
    unfold deleteGate mu
    rw [List.map_map]
    congr 1
  rw [hmap]
  exact mu_removeAt c p h

/-- `absorbXorFirst`/`_second` only XOR the bias, never touching which
    constructor (`xorLike`/`andLike`) is used — so `weight` (which only
    looks at the constructor) is unaffected. -/
theorem weight_absorbXorFirst (s : Bool) (g : GateFn) : weight (absorbXorFirst s g) = weight g := by
  cases g <;> rfl

theorem weight_absorbXorSecond (s : Bool) (g : GateFn) : weight (absorbXorSecond s g) = weight g := by
  cases g <;> rfl

/-- `rewireGate` never changes a gate's `weight` — whichever of the (up
    to two) absorptions fire, both are weight-preserving. -/
theorem weight_rewireGate (p : Nat) (z : Wire) (s : Bool) (gd : GateDef) :
    weight (rewireGate p z s gd).fn = weight gd.fn := by
  unfold rewireGate
  by_cases hl : gd.lhs = Wire.gate p <;> by_cases hr : gd.rhs = Wire.gate p <;>
    simp [hl, hr, weight_absorbXorFirst, weight_absorbXorSecond]

/-- `rewireCircuit` never changes `mu` — every gate's `weight` is
    preserved (`weight_rewireGate`), so the sum is too. -/
theorem mu_rewireCircuit (p : Nat) (z : Wire) (s : Bool) (c : Circuit) :
    mu (rewireCircuit p z s c) = mu c := by
  unfold rewireCircuit mu
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro gd _
  exact weight_rewireGate p z s gd

/-- `rewireAndDeleteGate` drops exactly `p`'s own original weight from
    `mu` — the rewiring itself is weight-neutral (`mu_rewireCircuit`),
    only the final deletion of position `p` removes anything. -/
theorem mu_rewireAndDeleteGate (p : Nat) (z : Wire) (s : Bool) (c : Circuit) (h : p < c.length) :
    mu (rewireAndDeleteGate p z s c) + weight (c.get ⟨p, h⟩).fn = mu c := by
  unfold rewireAndDeleteGate
  have hlen : p < (rewireCircuit p z s c).length := by rw [rewireCircuit_length]; exact h
  have hstep := mu_deleteGate (rewireCircuit p z s c) p hlen
  rw [mu_rewireCircuit] at hstep
  have hget : (rewireCircuit p z s c).get ⟨p, hlen⟩ = rewireGate p z s (c.get ⟨p, h⟩) := by
    simp [rewireCircuit, List.getElem_map]
  rw [hget, weight_rewireGate] at hstep
  exact hstep

/-- Symmetric counterpart of `mu_rewireCircuit` for the constant case:
    `substGate` never touches `.fn` at all, so `substCircuit` is
    trivially weight-neutral. -/
theorem mu_substCircuit (p : Nat) (b : Bool) (c : Circuit) : mu (substCircuit p b c) = mu c := by
  unfold substCircuit mu
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro gd _
  rfl

/-- Symmetric counterpart of `rewireCircuit_noRefTo`: after substituting
    every reference to gate `p` by a literal constant, nothing
    references `p` anymore. -/
theorem substCircuit_noRefTo (p : Nat) (b : Bool) (c : Circuit) : noRefTo p (substCircuit p b c) := by
  have hw : ∀ w : Wire, substWire p b w ≠ Wire.gate p := by
    intro w
    cases w with
    | inp i => simp [substWire]
    | const c => simp [substWire]
    | gate q => by_cases hq : q = p <;> simp [substWire, hq]
  induction c with
  | nil => trivial
  | cons gd rest ih => exact ⟨hw gd.lhs, hw gd.rhs, ih⟩

/-- The full top-level operation for the CONSTANT case, symmetric to
    `rewireAndDeleteGate`: substitute gate `p`'s known value `b`
    throughout, then delete the now-dead gate `p` and reindex. -/
def substAndDeleteGate (p : Nat) (b : Bool) (c : Circuit) : Circuit :=
  deleteGate p (substCircuit p b c)

theorem substAndDeleteGate_correct (p : Nat) (b : Bool) (x : Nat → Bool) (c : Circuit)
    (hwf : WF c) (hp : p < c.length)
    (hval : (runCircuitAux x [] c).getD p false = b) :
    runCircuitAux x [] (substAndDeleteGate p b c) = removeAt p (runCircuitAux x [] c) := by
  unfold substAndDeleteGate
  have hlen : p < (substCircuit p b c).length := by simp; exact hp
  rw [deleteGate_correct p x (substCircuit p b c) hlen (substCircuit_noRefTo p b c),
    ← substCircuit_correct_top p b x c hwf hval]

theorem mu_substAndDeleteGate (p : Nat) (b : Bool) (c : Circuit) (h : p < c.length) :
    mu (substAndDeleteGate p b c) + weight (c.get ⟨p, h⟩).fn = mu c := by
  unfold substAndDeleteGate
  have hlen : p < (substCircuit p b c).length := by simp; exact h
  have hstep := mu_deleteGate (substCircuit p b c) p hlen
  rw [mu_substCircuit] at hstep
  have hget : (substCircuit p b c).get ⟨p, hlen⟩ = substGate p b (c.get ⟨p, h⟩) := by
    simp [substCircuit, List.getElem_map]
  rw [hget] at hstep
  exact hstep

/-- Substituting a constant can only ever help `wireRefOk`: a `.gate p`
    reference becomes a `.const`, which is unconditionally fine;
    anything else is untouched. No relation between `p`/`off` needed. -/
theorem wireRefOk_substWire (off p : Nat) (b : Bool) (w : Wire) (hw : wireRefOk off w) :
    wireRefOk off (substWire p b w) := by
  cases w with
  | inp i => trivial
  | const c => trivial
  | gate q =>
    by_cases hqp : q = p
    · simp only [substWire, hqp, ite_eq_left]; trivial
    · simpa [substWire, hqp] using hw

theorem WFFrom_substCircuit (off p : Nat) (b : Bool) (c : Circuit) (hwf : WFFrom off c) :
    WFFrom off (substCircuit p b c) := by
  induction c generalizing off with
  | nil => trivial
  | cons gd rest ih =>
    obtain ⟨hl, hr, hrest⟩ := hwf
    exact ⟨wireRefOk_substWire off p b gd.lhs hl, wireRefOk_substWire off p b gd.rhs hr,
      ih (off + 1) hrest⟩

/-- Rewiring can only redirect a `.gate p` reference to `z` — and since
    `z`'s own position (if any) is `<= p < off` (whenever the ORIGINAL
    `.gate p` reference was itself `wireRefOk off`, i.e. `p < off`),
    `wireRefOk off z` always holds too. -/
theorem wireRefOk_rewireWire (off p : Nat) (z : Wire) (hz : ∀ k, z = Wire.gate k → k ≤ p)
    (w : Wire) (hw : wireRefOk off w) :
    wireRefOk off (rewireWire p z w) := by
  cases w with
  | inp i => trivial
  | const c => trivial
  | gate q =>
    by_cases hqp : q = p
    · subst hqp
      simp only [rewireWire]
      have hoff : q < off := hw
      cases z with
      | inp i => trivial
      | const c => trivial
      | gate k =>
        have hkp : k ≤ q := hz k rfl
        show k < off
        omega
    · simpa [rewireWire, hqp] using hw

theorem WFFrom_rewireCircuit (off p : Nat) (z : Wire) (s : Bool)
    (hz : ∀ k, z = Wire.gate k → k ≤ p) (c : Circuit) (hwf : WFFrom off c) :
    WFFrom off (rewireCircuit p z s c) := by
  induction c generalizing off with
  | nil => trivial
  | cons gd rest ih =>
    obtain ⟨hl, hr, hrest⟩ := hwf
    refine ⟨?_, ?_, ih (off + 1) hrest⟩ <;>
      simp only [rewireGate] <;>
      exact wireRefOk_rewireWire off p z hz _ (by assumption)

/-- **`WF`-preservation, phase "after `p`".** For the suffix starting
    right after global position `p` (tracked via a relative offset
    `off`, so this suffix's own gate `k` sits at GLOBAL position
    `p + 1 + off + k`), reindexing via `shiftGate p` produces a
    circuit that is `WFFrom (p + off)` — i.e. every gate's own new
    global position, matching that it moved down by exactly 1. -/
theorem WFFrom_deleteGate_after (p : Nat) :
    ∀ (off : Nat) (c : Circuit), noRefTo p c → WFFrom (p + 1 + off) c →
      WFFrom (p + off) (c.map (shiftGate p)) := by
  intro off c
  induction c generalizing off with
  | nil => intro _ _; trivial
  | cons gd rest ih =>
    intro ⟨hlne, hrne, hnorefrest⟩ ⟨hl, hr, hwfrest⟩
    have hwire : ∀ w : Wire, w ≠ Wire.gate p → wireRefOk (p + 1 + off) w →
        wireRefOk (p + off) (shiftDownWire p w) := by
      intro w hne hok
      cases w with
      | inp i => trivial
      | const b => trivial
      | gate j =>
        have hjp : j ≠ p := fun h => hne (h ▸ rfl)
        have hj : j < p + 1 + off := hok
        by_cases hjgt : j > p
        · simp only [shiftDownWire, ite_eq_left hjgt]
          show j - 1 < p + off
          omega
        · simp only [shiftDownWire, ite_eq_right hjgt]
          show j < p + off
          omega
    refine ⟨hwire gd.lhs hlne hl, hwire gd.rhs hrne hr, ?_⟩
    exact ih (off + 1) hnorefrest hwfrest

/-- **`WF`-preservation, phase "before `p`".** While the recursion has
    not yet reached global position `p`, gates are entirely unchanged —
    `WF` forces their wire references `< P_len <= p`, so `shiftDownWire
    p` is the identity on them (same argument as
    `rewireGate_eq_self_of_le`) — and once position `p` IS reached, the
    result switches to `WFFrom_deleteGate_after`. -/
theorem WFFrom_deleteGate_before (p : Nat) :
    ∀ (pLen : Nat) (c : Circuit), pLen ≤ p → p < pLen + c.length →
      WFFrom pLen c → noRefTo p c →
      WFFrom pLen ((removeAt (p - pLen) c).map (shiftGate p)) := by
  intro pLen c
  induction c generalizing pLen with
  | nil => intro _ h2 _ _; simp at h2; omega
  | cons gd rest ih =>
    intro hle hlt ⟨hl, hr, hwfrest⟩ ⟨hlne, hrne, hnorefrest⟩
    by_cases heq : pLen = p
    · have hstep0 : p - pLen = 0 := by omega
      rw [hstep0]
      simp only [removeAt]
      have hafter := WFFrom_deleteGate_after p 0 rest hnorefrest (by simpa [heq] using hwfrest)
      simpa [show p + 0 = pLen from by omega] using hafter
    · have hplt : pLen < p := by omega
      have hstep : p - pLen = (p - (pLen + 1)) + 1 := by omega
      have hjp : ∀ w : Wire, wireRefOk pLen w → wireRefOk pLen (shiftDownWire p w) := by
        intro w hw
        cases w with
        | inp i => trivial
        | const b => trivial
        | gate j =>
          have hjlt : j < pLen := hw
          have hjnotgt : ¬ j > p := by omega
          simpa [shiftDownWire, hjnotgt]
      rw [hstep]
      simp only [removeAt, List.map_cons]
      refine ⟨hjp gd.lhs hl, hjp gd.rhs hr, ?_⟩
      exact ih (pLen + 1) (by omega) (by simp only [List.length_cons] at hlt; omega) hwfrest hnorefrest

theorem WFFrom_deleteGate (p : Nat) (c : Circuit) (hp : p < c.length)
    (hwf : WFFrom 0 c) (hnoref : noRefTo p c) :
    WFFrom 0 (deleteGate p c) :=
  WFFrom_deleteGate_before p 0 c (by omega) (by simpa using hp) hwf hnoref

theorem WFFrom_substAndDeleteGate (p : Nat) (b : Bool) (c : Circuit) (hp : p < c.length)
    (hwf : WFFrom 0 c) : WFFrom 0 (substAndDeleteGate p b c) := by
  unfold substAndDeleteGate
  exact WFFrom_deleteGate p (substCircuit p b c) (by simpa using hp)
    (WFFrom_substCircuit 0 p b c hwf) (substCircuit_noRefTo p b c)

theorem WFFrom_rewireAndDeleteGate (p : Nat) (z : Wire) (s : Bool) (c : Circuit) (hp : p < c.length)
    (hwf : WFFrom 0 c) (hz : ∀ k, z = Wire.gate k → k ≤ p) (hzne : z ≠ Wire.gate p) :
    WFFrom 0 (rewireAndDeleteGate p z s c) := by
  unfold rewireAndDeleteGate
  exact WFFrom_deleteGate p (rewireCircuit p z s c) (by rw [rewireCircuit_length]; exact hp)
    (WFFrom_rewireCircuit 0 p z s hz c hwf) (rewireCircuit_noRefTo p z hzne s c)

theorem removeAt_getD_lt (l : List Bool) (d : Bool) (p1 p2 : Nat) (hlt : p1 < p2) :
    (removeAt p2 l).getD p1 d = l.getD p1 d := by
  induction l generalizing p1 p2 with
  | nil => simp [removeAt]
  | cons a rest ih =>
    cases p2 with
    | zero => omega
    | succ q =>
      cases p1 with
      | zero => simp [removeAt]
      | succ k =>
        simp only [removeAt, List.getD_cons_succ]
        exact ih k q (by omega)

theorem removeAt_get_lt (l : List GateDef) (p1 p2 : Nat) (hlt : p1 < p2)
    (h1 : p1 < l.length) (h2 : p1 < (removeAt p2 l).length) :
    (removeAt p2 l).get ⟨p1, h2⟩ = l.get ⟨p1, h1⟩ := by
  induction l generalizing p1 p2 with
  | nil => simp at h1
  | cons a rest ih =>
    cases p2 with
    | zero => omega
    | succ q =>
      cases p1 with
      | zero => rfl
      | succ k =>
        simp only [removeAt, List.get_cons_succ]
        exact ih k q (by omega) (by simpa using h1) (by simpa [removeAt] using h2)

/-- Wire references at a `wireRefOk`-position strictly before `p` can
    never equal `Wire.gate p`, so `shiftDownWire p` is the identity on
    them. -/
theorem shiftDownWire_eq_self_of_lt (p off : Nat) (w : Wire) (hw : wireRefOk off w) (hop : off ≤ p) :
    shiftDownWire p w = w := by
  cases w with
  | inp i => rfl
  | const b => rfl
  | gate j =>
    have hjoff : j < off := hw
    have hjnotgt : ¬ j > p := by omega
    simp [shiftDownWire, hjnotgt]

/-- The wire-reference bound `WFFrom` gives, read off at a specific
    position. -/
theorem WFFrom_get (off : Nat) (c : Circuit) (hwf : WFFrom off c) (k : Nat) (hk : k < c.length) :
    wireRefOk (off + k) (c.get ⟨k, hk⟩).lhs ∧ wireRefOk (off + k) (c.get ⟨k, hk⟩).rhs := by
  induction c generalizing off k with
  | nil => simp at hk
  | cons gd rest ih =>
    obtain ⟨hl, hr, hrest⟩ := hwf
    cases k with
    | zero => simpa using ⟨hl, hr⟩
    | succ j =>
      have := ih (off + 1) hrest j (by simpa using hk)
      simpa [show off + (j + 1) = off + 1 + j from by omega] using this

/-- **Content preservation.** A gate at a position `q` strictly before
    `p` is entirely UNCHANGED by `deleteGate p` — same "before `p`"
    argument as `WFFrom_deleteGate_before`, now tracking the gate's own
    content instead of `WF`. -/
theorem get_lt_deleteGate (p : Nat) (c : Circuit) (hwf : WFFrom 0 c) (q : Nat) (hqp : q < p)
    (hq : q < c.length) (hq' : q < (deleteGate p c).length) :
    (deleteGate p c).get ⟨q, hq'⟩ = c.get ⟨q, hq⟩ := by
  have hwfq := WFFrom_get 0 c hwf q hq
  simp only [Nat.zero_add] at hwfq
  have hlen : q < (removeAt p c).length := by
    have := hq'; unfold deleteGate at this; simpa using this
  have h1 : (removeAt p c).get ⟨q, hlen⟩ = c.get ⟨q, hq⟩ := removeAt_get_lt c q p hqp hq hlen
  have hl' := shiftDownWire_eq_self_of_lt p q (c.get ⟨q, hq⟩).lhs hwfq.1 (by omega)
  have hr' := shiftDownWire_eq_self_of_lt p q (c.get ⟨q, hq⟩).rhs hwfq.2 (by omega)
  have : (deleteGate p c).get ⟨q, hq'⟩ = shiftGate p ((removeAt p c).get ⟨q, hlen⟩) := by
    unfold deleteGate
    simp [List.getElem_map]
  rw [this, h1, shiftGate, hl', hr']

theorem substWire_eq_self_of_ne (p : Nat) (b : Bool) (w : Wire) (hne : w ≠ Wire.gate p) :
    substWire p b w = w := by
  cases w with
  | inp i => rfl
  | const c => rfl
  | gate q =>
    simp only [substWire]
    by_cases hq : q = p
    · exact absurd (hq ▸ rfl) hne
    · simp [hq]

theorem substGate_eq_self_of_le (p off : Nat) (b : Bool) (gd : GateDef)
    (hoff : off ≤ p) (hl : wireRefOk off gd.lhs) (hr : wireRefOk off gd.rhs) :
    substGate p b gd = gd := by
  have hlne : gd.lhs ≠ Wire.gate p := by
    cases hgl : gd.lhs with
    | gate j => intro h; rw [hgl] at hl; simp only [wireRefOk] at hl; injection h with hjp; omega
    | _ => simp
  have hrne : gd.rhs ≠ Wire.gate p := by
    cases hgr : gd.rhs with
    | gate j => intro h; rw [hgr] at hr; simp only [wireRefOk] at hr; injection h with hjp; omega
    | _ => simp
  simp only [substGate, substWire_eq_self_of_ne p b gd.lhs hlne, substWire_eq_self_of_ne p b gd.rhs hrne]

theorem get_lt_substCircuit (p q : Nat) (b : Bool) (c : Circuit) (hwf : WFFrom 0 c) (hqp : q < p)
    (hq : q < c.length) (hq' : q < (substCircuit p b c).length) :
    (substCircuit p b c).get ⟨q, hq'⟩ = c.get ⟨q, hq⟩ := by
  have hwfq := WFFrom_get 0 c hwf q hq
  simp only [Nat.zero_add] at hwfq
  have : (substCircuit p b c).get ⟨q, hq'⟩ = substGate p b (c.get ⟨q, hq⟩) := by
    simp [substCircuit, List.getElem_map]
  rw [this, substGate_eq_self_of_le p q b (c.get ⟨q, hq⟩) (by omega) hwfq.1 hwfq.2]

theorem get_lt_rewireCircuit (p q : Nat) (z : Wire) (s : Bool) (c : Circuit) (hwf : WFFrom 0 c)
    (hqp : q < p) (hq : q < c.length) (hq' : q < (rewireCircuit p z s c).length) :
    (rewireCircuit p z s c).get ⟨q, hq'⟩ = c.get ⟨q, hq⟩ := by
  have hwfq := WFFrom_get 0 c hwf q hq
  simp only [Nat.zero_add] at hwfq
  have : (rewireCircuit p z s c).get ⟨q, hq'⟩ = rewireGate p z s (c.get ⟨q, hq⟩) := by
    simp [rewireCircuit, List.getElem_map]
  rw [this, rewireGate_eq_self_of_le p q z s (c.get ⟨q, hq⟩) (by omega) hwfq.1 hwfq.2]

/-- **Content preservation, top level.** A gate strictly before `p` is
    entirely UNCHANGED by EITHER elimination mechanism — needed to
    carry a second gate's degeneracy fact through the first gate's
    elimination when it sits at a LATER position. -/
theorem get_lt_substAndDeleteGate (p q : Nat) (b : Bool) (c : Circuit) (hwf : WFFrom 0 c)
    (hqp : q < p) (hq : q < c.length) (hq' : q < (substAndDeleteGate p b c).length) :
    (substAndDeleteGate p b c).get ⟨q, hq'⟩ = c.get ⟨q, hq⟩ := by
  unfold substAndDeleteGate
  have hq2 : q < (substCircuit p b c).length := by simpa using hq
  have h1 : (deleteGate p (substCircuit p b c)).get ⟨q, hq'⟩ = (substCircuit p b c).get ⟨q, hq2⟩ :=
    get_lt_deleteGate p (substCircuit p b c) (WFFrom_substCircuit 0 p b c hwf) q hqp hq2 hq'
  rw [h1, get_lt_substCircuit p q b c hwf hqp hq hq2]

theorem get_lt_rewireAndDeleteGate (p q : Nat) (z : Wire) (s : Bool) (c : Circuit) (hwf : WFFrom 0 c)
    (hz : ∀ k, z = Wire.gate k → k ≤ p) (hqp : q < p) (hq : q < c.length)
    (hq' : q < (rewireAndDeleteGate p z s c).length) :
    (rewireAndDeleteGate p z s c).get ⟨q, hq'⟩ = c.get ⟨q, hq⟩ := by
  unfold rewireAndDeleteGate
  have hq2 : q < (rewireCircuit p z s c).length := by simpa using hq
  have h1 : (deleteGate p (rewireCircuit p z s c)).get ⟨q, hq'⟩ = (rewireCircuit p z s c).get ⟨q, hq2⟩ :=
    get_lt_deleteGate p (rewireCircuit p z s c) (WFFrom_rewireCircuit 0 p z s hz c hwf) q hqp hq2 hq'
  rw [h1, get_lt_rewireCircuit p q z s c hwf hqp hq hq2]

theorem rewireWire_eq_of_not_gate (p : Nat) (z : Wire) (w : Wire) (h : ∀ k, w ≠ Wire.gate k) :
    rewireWire p z w = w := by
  cases w with
  | inp k => rfl
  | const c => rfl
  | gate k => exact absurd rfl (h k)

theorem rewireGate_eq_of_not_gate (p : Nat) (z : Wire) (s : Bool) (gd : GateDef)
    (h1 : ∀ k, gd.lhs ≠ Wire.gate k) (h2 : ∀ k, gd.rhs ≠ Wire.gate k) :
    rewireGate p z s gd = gd := by
  unfold rewireGate
  rw [ite_eq_right (h2 p), ite_eq_right (h1 p)]
  simp only [id_eq, rewireWire_eq_of_not_gate p z gd.lhs h1, rewireWire_eq_of_not_gate p z gd.rhs h2]
