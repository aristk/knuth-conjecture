import KnuthConjecture.Small.L4Lower7

set_option autoImplicit false
namespace KnuthMenu
open L4GraphReducedMinimal

def bn (b : Bool) : Nat := if b then 1 else 0

/-- Whether a wire is primary input `k`. -/
def negBit (k : Nat) : Wire → Bool
  | .inp m => decide (m = k)
  | .gate _ => false
  | .const _ => false

/-- A gate function with complemented operands absorbed into its biases. -/
def negFn (su sv : Bool) : GateFn → GateFn
  | .xorLike a => .xorLike (xor a (xor su sv))
  | .andLike a b cc => .andLike (xor a su) (xor b sv) cc

theorem evalGate_negFn (su sv : Bool) (fn : GateFn) (u v : Bool) :
    evalGate (negFn su sv fn) u v = evalGate fn (xor u su) (xor v sv) := by
  cases fn with
  | xorLike a =>
      simp only [negFn, evalGate]
      cases a <;> cases su <;> cases sv <;> simp
  | andLike a b cc =>
      simp only [negFn, evalGate]
      cases a <;> cases b <;> cases su <;> cases sv <;> simp

def negGate (k : Nat) (gd : GateDef) : GateDef :=
  { gd with fn := negFn (negBit k gd.lhs) (negBit k gd.rhs) gd.fn }

/-- The circuit reading input `k` complemented; wires are unchanged. -/
def negateInput (k : Nat) (c : Circuit) : Circuit := c.map (negGate k)

/-- The assignment with bit `k` complemented. -/
def flipAt (k : Nat) (x : Nat → Bool) : Nat → Bool :=
  fun m => if m = k then !x m else x m

@[simp] theorem negateInput_length (k : Nat) (c : Circuit) :
    (negateInput k c).length = c.length := by
  simp [negateInput]

theorem getWire_flipAt (k : Nat) (x : Nat → Bool) (prior : List Bool) (w : Wire) :
    getWire (flipAt k x) prior w = xor (getWire x prior w) (negBit k w) := by
  cases w with
  | inp m => by_cases hm : m = k <;> simp [getWire, flipAt, negBit, hm]
  | gate q => simp [getWire, negBit]
  | const b => simp [getWire, negBit]

theorem runCircuitAux_negateInput (k : Nat) (x : Nat → Bool) :
    ∀ (prior : List Bool) (c : Circuit),
      runCircuitAux x prior (negateInput k c) = runCircuitAux (flipAt k x) prior c := by
  intro prior c
  induction c generalizing prior with
  | nil => rfl
  | cons gd rest ih =>
      have hv :
          evalGate (negGate k gd).fn (getWire x prior (negGate k gd).lhs)
              (getWire x prior (negGate k gd).rhs) =
            evalGate gd.fn (getWire (flipAt k x) prior gd.lhs)
              (getWire (flipAt k x) prior gd.rhs) := by
        show evalGate (negFn (negBit k gd.lhs) (negBit k gd.rhs) gd.fn)
            (getWire x prior gd.lhs) (getWire x prior gd.rhs) = _
        rw [evalGate_negFn, getWire_flipAt, getWire_flipAt]
      show evalGate (negGate k gd).fn (getWire x prior (negGate k gd).lhs)
            (getWire x prior (negGate k gd).rhs) ::
          runCircuitAux x (prior ++ [evalGate (negGate k gd).fn
            (getWire x prior (negGate k gd).lhs)
            (getWire x prior (negGate k gd).rhs)]) (negateInput k rest) =
        evalGate gd.fn (getWire (flipAt k x) prior gd.lhs)
            (getWire (flipAt k x) prior gd.rhs) ::
          runCircuitAux (flipAt k x) (prior ++ [evalGate gd.fn
            (getWire (flipAt k x) prior gd.lhs)
            (getWire (flipAt k x) prior gd.rhs)]) rest
      rw [hv]
      exact congrArg _ (ih _)

theorem circuitOutput_negateInput (k : Nat) (x : Nat → Bool) (c : Circuit) :
    circuitOutput (negateInput k c) x = circuitOutput c (flipAt k x) := by
  unfold circuitOutput
  rw [runCircuitAux_negateInput]

theorem WFFrom_negateInput (k : Nat) :
    ∀ (off : Nat) (c : Circuit), WFFrom off c → WFFrom off (negateInput k c)
  | _, [], _ => trivial
  | off, _ :: rest, ⟨hl, hr, hrest⟩ =>
      ⟨hl, hr, WFFrom_negateInput k (off + 1) rest hrest⟩

theorem getWire_fixInputWire_upd (i : Nat) (b : Bool) (x : Nat → Bool)
    (prior : List Bool) (w : Wire) :
    getWire x prior (fixInputWire i b w) = getWire (upd x i b) prior w := by
  cases w with
  | inp j => by_cases h : j = i <;> simp [fixInputWire, getWire, upd, h]
  | gate q => rfl
  | const c => rfl

theorem runCircuitAux_fixInput (i : Nat) (b : Bool) (x : Nat → Bool) :
    ∀ (prior : List Bool) (c : Circuit),
      runCircuitAux x prior (fixInput i b c) = runCircuitAux (upd x i b) prior c := by
  intro prior c
  induction c generalizing prior with
  | nil => rfl
  | cons gd rest ih =>
      have hv :
          evalGate (fixInputGate i b gd).fn (getWire x prior (fixInputGate i b gd).lhs)
              (getWire x prior (fixInputGate i b gd).rhs) =
            evalGate gd.fn (getWire (upd x i b) prior gd.lhs)
              (getWire (upd x i b) prior gd.rhs) := by
        show evalGate gd.fn (getWire x prior (fixInputWire i b gd.lhs))
            (getWire x prior (fixInputWire i b gd.rhs)) = _
        rw [getWire_fixInputWire_upd, getWire_fixInputWire_upd]
      show evalGate (fixInputGate i b gd).fn (getWire x prior (fixInputGate i b gd).lhs)
            (getWire x prior (fixInputGate i b gd).rhs) ::
          runCircuitAux x (prior ++ [evalGate (fixInputGate i b gd).fn
            (getWire x prior (fixInputGate i b gd).lhs)
            (getWire x prior (fixInputGate i b gd).rhs)]) (fixInput i b rest) =
        evalGate gd.fn (getWire (upd x i b) prior gd.lhs)
            (getWire (upd x i b) prior gd.rhs) ::
          runCircuitAux (upd x i b) (prior ++ [evalGate gd.fn
            (getWire (upd x i b) prior gd.lhs)
            (getWire (upd x i b) prior gd.rhs)]) rest
      rw [hv]
      exact congrArg _ (ih _)

theorem circuitOutput_fixInput (i : Nat) (b : Bool) (x : Nat → Bool) (c : Circuit) :
    circuitOutput (fixInput i b c) x = circuitOutput c (upd x i b) := by
  unfold circuitOutput
  rw [runCircuitAux_fixInput]

theorem popcountBelow_congr (N : Nat) (x y : Nat → Bool)
    (h : ∀ t, t < N → x t = y t) : popcountBelow N x = popcountBelow N y := by
  unfold popcountBelow
  apply List.countP_congr
  intro t ht
  rw [h t (List.mem_range.1 ht)]

theorem popcountBelow_succ_bn (N : Nat) (x : Nat → Bool) :
    popcountBelow (N + 1) x = popcountBelow N x + bn (x N) := by
  rw [popcountBelow_succ]
  rfl

theorem bn_le (b : Bool) : bn b ≤ 1 := by cases b <;> simp [bn]

theorem bn_not (b : Bool) : bn (!b) = 1 - bn b := by cases b <;> simp [bn]

/-- Fixing the last input `m` to `b`. -/
theorem MOD_fixLast (r m : Nat) (b : Bool) (x : Nat → Bool) :
    MOD 3 r (m + 1) (upd x m b) = MOD 3 (r + 2 * bn b) m x := by
  unfold MOD
  rw [popcountBelow_succ_bn, popcountBelow_upd_ge m m (Nat.le_refl m) b x]
  have hb : upd x m b m = b := by simp [upd]
  rw [hb]
  have := bn_le b
  apply decide_eq_decide.mpr
  omega

/-- Send input `m` onto input `m - 1`. -/
def mergeMap (m : Nat) : Nat → Nat := fun t => if t = m then m - 1 else t

/-- `x_m := x_{m-1}`, then complement `x_{m-1}`: `MOD 3 r (m+1)` becomes
    `MOD 3 (r+1) m`, since `2 (1 - a) ≡ a + 2 (mod 3)`. -/
def mergeLast (m : Nat) (c : Circuit) : Circuit :=
  negateInput (m - 1) (relabel (mergeMap m) c)

@[simp] theorem mergeLast_length (m : Nat) (c : Circuit) :
    (mergeLast m c).length = c.length := by simp [mergeLast]

theorem WFFrom_mergeLast (m : Nat) (c : Circuit) (h : WFFrom 0 c) :
    WFFrom 0 (mergeLast m c) :=
  WFFrom_negateInput _ 0 _ (WFFrom_relabel _ 0 c h)

theorem MOD_mergeLast (r k : Nat) (x : Nat → Bool) :
    MOD 3 r (k + 2) (fun t => flipAt k x (mergeMap (k + 1) t)) = MOD 3 (r + 1) (k + 1) x := by
  unfold MOD
  have hlow : popcountBelow (k + 1) (fun t => flipAt k x (mergeMap (k + 1) t)) =
      popcountBelow k x + bn (!x k) := by
    rw [popcountBelow_succ_bn]
    have hk : flipAt k x (mergeMap (k + 1) k) = !x k := by simp [flipAt, mergeMap]
    rw [hk, popcountBelow_congr k _ x (fun t ht => by
      simp [flipAt, mergeMap, Nat.ne_of_lt ht, Nat.ne_of_lt (Nat.lt_succ_of_lt ht)])]
  have htop : flipAt k x (mergeMap (k + 1) (k + 1)) = !x k := by simp [flipAt, mergeMap]
  rw [popcountBelow_succ_bn, hlow, htop, popcountBelow_succ_bn, bn_not]
  have := bn_le (x k)
  apply decide_eq_decide.mpr
  omega

theorem circuitOutput_mergeLast (k : Nat) (x : Nat → Bool) (c : Circuit) :
    circuitOutput (mergeLast (k + 1) c) x =
      circuitOutput c (fun t => flipAt k x (mergeMap (k + 1) t)) := by
  unfold mergeLast
  rw [circuitOutput_negateInput, circuitOutput_relabel]
  rfl

theorem computes_swap (r N i j : Nat) (hi : i < N) (hj : j < N) (c : Circuit)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r N x) :
    ∀ x, circuitOutput (relabel (swapIdx i j) c) x = MOD 3 r N x := by
  intro x
  rw [circuitOutput_relabel, hcomp, MOD_comp_swapIdx 3 r N i j hi hj x]

/-- Gates a fix `x_{n-1} := b` must remove to refute a sub-`K` circuit. -/
def fixThr (n r : Nat) (b : Bool) : Nat :=
  3 - knuthDelta n r + (if (n + r) % 3 = (1 + bn b) % 3 then 1 else 0)

theorem knuthK_fix (m r : Nat) (b : Bool) (hm : 2 ≤ m) :
    knuthK m (r + 2 * bn b) + fixThr (m + 1) r b = knuthK (m + 1) r := by
  cases b
  · have e : bn false = 0 := rfl
    unfold knuthK fixThr knuthDelta
    rw [e]
    split <;> split <;> split <;> omega
  · have e : bn true = 1 := rfl
    unfold knuthK fixThr knuthDelta
    rw [e]
    split <;> split <;> split <;> omega

/-- A merge must remove three gates, whatever `n` and `r`. -/
theorem knuthK_merge (m r : Nat) (hm : 2 ≤ m) :
    knuthK m (r + 1) + 3 = knuthK (m + 1) r := by
  unfold knuthK knuthDelta
  split <;> split <;> omega

/-- `K(n,r)` is a lower bound for every well-formed circuit. -/
def KLower (n : Nat) : Prop :=
  ∀ (r : Nat) (c : Circuit), WFFrom 0 c →
    (∀ x, circuitOutput c x = MOD 3 r n x) → knuthK n r ≤ c.length

/-- Some restriction of a sub-`K` length-minimal circuit reaches its
    threshold: it leaves a circuit for a smaller `MOD` at least
    `K(n,r) - K(m,r')` gates shorter. -/
def MenuStep (n : Nat) : Prop :=
  ∀ (r : Nat) (c : Circuit), LengthMinimalFor (MOD 3 r n) c → c.length < knuthK n r →
    ∃ (m r' : Nat) (d : Circuit), 3 ≤ m ∧ m < n ∧ WFFrom 0 d ∧
      (∀ x, circuitOutput d x = MOD 3 r' m x) ∧
      d.length + knuthK n r ≤ c.length + knuthK m r'

/-- **One-step Knuth induction.** Bases `n = 3, 4` and the menu step at every
    `n ≥ 5` give `K(n,r) ≤ L(n,r)` for all `n ≥ 3`. -/
theorem knuth_lower_of_menu (h3 : KLower 3) (h4 : KLower 4)
    (hstep : ∀ n, 5 ≤ n → MenuStep n) : ∀ n, 3 ≤ n → KLower n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn r c hwf hcomp
    by_cases h3n : n = 3
    · subst h3n
      exact h3 r c hwf hcomp
    by_cases h4n : n = 4
    · subst h4n
      exact h4 r c hwf hcomp
    have hn5 : 5 ≤ n := by omega
    obtain ⟨d0, hmin, hle⟩ := L4R1Complete.exists_lengthMinimalFor_of_witness _ c hwf hcomp
    apply Classical.byContradiction
    intro hlt
    obtain ⟨m, r', d, hm3, hmn, hdwf, hdcomp, hineq⟩ :=
      hstep n hn5 r d0 hmin (by omega)
    have := ih m hmn hm3 r' d hdwf hdcomp
    omega

theorem knuthK_three (r : Nat) : knuthK 3 r = if r % 3 = 0 then 3 else 4 := by
  unfold knuthK knuthDelta
  split <;> split <;> omega

theorem knuthK_four (r : Nat) : knuthK 4 r = if r % 3 = 2 then 6 else 7 := by
  unfold knuthK knuthDelta
  split <;> split <;> omega

theorem kLower_three : KLower 3 := by
  intro r c hwf hcomp
  have hcomp' : ∀ x, circuitOutput c x = MOD 3 (r % 3) 3 x := by
    intro x; rw [hcomp, MOD_mod_residue]
  rw [knuthK_three]
  have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hr with h | h | h <;> rw [h] at hcomp' <;> simp only [h]
  · exact L3StructuralLower.lower_ge_three 0 (by omega) hwf hcomp'
  · exact L3StructuralLower.lower_ge_four 1 (Or.inl rfl) hwf hcomp'
  · exact L3StructuralLower.lower_ge_four 2 (Or.inr rfl) hwf hcomp'

theorem kLower_four : KLower 4 := by
  intro r c hwf hcomp
  have hcomp' : ∀ x, circuitOutput c x = MOD 3 (r % 3) 4 x := by
    intro x; rw [hcomp, MOD_mod_residue]
  rw [knuthK_four]
  have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hr with h | h | h <;> rw [h] at hcomp' <;> simp only [h]
  · exact L4Lower7.mod40_lower_seven c hwf hcomp'
  · exact L4Lower7.mod41_lower_seven c hwf hcomp'
  · exact L4R1Complete.MOD3_4_gate_lower_bound 2 (by omega) c hwf hcomp'

/-- **Knuth's lower bound for every `n`, from the menu step alone.** -/
theorem knuth_lower_all_of_menu (hstep : ∀ n, 5 ≤ n → MenuStep n) :
    ∀ n, 3 ≤ n → KLower n :=
  knuth_lower_of_menu kLower_three kLower_four hstep

/-- Fix the last input: a shortened copy `e` of `fixInput m b c` that saved
    `fixThr` gates is a menu witness. -/
theorem menu_fix {r m : Nat} {c : Circuit} (hm : 3 ≤ m) (b : Bool)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (m + 1) x)
    (e : Circuit) (hewf : WFFrom 0 e)
    (he : ∀ x, circuitOutput e x = circuitOutput (fixInput m b c) x)
    (hlen : e.length + fixThr (m + 1) r b ≤ c.length) :
    ∃ (m' r' : Nat) (d : Circuit), 3 ≤ m' ∧ m' < m + 1 ∧ WFFrom 0 d ∧
      (∀ x, circuitOutput d x = MOD 3 r' m' x) ∧
      d.length + knuthK (m + 1) r ≤ c.length + knuthK m' r' := by
  refine ⟨m, r + 2 * bn b, e, hm, by omega, hewf, ?_, ?_⟩
  · intro x
    rw [he, circuitOutput_fixInput, hcomp, MOD_fixLast]
  · have := knuthK_fix m r b (by omega)
    omega

/-- Merge the last two inputs: saving three gates is a menu witness. -/
theorem menu_merge {r k : Nat} {c : Circuit} (hk : 2 ≤ k)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (k + 2) x)
    (e : Circuit) (hewf : WFFrom 0 e)
    (he : ∀ x, circuitOutput e x = circuitOutput (mergeLast (k + 1) c) x)
    (hlen : e.length + 3 ≤ c.length) :
    ∃ (m' r' : Nat) (d : Circuit), 3 ≤ m' ∧ m' < k + 2 ∧ WFFrom 0 d ∧
      (∀ x, circuitOutput d x = MOD 3 r' m' x) ∧
      d.length + knuthK (k + 2) r ≤ c.length + knuthK m' r' := by
  refine ⟨k + 1, r + 1, e, by omega, by omega, hewf, ?_, ?_⟩
  · intro x
    rw [he, circuitOutput_mergeLast, hcomp, MOD_mergeLast]
  · have h : knuthK (k + 1) (r + 1) + 3 = knuthK (k + 2) r := knuthK_merge (k + 1) r (by omega)
    omega

end KnuthMenu
