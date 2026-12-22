import KnuthConjecture.Small.InputWeight
import KnuthConjecture.Small.KnuthDeltaOne
import KnuthConjecture.Small.KnuthFiveLower
import KnuthConjecture.Small.L3ExactLoc2
import KnuthConjecture.Small.LSmallExact

set_option autoImplicit false

/-!
# Knuth's upper bound `L(n,r) ≤ 3n - 5 - δ` for every `n ≥ 3`

Explicit `B_2` chains whose correctness is an invariant of a mod-3 counter,
not an evaluation of the circuit.

The state after some inputs is a LOOSE encoding `E2 σ u v` of a counter
`σ`: `u = [σ ≡ 1]` exactly, `v = 1` at `σ ≡ 0`, `v = 0` at `σ ≡ 2`, and `v`
is arbitrary at `σ ≡ 1`.

* `step_E2`: three gates `P = ¬(u ⊕ y)`, `R = v ⊕ y`, `Q = R ∧ ¬u` give
  `E2 (σ + y + 1) Q P`: the counter advances by the input plus one.
* `fold_E2`: the last two of those gates read `[σ + y ≡ 0]`.
* Bases: two inputs give `E2 (ρ + s)` for `s = 1, 2` with two gates
  (`base_one`, `base_two`); three inputs give `E2 (ρ + 1)` with four gates
  (`base_three`), one gate less than a base plus a step.

Hence `2 + 3(n-3) + 2 = 3n - 5` gates for `δ = 0`, the shift `s` choosing
the residue, and `4 + 3(n-4) + 2 = 3n - 6` for `δ = 1`, where the residue
read out is forced to be `-n`, which is exactly the critical one.
-/

namespace KnuthUpper

open KnuthMenu LSmallExact

/-! ## The loose counter encoding -/

def E2 (σ : Nat) (u v : Bool) : Prop :=
  u = decide (σ % 3 = 1) ∧ (σ % 3 = 0 → v = true) ∧ (σ % 3 = 2 → v = false)

theorem mod3_cases (σ : Nat) : σ % 3 = 0 ∨ σ % 3 = 1 ∨ σ % 3 = 2 := by omega

private theorem bn_true {x : Bool} : x = true ↔ bn x = 1 := by cases x <;> decide

private theorem bn_false {x : Bool} : x = false ↔ bn x = 0 := by cases x <;> decide

private theorem bn_xor (a b : Bool) : bn (xor a b) = (bn a + bn b) % 2 := by
  exact KnuthBits.digit_xor a b

private theorem encoded {σ : Nat} {u v : Bool} : E2 σ u v ↔
    (bn u = 1 ↔ σ % 3 = 1) ∧ (σ % 3 = 0 → bn v = 1) ∧ (σ % 3 = 2 → bn v = 0) := by
  unfold E2
  rw [Bool.eq_iff_iff, decide_eq_true_eq, bn_true, bn_true, bn_false]

private theorem bn_and {x y : Bool} : bn (x && y) = 1 ↔ bn x = 1 ∧ bn y = 1 := by
  rw [← bn_true, Bool.and_eq_true, bn_true, bn_true]

/-- The two-gate output detects residue zero before the unit shift. -/
theorem fold_E2 (σ : Nat) (u v y : Bool) (h : E2 σ u v) :
    ((xor v y) && !u) = decide ((σ + bn y) % 3 = 0) := by
  rw [encoded] at h
  have := bn_le y
  have := bn_le u
  rw [Bool.eq_iff_iff, decide_eq_true_eq, bn_true, bn_and, bn_xor, bn_not]
  omega

/-- The step reuses the output of the fold as the next first bit. -/
theorem step_E2 (σ : Nat) (u v y : Bool) (h : E2 σ u v) :
    E2 (σ + bn y + 1) ((xor v y) && !u) (!(xor u y)) := by
  rw [encoded, ← bn_true, fold_E2 _ _ _ _ h, decide_eq_true_eq, bn_not, bn_xor]
  rw [encoded] at h
  have := bn_le u
  have := bn_le y
  omega

theorem base_one (a b : Bool) :
    E2 (bn a + bn b + 1) (!(a || b)) (a && b) := by
  have := bn_le a
  have := bn_le b
  rw [encoded, ← bn_true, Bool.not_eq_true', Bool.or_eq_false_iff, bn_false, bn_false]
  have := @bn_and a b
  have := bn_le (a && b)
  omega

theorem base_two (a b : Bool) :
    E2 (bn a + bn b + 2) (a && b) (xor a b) := by
  have := bn_le a
  have := bn_le b
  rw [encoded, bn_and, bn_xor]
  omega

/-- All three bits agree precisely at weights zero and three.
The second output records the complement of the parity. -/
theorem base_three (a b c : Bool) :
    E2 (bn a + bn b + bn c + 1) ((!(xor a b)) && (!(xor b c))) (xor (!(xor a b)) c) := by
  have := bn_le a
  have := bn_le b
  have := bn_le c
  have agree (x y : Bool) : bn (!(xor x y)) = 1 ↔ bn x = bn y := by
    have := bn_le x
    have := bn_le y
    rw [bn_not, bn_xor]
    omega
  rw [encoded, bn_and, agree, agree, Bool.not_xor, bn_not, bn_xor, bn_xor]
  omega

/-! ## Gates -/

def gXor (a b : Wire) : B2Gate := ⟨false, true, true, false, a, b⟩
def gXnor (a b : Wire) : B2Gate := ⟨true, false, false, true, a, b⟩
def gAnd (a b : Wire) : B2Gate := ⟨false, false, false, true, a, b⟩
def gNor (a b : Wire) : B2Gate := ⟨true, false, false, false, a, b⟩
def gAndNot (a b : Wire) : B2Gate := ⟨false, false, true, false, a, b⟩

/-- One counter step at gate position `k`, reading the state at `iU, iV`
and input `j`. The new state is `(k + 2, k)`. -/
def stepGates (k iU iV j : Nat) : List B2Gate :=
  [gXnor (.gate iU) (.inp j), gXor (.gate iV) (.inp j), gAndNot (.gate (k + 1)) (.gate iU)]

/-- `c` steps on inputs `j, …, j + c - 1`, then the fold on input `j + c`. -/
def tailGates : Nat → Nat → Nat → Nat → Nat → List B2Gate
  | k, iU, iV, j, 0 => [gXor (.gate iV) (.inp j), gAndNot (.gate k) (.gate iU)]
  | k, iU, iV, j, c + 1 => stepGates k iU iV j ++ tailGates (k + 3) (k + 2) k (j + 1) c

theorem tailGates_length : ∀ (c k iU iV j : Nat), (tailGates k iU iV j c).length = 3 * c + 2
  | 0, _, _, _, _ => rfl
  | c + 1, k, iU, iV, j => by
      simp only [tailGates, List.length_append, stepGates, List.length_cons, List.length_nil]
      rw [tailGates_length c]
      omega

/-! ## Evaluation -/

theorem getD_app_left {pr ys : List Bool} {i : Nat} (h : i < pr.length) :
    (pr ++ ys).getD i false = pr.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right (pr ys : List Bool) (i : Nat) :
    (pr ++ ys).getD (pr.length + i) false = ys.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega)]
  simp

theorem getD_three_two (pr : List Bool) {k : Nat} (a b c : Bool) (hk : pr.length = k) :
    (pr ++ [a, b, c]).getD (k + 2) false = c := by
  subst hk
  have := getD_app_right pr [a, b, c] 2
  rw [this]
  rfl

theorem getD_three_zero (pr : List Bool) {k : Nat} (a b c : Bool) (hk : pr.length = k) :
    (pr ++ [a, b, c]).getD k false = a := by
  subst hk
  have := getD_app_right pr [a, b, c] 0
  rw [Nat.add_zero] at this
  rw [this]
  rfl

theorem getLastD_app {l l' : List Bool} (h : l' ≠ []) :
    (l ++ l').getLastD false = l'.getLastD false := by
  rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_append]
  cases hl : l'.getLast? with
  | none => simp_all
  | some a => simp

/-- The three step values, from any prior of length `k` holding the state. -/
theorem run_step (x : Nat → Bool) (pr : List Bool) (k iU iV j : Nat)
    (hk : pr.length = k) (hU : iU < k) (hV : iV < k) :
    runB2Aux x pr (stepGates k iU iV j) =
      [!(xor (pr.getD iU false) (x j)), xor (pr.getD iV false) (x j),
        (xor (pr.getD iV false) (x j)) && !(pr.getD iU false)] := by
  subst hk
  have e1 : (pr ++ [!(xor (pr.getD iU false) (x j))]).getD iV false = pr.getD iV false :=
    getD_app_left hV
  have e2 : (pr ++ [!(xor (pr.getD iU false) (x j))] ++ [xor (pr.getD iV false) (x j)]).getD
      (pr.length + 1) false = xor (pr.getD iV false) (x j) := by
    rw [List.append_assoc, getD_app_right]; rfl
  have e3 : (pr ++ [!(xor (pr.getD iU false) (x j))] ++ [xor (pr.getD iV false) (x j)]).getD
      iU false = pr.getD iU false := by
    rw [List.append_assoc, getD_app_left hU]
  simp only [stepGates, gXnor, gXor, gAndNot, runB2Aux, getWire, tableEval_xnor,
    tableEval_xor, tableEval_and_not, e1, e2, e3]

/-- **The tail computes the fold of the counter.** -/
theorem run_tail (x : Nat → Bool) :
    ∀ (c k iU iV j s : Nat) (pr : List Bool), pr.length = k → iU < k → iV < k →
      E2 (popcountBelow j x + s) (pr.getD iU false) (pr.getD iV false) →
      (runB2Aux x pr (tailGates k iU iV j c)).getLastD false =
        decide ((popcountBelow (j + c + 1) x + s + c) % 3 = 0)
  | 0, k, iU, iV, j, s, pr, hk, hU, hV, hE => by
      subst hk
      have e1 : (pr ++ [xor (pr.getD iV false) (x j)]).getD pr.length false =
          xor (pr.getD iV false) (x j) := by
        have := getD_app_right pr [xor (pr.getD iV false) (x j)] 0
        simp only [Nat.add_zero, List.getD_cons_zero] at this
        exact this
      have e2 : (pr ++ [xor (pr.getD iV false) (x j)]).getD iU false = pr.getD iU false :=
        getD_app_left hU
      simp only [tailGates, gXor, gAndNot, runB2Aux, getWire, tableEval_xor, tableEval_and_not,
        e1, e2, List.getLastD_cons, List.getLastD_nil]
      rw [fold_E2 _ _ _ _ hE, popcountBelow_succ_bn]
      apply decide_eq_decide.mpr
      omega
  | c + 1, k, iU, iV, j, s, pr, hk, hU, hV, hE => by
      simp only [tailGates]
      rw [runB2Aux_append, run_step x pr k iU iV j hk hU hV]
      have hne : runB2Aux x (pr ++ [!(xor (pr.getD iU false) (x j)),
          xor (pr.getD iV false) (x j),
          (xor (pr.getD iV false) (x j)) && !(pr.getD iU false)])
          (tailGates (k + 3) (k + 2) k (j + 1) c) ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [runB2Aux_length, tailGates_length] at this
        simp at this
      rw [getLastD_app hne]
      have hE' := step_E2 _ _ _ (x j) hE
      have ih := run_tail x c (k + 3) (k + 2) k (j + 1) (s + 1)
        (pr ++ [!(xor (pr.getD iU false) (x j)), xor (pr.getD iV false) (x j),
          (xor (pr.getD iV false) (x j)) && !(pr.getD iU false)]) (by simp [hk]) (by omega)
        (by omega) (by
          rw [getD_three_two _ _ _ _ hk, getD_three_zero _ _ _ _ hk, popcountBelow_succ_bn]
          have : popcountBelow j x + bn (x j) + (s + 1) = popcountBelow j x + s + bn (x j) + 1 := by
            omega
          rw [this]
          exact hE')
      rw [ih]
      apply decide_eq_decide.mpr
      have : j + 1 + c + 1 = j + (c + 1) + 1 := by omega
      rw [this]
      omega

/-! ## Whole chains -/

/-- A base followed by the tail; the output is the last gate. -/
def chain (base : List B2Gate) (k iU iV j c : Nat) : B2Circuit :=
  { gates := base ++ tailGates k iU iV j c, out := .gate (base.length + (3 * c + 1)) }

theorem chain_length (base : List B2Gate) (k iU iV j c : Nat) :
    (chain base k iU iV j c).gates.length = base.length + (3 * c + 2) := by
  simp [chain, tailGates_length]

theorem getD_last_eq (l : List Bool) (m : Nat) (h : l.length = m + 1) :
    l.getD m false = l.getLastD false := by
  rw [List.getLastD_eq_getLast?, List.getD_eq_getElem?_getD,
    List.getLast?_eq_getElem?, h, Nat.add_sub_cancel]

theorem chain_output (x : Nat → Bool) (base : List B2Gate) (k iU iV j c s : Nat)
    (hk : base.length = k) (hU : iU < k) (hV : iV < k)
    (hE : E2 (popcountBelow j x + s) ((runB2Aux x [] base).getD iU false)
      ((runB2Aux x [] base).getD iV false)) :
    (chain base k iU iV j c).output x =
      decide ((popcountBelow (j + c + 1) x + s + c) % 3 = 0) := by
  subst hk
  have hbl : (runB2Aux x [] base).length = base.length := runB2Aux_length x [] base
  simp only [chain, B2Circuit.output, getWire]
  rw [runB2Aux_append, List.nil_append]
  have := getD_app_right (runB2Aux x [] base) (runB2Aux x (runB2Aux x [] base)
    (tailGates base.length iU iV j c)) (3 * c + 1)
  rw [hbl] at this
  rw [this, getD_last_eq _ _ (by rw [runB2Aux_length, tailGates_length]),
    run_tail x c base.length iU iV j s _ hbl hU hV hE]

theorem B2WFFrom_append :
    ∀ (gs hs : List B2Gate) (off : Nat), B2WFFrom off gs → B2WFFrom (off + gs.length) hs →
      B2WFFrom off (gs ++ hs)
  | [], hs, off, _, h => by simpa using h
  | g :: gs, hs, off, ⟨hl, hr, hrest⟩, h =>
      ⟨hl, hr, B2WFFrom_append gs hs (off + 1) hrest (by
        simp only [List.length_cons] at h
        rw [show off + 1 + gs.length = off + (gs.length + 1) by omega]
        exact h)⟩

theorem tailGates_wf : ∀ (c k iU iV j : Nat), iU < k → iV < k →
    B2WFFrom k (tailGates k iU iV j c)
  | 0, k, iU, iV, j, hU, hV =>
      ⟨hV, trivial, Nat.lt_succ_self k, Nat.lt_succ_of_lt hU, trivial⟩
  | c + 1, k, iU, iV, j, hU, hV => by
      simp only [tailGates]
      apply B2WFFrom_append
      · exact ⟨hU, trivial, Nat.lt_succ_of_lt hV, trivial, Nat.lt_succ_self (k + 1),
          Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hU), trivial⟩
      · simp only [stepGates, List.length_cons, List.length_nil]
        exact tailGates_wf c (k + 3) (k + 2) k (j + 1) (by omega) (by omega)

theorem chain_wf (base : List B2Gate) (k iU iV j c : Nat) (hk : base.length = k)
    (hbase : B2WFFrom 0 base) (hU : iU < k) (hV : iV < k) :
    (chain base k iU iV j c).WF := by
  refine ⟨B2WFFrom_append _ _ 0 hbase (by rw [hk, Nat.zero_add]; exact tailGates_wf c k iU iV j hU hV), ?_⟩
  simp only [chain, List.length_append, tailGates_length, wireRefOk]
  omega

/-! ## Bases -/

def base1 : List B2Gate := [gNor (.inp 0) (.inp 1), gAnd (.inp 0) (.inp 1)]
def base2 : List B2Gate := [gAnd (.inp 0) (.inp 1), gXor (.inp 0) (.inp 1)]
def base3 : List B2Gate :=
  [gXnor (.inp 0) (.inp 1), gXnor (.inp 1) (.inp 2), gAnd (.gate 0) (.gate 1),
    gXor (.gate 0) (.inp 2)]

theorem popcount_two (x : Nat → Bool) : popcountBelow 2 x = bn (x 0) + bn (x 1) := by
  rw [popcountBelow_succ_bn, popcountBelow_succ_bn]
  simp [popcountBelow]

theorem popcount_three (x : Nat → Bool) :
    popcountBelow 3 x = bn (x 0) + bn (x 1) + bn (x 2) := by
  rw [popcountBelow_succ_bn, popcount_two]

theorem base1_E2 (x : Nat → Bool) :
    E2 (popcountBelow 2 x + 1) ((runB2Aux x [] base1).getD 0 false)
      ((runB2Aux x [] base1).getD 1 false) := by
  have hn : tableEval true false false false (x 0) (x 1) = !(x 0 || x 1) := by
    cases x 0 <;> cases x 1 <;> rfl
  simp only [base1, gNor, gAnd, runB2Aux, getWire, tableEval_and, hn, List.getD_cons_zero,
    List.getD_cons_succ, popcount_two]
  exact base_one _ _

theorem base2_E2 (x : Nat → Bool) :
    E2 (popcountBelow 2 x + 2) ((runB2Aux x [] base2).getD 0 false)
      ((runB2Aux x [] base2).getD 1 false) := by
  simp only [base2, gAnd, gXor, runB2Aux, getWire, tableEval_and, tableEval_xor,
    List.getD_cons_zero, List.getD_cons_succ, popcount_two]
  exact base_two _ _

theorem base3_E2 (x : Nat → Bool) :
    E2 (popcountBelow 3 x + 1) ((runB2Aux x [] base3).getD 2 false)
      ((runB2Aux x [] base3).getD 3 false) := by
  simp only [base3, gXnor, gAnd, gXor, runB2Aux, getWire, tableEval_and, tableEval_xor,
    tableEval_xnor, List.getD_cons_zero, List.getD_cons_succ, List.nil_append,
    List.cons_append, popcount_three]
  exact base_three _ _ _

/-! ## Witnesses of size `K(n,r)` -/

theorem mod_eq_of (r ρ t : Nat) (h : (t + r) % 3 = 0) :
    decide ((ρ + t) % 3 = 0) = decide (ρ % 3 = r % 3) := by
  apply decide_eq_decide.mpr
  omega

/-- **Knuth's upper bound as explicit circuits**, every `n ≥ 3`, every `r`. -/
theorem upper_witness (n r : Nat) (hn : 3 ≤ n) :
    ∃ C : B2Circuit, C.WF ∧ C.gates.length = knuthK n r ∧
      ∀ x, C.output x = MOD 3 r n x := by
  by_cases hδ : (n + r) % 3 = 0
  · have hK : knuthK n r = 3 * n - 6 := by simp [knuthK, knuthDelta, hδ]; omega
    by_cases h3 : n = 3
    · subst h3
      refine ⟨witness_r0, witness_r0_wf, by rw [hK]; rfl, fun x => ?_⟩
      rw [witness_r0_output, MOD_mod_residue 3 r 3, show r % 3 = 0 by omega]
    · refine ⟨chain base3 4 2 3 3 (n - 4), chain_wf base3 4 2 3 3 (n - 4) rfl
        (by simp [base3, gXnor, gAnd, gXor, B2WFFrom, wireRefOk]) (by omega) (by omega),
        by rw [chain_length, hK]; simp [base3]; omega, fun x => ?_⟩
      rw [chain_output x base3 4 2 3 3 (n - 4) 1 rfl (by omega) (by omega) (base3_E2 x),
        show 3 + (n - 4) + 1 = n by omega, Nat.add_assoc]
      exact mod_eq_of r _ _ (by omega)
  · have hK : knuthK n r = 3 * n - 5 := by simp [knuthK, knuthDelta, hδ]
    by_cases h1 : (n + r) % 3 = 1
    · refine ⟨chain base2 2 0 1 2 (n - 3), chain_wf base2 2 0 1 2 (n - 3) rfl
        (by simp [base2, gAnd, gXor, B2WFFrom, wireRefOk]) (by omega) (by omega),
        by rw [chain_length, hK]; simp [base2]; omega, fun x => ?_⟩
      rw [chain_output x base2 2 0 1 2 (n - 3) 2 rfl (by omega) (by omega) (base2_E2 x),
        show 2 + (n - 3) + 1 = n by omega, Nat.add_assoc]
      exact mod_eq_of r _ _ (by omega)
    · refine ⟨chain base1 2 0 1 2 (n - 3), chain_wf base1 2 0 1 2 (n - 3) rfl
        (by simp [base1, gNor, gAnd, B2WFFrom, wireRefOk]) (by omega) (by omega),
        by rw [chain_length, hK]; simp [base1]; omega, fun x => ?_⟩
      rw [chain_output x base1 2 0 1 2 (n - 3) 1 rfl (by omega) (by omega) (base1_E2 x),
        show 2 + (n - 3) + 1 = n by omega, Nat.add_assoc]
      exact mod_eq_of r _ _ (by omega)

/-- `L(n,r) ≤ K(n,r)` for every `n ≥ 3` and `r`. -/
theorem L_le_knuthK (n r : Nat) (hn : 3 ≤ n) : L n r ≤ knuthK n r := by
  obtain ⟨C, hwf, hlen, hc⟩ := upper_witness n r hn
  have := (L_spec n r C hwf hc).1 C hwf hc
  omega

/-- A lower bound over `WFFrom` circuits transfers to `B_2` circuits. -/
theorem b2_lower_of_KLower {n : Nat} (hn : 2 ≤ n) (h : KLower n) (r : Nat) (C : B2Circuit)
    (hwf : C.WF) (hc : ∀ x, C.output x = MOD 3 r n x) : knuthK n r ≤ C.gates.length := by
  obtain ⟨c, hcwf, hlen, hcc⟩ := exists_wf_le_of_b2 C hwf hc
    (KnuthMenuLemmas.MOD3_not_const r n hn)
    (fun i => by simpa using KnuthMenuLemmas.MOD3_not_proj r n hn i false)
  have := h r c hcwf hcc
  omega

/-- The lower bound at `n` gives the exact value at `n`. -/
theorem L_eq_knuthK_of_KLower {n : Nat} (hn : 3 ≤ n) (h : KLower n) (r : Nat) :
    L n r = knuthK n r := by
  obtain ⟨C, hwf, hlen, hc⟩ := upper_witness n r hn
  exact L_eq_of_exact n r _ ⟨fun D hD hDc => b2_lower_of_KLower (by omega) h r D hD hDc,
    C, hwf, hlen, hc⟩

/-- **Knuth's conjecture, reduced.** The `δ = 0` menu step at every `n ≥ 5`
gives `L(n,r) = K(n,r)` for all `n ≥ 3` and all `r`. -/
theorem knuth_all_of_delta_zero (h : ∀ n, 5 ≤ n → KnuthDeltaOne.MenuStepDeltaZero n) :
    ∀ n, 3 ≤ n → ∀ r, L n r = knuthK n r :=
  fun n hn r => L_eq_knuthK_of_KLower hn (KnuthDeltaOne.knuth_lower_all_of_delta_zero h n hn) r

/-- `L(5,1) = 9`: the critical five-input class is exact. -/
theorem L_5_1 : L 5 1 = 9 := by
  obtain ⟨C, hwf, hlen, hc⟩ := upper_witness 5 1 (by omega)
  have hK : knuthK 5 1 = 9 := by simp [knuthK, knuthDelta]
  exact L_eq_of_exact 5 1 9 ⟨fun D hD hDc => KnuthFiveLower.b2_size_ge_nine 1 D hD hDc,
    C, hwf, by rw [hlen, hK], hc⟩

#print axioms step_E2
#print axioms fold_E2
#print axioms run_tail
#print axioms chain_output
#print axioms upper_witness
#print axioms L_le_knuthK
#print axioms L_eq_knuthK_of_KLower
#print axioms knuth_all_of_delta_zero
#print axioms L_5_1

end KnuthUpper
