import KnuthConjecture.Foundations.GateEliminationOutputXor
import KnuthConjecture.Small.KnuthConstify

set_option autoImplicit false
namespace KnuthOutputGuard
open KnuthMenu KnuthMenuLemmas L4GraphReducedMinimal L4ActualGraphCounts
open L4R4ConeANDResidualClosed R1Star L4R3ReplaceGateAt

theorem getD_take_gate (c : Circuit) {M q : Nat} (hq : q < M) :
    (c.take M).getD q GATE_DEFAULT = c.getD q GATE_DEFAULT := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  simp [hq]

theorem runCircuitAux_append (x : Nat → Bool) :
    ∀ (xs ys : Circuit) (prior : List Bool),
      runCircuitAux x prior (xs ++ ys) =
        runCircuitAux x prior xs ++ runCircuitAux x (prior ++ runCircuitAux x prior xs) ys
  | [], ys, prior => by simp [runCircuitAux]
  | gd :: rest, ys, prior => by
      simp only [List.cons_append, runCircuitAux]
      rw [runCircuitAux_append x rest ys]
      simp [List.append_assoc]

theorem runCircuitAux_len (x : Nat → Bool) :
    ∀ (c : Circuit) (prior : List Bool), (runCircuitAux x prior c).length = c.length
  | [], _ => rfl
  | _ :: rest, prior => by simp [runCircuitAux, runCircuitAux_len x rest]

theorem getD_append_left' (l l' : List Bool) {i : Nat} (h : i < l.length) :
    (l ++ l').getD i false = l.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- A prefix computes the same values. -/
theorem gateValue_take (c : Circuit) (m : Nat) (x : Nat → Bool) {q : Nat} (hq : q < m)
    (hm : m ≤ c.length) : gateValue (c.take m) x q = gateValue c x q := by
  unfold gateValue
  conv => rhs; rw [← List.take_append_drop m c]
  rw [runCircuitAux_append, List.nil_append,
    getD_append_left' _ _ (by rw [runCircuitAux_len, List.length_take]; omega)]

theorem substCircuit_getD_prefix (c : Circuit) (hwf : WFFrom 0 c) (u : Nat) (b : Bool)
    (x : Nat → Bool) :
    ∀ p, p ≤ u → p < c.length →
      (runCircuitAux x [] (substCircuit u b c)).getD p false = (runCircuitAux x [] c).getD p false := by
  have hwf' := WFFrom_substCircuit 0 u b c hwf
  intro p
  induction p using Nat.strongRecOn with
  | _ p ih =>
    intro hpu hp
    have hp' : p < (substCircuit u b c).length := by simpa using hp
    rw [runCircuitAux_getD_self x _ hwf' p hp', runCircuitAux_getD_self x c hwf p hp]
    have hget : (substCircuit u b c).get ⟨p, hp'⟩ = substGate u b (c.get ⟨p, hp⟩) := by
      simp [substCircuit, List.getElem_map]
    rw [hget]
    have hok := WFFrom_get 0 c hwf p hp
    simp only [Nat.zero_add] at hok
    have hw : ∀ w : Wire, wireRefOk p w →
        getWire x (runCircuitAux x [] (substCircuit u b c)) (substWire u b w) =
          getWire x (runCircuitAux x [] c) w := by
      intro w hw
      cases w with
      | inp i => rfl
      | const b' => rfl
      | gate j =>
          have hjp : j < p := hw
          have hju : j ≠ u := by omega
          simp only [substWire, ite_eq_right hju, getWire]
          exact ih j hjp (by omega) (by omega)
    show evalGate (c.get ⟨p, hp⟩).fn
        (getWire x _ (substWire u b (c.get ⟨p, hp⟩).lhs))
        (getWire x _ (substWire u b (c.get ⟨p, hp⟩).rhs)) = _
    rw [hw _ hok.1, hw _ hok.2]

/-- `γ` when the first operand is `c₀`, the second operand otherwise. -/
def guardFn (c0 γ : Bool) : GateFn := .andLike c0 γ γ

theorem evalGate_guardFn (c0 γ u h : Bool) :
    evalGate (guardFn c0 γ) u h = if u = c0 then γ else h := by
  by_cases e : u = c0
  · simp [guardFn,evalGate,e]
  rw [ite_eq_right e,Bool.eq_not_of_ne e]
  simp [guardFn,evalGate]

def guarded (c : Circuit) (u : Nat) (c0 γ : Bool) : Circuit :=
  substCircuit u (!c0) c ++
    [{ fn := guardFn c0 γ, lhs := .gate u, rhs := .gate (c.length - 1) }]

theorem guarded_length (c : Circuit) (u : Nat) (c0 γ : Bool) :
    (guarded c u c0 γ).length = c.length + 1 := by
  simp [guarded]

theorem guarded_wf (c : Circuit) (hwf : WFFrom 0 c) (u : Nat) (hu : u < c.length) (c0 γ : Bool) :
    WFFrom 0 (guarded c u c0 γ) := by
  apply WFFrom_append_singleton 0 _ _ (WFFrom_substCircuit 0 u (!c0) c hwf)
  · show u < 0 + (substCircuit u (!c0) c).length
    simp; omega
  · show c.length - 1 < 0 + (substCircuit u (!c0) c).length
    simp; omega

theorem guarded_output {f : (Nat → Bool) → Bool} (c : Circuit) (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = f x) (u : Nat) (hu : u < c.length) (c0 γ : Bool)
    (hguard : ∀ x, (runCircuitAux x [] c).getD u false = c0 → f x = γ) :
    ∀ x, circuitOutput (guarded c u c0 γ) x = f x := by
  intro x
  have hpos : 0 < c.length := by omega
  unfold circuitOutput guarded
  rw [runCircuitAux_append, List.nil_append]
  simp only [runCircuitAux, List.getLastD_eq_getLast?, List.getLast?_append,
    List.getLast?_singleton, Option.some_or, Option.getD_some]
  rw [evalGate_guardFn]
  simp only [getWire]
  have hlen : (runCircuitAux x [] (substCircuit u (!c0) c)).length = c.length := by
    rw [runCircuitAux_len]; simp
  simp only [substCircuit_getD_prefix c hwf u (!c0) x u (Nat.le_refl u) hu]
  by_cases hU : (runCircuitAux x [] c).getD u false = c0
  · rw [ite_eq_left hU]
    exact (hguard x hU).symm
  · rw [ite_eq_right hU]
    have hval : (runCircuitAux x [] c).getD u false = !c0 := by
      cases c0 <;> cases h : (runCircuitAux x [] c).getD u false <;> simp_all
    rw [← substCircuit_correct_top u (!c0) x c hwf hval, ← hcomp,
      output_eq_getD_last c x hpos]

/-- **Output guard.** A test `U = c₀ ⇒ f = γ` saves `out(U) - 1` gates. -/
theorem output_guard {f : (Nat → Bool) → Bool}
    (hnc : ∀ b : Bool, ∃ x : Nat → Bool, f x ≠ b)
    (hnp : ∀ (i : Nat) (s : Bool), ∃ x : Nat → Bool, f x ≠ xor (x i) s)
    (c : Circuit) (hwf : WFFrom 0 c) (hcomp : ∀ x, circuitOutput c x = f x)
    (u : Nat) (hu : u < c.length) (c0 γ : Bool)
    (hguard : ∀ x, (runCircuitAux x [] c).getD u false = c0 → f x = γ) :
    ∃ d : Circuit, WFFrom 0 d ∧ (∀ x, circuitOutput d x = f x) ∧
      d.length + gateOutDeg c u ≤ c.length + 1 := by
  have gwf := guarded_wf c hwf u hu c0 γ
  have glen := guarded_length c u c0 γ
  have hget : ∀ q (hq : q < c.length),
      (guarded c u c0 γ).get ⟨q, by omega⟩ = substGate u (!c0) (c.get ⟨q, hq⟩) := by
    intro q hq
    have h1 : q < (substCircuit u (!c0) c).length := by simp; exact hq
    simp only [guarded, List.get_eq_getElem]
    rw [List.getElem_append_left h1]
    simp [substCircuit]
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ := CircuitShortenMany.shorten_many hnc hnp
    (guarded c u c0 γ).length (guarded c u c0 γ) (gateReaders c u) gwf
    (guarded_output c hwf hcomp u hu c0 γ hguard)
    (List.Nodup.sublist List.filter_sublist List.nodup_range)
    (fun q hq => by
      obtain ⟨hql, hread⟩ := mem_gateReaders hq
      refine ⟨by omega, by omega, ?_⟩
      apply const_operand_degenAllX gwf q (by omega)
      rw [hget q hql]
      rcases hread with h | h
      · exact Or.inl ⟨!c0, by show substWire u (!c0) _ = _; rw [h]; simp [substWire]⟩
      · exact Or.inr ⟨!c0, by show substWire u (!c0) _ = _; rw [h]; simp [substWire]⟩)
  refine ⟨d, hdwf, hdcomp, ?_⟩
  rw [gateReaders_length] at hdlen
  omega

/-- In a length-minimal circuit, a signal whose value forces the output
has at most one reader. -/
theorem guard_private {f : (Nat → Bool) → Bool}
    (hnc : ∀ b : Bool, ∃ x : Nat → Bool, f x ≠ b)
    (hnp : ∀ (i : Nat) (s : Bool), ∃ x : Nat → Bool, f x ≠ xor (x i) s)
    {c : Circuit} (hmin : LengthMinimalFor f c) (u : Nat) (hu : u < c.length) (c0 γ : Bool)
    (hguard : ∀ x, (runCircuitAux x [] c).getD u false = c0 → f x = γ) :
    gateOutDeg c u ≤ 1 := by
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ := output_guard hnc hnp c hmin.wf hmin.computes u hu c0 γ hguard
  have := hmin.minimal d hdwf hdcomp
  omega

/-- Wire value in the full run. -/
theorem wire_value_eq {c : Circuit} (x y : Nat → Bool) (w : Wire)
    (hinp : ∀ i, w = .inp i → x i = y i)
    (hgate : ∀ k, w = .gate k → gateValue c x k = gateValue c y k) :
    getWire x (runCircuitAux x [] c) w = getWire y (runCircuitAux y [] c) w := by
  cases w with
  | inp i => exact hinp i rfl
  | const b => rfl
  | gate k => exact hgate k rfl

/-- **Blocked chain.** Every reader of input `z` and of the chain `S` lies in
`S` or is `M`; `M` is an AND whose operand `U` (outside the chain) blocks it
at `bb`. Assignments differing only at `z` with `U = bb` give equal outputs. -/
theorem chain_blocked_output (c : Circuit) (hwf : WFFrom 0 c) (z : Nat) (S : Nat → Prop)
    (M : Nat) (hM : M < c.length) (a b cc bb : Bool)
    (hfn : (c.getD M GATE_DEFAULT).fn = .andLike a b cc) (U : Wire)
    (hbb : ((c.getD M GATE_DEFAULT).lhs = U ∧ bb = a) ∨ ((c.getD M GATE_DEFAULT).rhs = U ∧ bb = b))
    (hin : ∀ q : Nat, q < c.length →
      ((c.getD q GATE_DEFAULT).lhs = Wire.inp z ∨ (c.getD q GATE_DEFAULT).rhs = Wire.inp z) →
        S q ∨ q = M)
    (hS : ∀ q s : Nat, q < c.length → S s →
      ((c.getD q GATE_DEFAULT).lhs = Wire.gate s ∨ (c.getD q GATE_DEFAULT).rhs = Wire.gate s) →
        S q ∨ q = M)
    (hUz : U ≠ .inp z) (hUS : ∀ k, U = .gate k → ¬ S k)
    (hlast : ¬ S (c.length - 1))
    (x y : Nat → Bool) (hxy : ∀ t, t ≠ z → x t = y t)
    (hUx : getWire x (runCircuitAux x [] c) U = bb) :
    circuitOutput c x = circuitOutput c y := by
  have hok := WFFrom_getD_local 0 c hwf M hM
  simp only [Nat.zero_add] at hok
  -- `U` is computed before `M` and agrees on `x` and `y`.
  have hUeq : getWire x (runCircuitAux x [] c) U = getWire y (runCircuitAux y [] c) U := by
    apply wire_value_eq x y U
    · intro i hi
      exact hxy i (fun he => hUz (by rw [hi, he]))
    · intro k hk
      have hkM : k < M := by
        rcases hbb with ⟨hl, _⟩ | ⟨hr, _⟩
        · have := hok.1; rw [hl, hk] at this; exact this
        · have := hok.2; rw [hr, hk] at this; exact this
      have hpre := gateValues_eq_of_cut (c.take M) (WFFrom_take 0 M c hwf) S
        (i := z) (k := M)
        (fun q hq hread => by
          have hq' : q < M := by simp at hq; omega
          rw [getD_take_gate c hq'] at hread
          exact hin q (by omega) hread)
        (fun q s hq hs hread => by
          have hq' : q < M := by simp at hq; omega
          rw [getD_take_gate c hq'] at hread
          exact hS q s (by omega) hs hread)
        x y hxy (by
          unfold gateValue
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [runCircuitAux_len, List.length_take]; exact Nat.min_le_left _ _),
            List.getElem?_eq_none (by rw [runCircuitAux_len, List.length_take]; exact Nat.min_le_left _ _)])
        k (by simp; omega) (hUS k hk)
      have e1 := gateValue_take c M x hkM (Nat.le_of_lt hM)
      have e2 := gateValue_take c M y hkM (Nat.le_of_lt hM)
      rw [← e1, ← e2]
      exact hpre
  have hMx : gateValue c x M = cc := by
    rw [gateValue_self c hwf hM x, hfn]
    rcases hbb with ⟨hl, rfl⟩ | ⟨hr, rfl⟩
    · rw [hl, hUx]; simp [evalGate]
    · rw [hr, hUx]; simp [evalGate]
  have hMy : gateValue c y M = cc := by
    rw [gateValue_self c hwf hM y, hfn]
    rcases hbb with ⟨hl, rfl⟩ | ⟨hr, rfl⟩
    · rw [hl, ← hUeq, hUx]; simp [evalGate]
    · rw [hr, ← hUeq, hUx]; simp [evalGate]
  exact output_eq_of_cut c hwf S hin hS (by omega) hlast x y hxy (by rw [hMx, hMy])

/-- For `MOD₃` an input flip changes the weight by one, and two adjacent
weights are never both accepted. -/
theorem MOD3_flip_both_false (n r z : Nat) (hz : z < n) (x : Nat → Bool)
    (h : MOD 3 r n x = MOD 3 r n (upd x z (!x z))) : MOD 3 r n x = false := by
  have hp := popcountBelow_upd_lt n z hz (!x z) x
  unfold MOD at h ⊢
  generalize popcountBelow n (upd x z (!x z)) = Q at hp h
  apply decide_eq_false
  intro hc
  have hq := (decide_eq_decide.mp h).mp hc
  cases hxz : x z <;> simp [hxz] at hp <;> omega

/-- **`U = bb` forces `MOD₃ = 0`** when the only way from input `z` to the
output passes a chain into an AND blocked by `U`. -/
theorem chain_blocked_zero (n r : Nat) (c : Circuit) (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x) (z : Nat) (hz : z < n) (S : Nat → Prop)
    (M : Nat) (hM : M < c.length) (a b cc bb : Bool)
    (hfn : (c.getD M GATE_DEFAULT).fn = .andLike a b cc) (U : Wire)
    (hbb : ((c.getD M GATE_DEFAULT).lhs = U ∧ bb = a) ∨ ((c.getD M GATE_DEFAULT).rhs = U ∧ bb = b))
    (hin : ∀ q : Nat, q < c.length →
      ((c.getD q GATE_DEFAULT).lhs = Wire.inp z ∨ (c.getD q GATE_DEFAULT).rhs = Wire.inp z) →
        S q ∨ q = M)
    (hS : ∀ q s : Nat, q < c.length → S s →
      ((c.getD q GATE_DEFAULT).lhs = Wire.gate s ∨ (c.getD q GATE_DEFAULT).rhs = Wire.gate s) →
        S q ∨ q = M)
    (hUz : U ≠ .inp z) (hUS : ∀ k, U = .gate k → ¬ S k)
    (hlast : ¬ S (c.length - 1))
    (x : Nat → Bool) (hUx : getWire x (runCircuitAux x [] c) U = bb) :
    MOD 3 r n x = false := by
  apply MOD3_flip_both_false n r z hz x
  rw [← hcomp, ← hcomp]
  exact chain_blocked_output c hwf z S M hM a b cc bb hfn U hbb hin hS hUz hUS hlast x
    (upd x z (!x z)) (fun t ht => by simp [upd, ht]) hUx

/-- **The gate operand of a blocked AND reader of a degree-one input is
private** in a length-minimal circuit for `MOD₃` on `n ≥ 2` inputs. -/
theorem deg_one_and_operand_private (n r : Nat) (hn : 2 ≤ n) {c : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r n) c) (z : Nat) (hz : z < n) (hdeg : inpOutDeg c z = 1)
    (M : Nat) (hM : M < c.length) (a b cc : Bool)
    (hfn : (c.getD M GATE_DEFAULT).fn = .andLike a b cc) (k : Nat) (bb : Bool)
    (hzM : (c.getD M GATE_DEFAULT).lhs = .inp z ∨ (c.getD M GATE_DEFAULT).rhs = .inp z)
    (hbb : ((c.getD M GATE_DEFAULT).lhs = .gate k ∧ bb = a) ∨
      ((c.getD M GATE_DEFAULT).rhs = .gate k ∧ bb = b)) :
    gateOutDeg c k ≤ 1 := by
  have hwf := hmin.wf
  have hkM : k < M := by
    have hok := WFFrom_getD_local 0 c hwf M hM
    simp only [Nat.zero_add] at hok
    rcases hbb with ⟨hl, _⟩ | ⟨hr, _⟩
    · have := hok.1; rw [hl] at this; exact this
    · have := hok.2; rw [hr] at this; exact this
  apply guard_private (MOD3_not_const r n hn) (MOD3_not_proj r n hn) hmin k (by omega) bb false
  intro x hx
  apply chain_blocked_zero n r c hwf hmin.computes z hz (fun _ => False) M hM a b cc bb hfn
    (.gate k) hbb
    (fun q hq hread => Or.inr (inp_reader_unique_of_outDeg_one c z q M hdeg hq hM hread hzM))
    (fun _ _ _ hs _ => absurd hs id) (by simp) (fun _ _ h => h) id x
  simpa [getWire] using hx

end KnuthOutputGuard
