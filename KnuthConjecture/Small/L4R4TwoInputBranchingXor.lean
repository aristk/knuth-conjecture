import KnuthConjecture.Small.L4OutputBypassLong

set_option autoImplicit false
namespace L4R4TwoInputBranchingXor
open L4Canonical
open L4GraphReducedMinimal
open L4R3OutputBypass
open L4OutputBypassCounts
open L4OutputBypassLong

/-- Removing an internal degenerate position keeps the computed function
and transports degeneracy of every earlier position. -/
theorem internal_eliminate
    {F : (Nat → Bool) → Bool} {c : Circuit}
    (hwf : WFFrom 0 c)
    (hcomp : ∀ x : Nat → Bool, circuitOutput c x = F x)
    {p : Nat} (hp : p < c.length) (hint : p + 1 < c.length)
    (hdeg : DegenAllX c p) :
    ∃ c' : Circuit,
      WFFrom 0 c' ∧
      (∀ x : Nat → Bool, circuitOutput c' x = F x) ∧
      c'.length + 1 = c.length ∧
      (∀ q : Nat, q < p → DegenAllX c q → DegenAllX c' q) := by
  obtain ⟨c', hwf', _hmu, hrun, hlen, _hcontent⟩ :=
    eliminate_step_allX c hwf p hp hdeg
  refine ⟨c', hwf', ?_, by omega, ?_⟩
  · intro x
    unfold circuitOutput
    rw [hrun x]
    rw [removeAt_getLastD_eq_of_ne_last (runCircuitAux x [] c) false p
      (by rw [runCircuitAux_length]; exact hint)]
    exact hcomp x
  · intro q hq hdq
    exact DegenAllX_transport c c' p q hq hrun hdq

/-- A degenerate last position is bypassed by truncating through an earlier
surviving gate; a constant or single-input output contradicts the target
profile. -/
theorem last_degenerate_bypass
    {F : (Nat → Bool) → Bool} {c : Circuit}
    (hnc : ∀ b : Bool, ∃ x : Nat → Bool, F x ≠ b)
    (hnp : ∀ (i : Nat) (s : Bool), ∃ x : Nat → Bool, F x ≠ xor (x i) s)
    (hcomp : ∀ x : Nat → Bool, circuitOutput c x = F x)
    {p : Nat} (hlast : p + 1 = c.length)
    (hdeg : DegenAllX c p) :
    ∃ k : Nat, ∃ s : Bool, k < p ∧
      ∀ x : Nat → Bool, circuitOutput (truncBiasGate c k s) x = F x := by
  have hcpos : 0 < c.length := by omega
  have hout :
      ∀ x : Nat → Bool,
        F x = (runCircuitAux x [] c).getD p false := by
    intro x
    rw [← hcomp x, output_eq_getD_last c x hcpos]
    congr 1
    omega
  rcases hdeg with ⟨b, hb⟩ | ⟨z, s, hz, hzne, hval⟩
  · obtain ⟨x, hx⟩ := hnc b
    exact False.elim (hx ((hout x).trans (hb x)))
  · cases hzw : z with
    | const b =>
        obtain ⟨x, hx⟩ := hnc (xor b s)
        apply False.elim
        apply hx
        rw [hout x, hval x, hzw]
        rfl
    | inp i =>
        obtain ⟨x, hx⟩ := hnp i s
        apply False.elim
        apply hx
        rw [hout x, hval x, hzw]
        rfl
    | gate k =>
        have hkLe : k ≤ p := hz k hzw
        have hkNe : k ≠ p := by
          intro hkp
          apply hzne
          rw [hzw, hkp]
        have hkP : k < p := by omega
        have hkC : k < c.length := by omega
        refine ⟨k, s, hkP, ?_⟩
        intro x
        rw [circuitOutput_truncBiasGate c x hkC s, hout x, hval x, hzw]
        rfl

/-- Degeneracy at or below the surviving gate survives the bypass. -/
theorem degen_truncBiasGate_le
    {c : Circuit} {k p : Nat} (s : Bool)
    (hk : k < c.length) (hpk : p ≤ k)
    (hdeg : DegenAllX c p) :
    DegenAllX (truncBiasGate c k s) p := by
  rcases Nat.lt_or_ge p k with hlt | hge
  · exact DegenAllX_truncBiasGate_of_lt c k s p hlt hk hdeg
  · have hpk' : p = k := by omega
    subst hpk'
    exact DegenAllX_truncBiasGate_at c p s hk hdeg

/-- One degenerate position shortens the circuit by one gate. -/
theorem shorten_one
    {F : (Nat → Bool) → Bool}
    (hnc : ∀ b : Bool, ∃ x : Nat → Bool, F x ≠ b)
    (hnp : ∀ (i : Nat) (s : Bool), ∃ x : Nat → Bool, F x ≠ xor (x i) s)
    {c : Circuit}
    (hwf : WFFrom 0 c)
    (hcomp : ∀ x : Nat → Bool, circuitOutput c x = F x)
    {p : Nat} (hp : p < c.length)
    (hdeg : DegenAllX c p) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool, circuitOutput d x = F x) ∧
      d.length + 1 ≤ c.length := by
  by_cases hint : p + 1 < c.length
  · obtain ⟨c', hwf', hcomp', hlen', _⟩ :=
      internal_eliminate hwf hcomp hp hint hdeg
    exact ⟨c', hwf', hcomp', by omega⟩
  · obtain ⟨k, s, hkp, hcompT⟩ :=
      last_degenerate_bypass hnc hnp hcomp (by omega) hdeg
    have hkC : k < c.length := by omega
    refine ⟨truncBiasGate c k s, WFFrom_truncBiasGate c hwf k s,
      hcompT, ?_⟩
    rw [truncBiasGate_length c hkC s]
    omega

/-- Two degenerate positions shorten the circuit by two gates. -/
theorem shorten_two
    {F : (Nat → Bool) → Bool}
    (hnc : ∀ b : Bool, ∃ x : Nat → Bool, F x ≠ b)
    (hnp : ∀ (i : Nat) (s : Bool), ∃ x : Nat → Bool, F x ≠ xor (x i) s)
    {c : Circuit}
    (hwf : WFFrom 0 c)
    (hcomp : ∀ x : Nat → Bool, circuitOutput c x = F x)
    {p q : Nat} (hpq : p < q) (hq : q < c.length)
    (hdegP : DegenAllX c p) (hdegQ : DegenAllX c q) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool, circuitOutput d x = F x) ∧
      d.length + 2 ≤ c.length := by
  by_cases hint : q + 1 < c.length
  · obtain ⟨c', hwf', hcomp', hlen', htr⟩ :=
      internal_eliminate hwf hcomp hq hint hdegQ
    obtain ⟨d, hwfD, hcompD, hlenD⟩ :=
      shorten_one hnc hnp hwf' hcomp' (by omega) (htr p hpq hdegP)
    exact ⟨d, hwfD, hcompD, by omega⟩
  · obtain ⟨k, s, hkq, hcompT⟩ :=
      last_degenerate_bypass hnc hnp hcomp (by omega) hdegQ
    have hkC : k < c.length := by omega
    have hlenT : (truncBiasGate c k s).length = k + 1 :=
      truncBiasGate_length c hkC s
    have hwfT := WFFrom_truncBiasGate c hwf k s
    rcases Nat.lt_or_ge k p with hkp | hpk
    · refine ⟨truncBiasGate c k s, hwfT, hcompT, ?_⟩
      omega
    · obtain ⟨d, hwfD, hcompD, hlenD⟩ :=
        shorten_one hnc hnp hwfT hcompT (by omega)
          (degen_truncBiasGate_le s hkC hpk hdegP)
      exact ⟨d, hwfD, hcompD, by omega⟩

/-- Three degenerate positions shorten the circuit by three gates. -/
theorem shorten_three
    {F : (Nat → Bool) → Bool}
    (hnc : ∀ b : Bool, ∃ x : Nat → Bool, F x ≠ b)
    (hnp : ∀ (i : Nat) (s : Bool), ∃ x : Nat → Bool, F x ≠ xor (x i) s)
    {c : Circuit}
    (hwf : WFFrom 0 c)
    (hcomp : ∀ x : Nat → Bool, circuitOutput c x = F x)
    {p q r : Nat} (hpq : p < q) (hqr : q < r) (hr : r < c.length)
    (hdegP : DegenAllX c p) (hdegQ : DegenAllX c q)
    (hdegR : DegenAllX c r) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool, circuitOutput d x = F x) ∧
      d.length + 3 ≤ c.length := by
  by_cases hint : r + 1 < c.length
  · obtain ⟨c', hwf', hcomp', hlen', htr⟩ :=
      internal_eliminate hwf hcomp hr hint hdegR
    obtain ⟨d, hwfD, hcompD, hlenD⟩ :=
      shorten_two hnc hnp hwf' hcomp' hpq (by omega)
        (htr p (by omega) hdegP) (htr q hqr hdegQ)
    exact ⟨d, hwfD, hcompD, by omega⟩
  · obtain ⟨k, s, hkr, hcompT⟩ :=
      last_degenerate_bypass hnc hnp hcomp (by omega) hdegR
    have hkC : k < c.length := by omega
    have hlenT : (truncBiasGate c k s).length = k + 1 :=
      truncBiasGate_length c hkC s
    have hwfT := WFFrom_truncBiasGate c hwf k s
    rcases Nat.lt_or_ge k p with hkp | hpk
    · refine ⟨truncBiasGate c k s, hwfT, hcompT, ?_⟩
      omega
    · rcases Nat.lt_or_ge k q with hkq | hqk
      · obtain ⟨d, hwfD, hcompD, hlenD⟩ :=
          shorten_one hnc hnp hwfT hcompT (by omega)
            (degen_truncBiasGate_le s hkC hpk hdegP)
        exact ⟨d, hwfD, hcompD, by omega⟩
      · obtain ⟨d, hwfD, hcompD, hlenD⟩ :=
          shorten_two hnc hnp hwfT hcompT hpq (by omega)
            (degen_truncBiasGate_le s hkC hpk hdegP)
            (degen_truncBiasGate_le s hkC hqk hdegQ)
        exact ⟨d, hwfD, hcompD, by omega⟩

/-- Whether a wire is primary input zero. -/
def zeroBit : Wire → Bool
  | .inp m => decide (m = 0)
  | .gate _ => false
  | .const _ => false

/-- A gate function with complemented operands absorbed into its biases. -/
def negFnZero (su sv : Bool) : GateFn → GateFn
  | .xorLike a => .xorLike (xor a (xor su sv))
  | .andLike a b cc => .andLike (xor a su) (xor b sv) cc

theorem evalGate_negFnZero (su sv : Bool) (fn : GateFn) (u v : Bool) :
    evalGate (negFnZero su sv fn) u v =
      evalGate fn (xor u su) (xor v sv) := by
  cases fn with
  | xorLike a =>
      simp only [negFnZero, evalGate]
      cases a <;> cases su <;> cases sv <;> simp
  | andLike a b cc =>
      simp only [negFnZero, evalGate]
      cases a <;> cases b <;> cases su <;> cases sv <;> simp

def negGateZero (gd : GateDef) : GateDef :=
  { gd with fn := negFnZero (zeroBit gd.lhs) (zeroBit gd.rhs) gd.fn }

/-- The circuit reading input zero complemented; wires are unchanged. -/
def negateZero (c : Circuit) : Circuit :=
  c.map negGateZero

/-- The assignment with bit zero complemented. -/
def flipZero (x : Nat → Bool) : Nat → Bool :=
  fun m => if m = 0 then !x m else x m

theorem getWire_flipZero (x : Nat → Bool) (prior : List Bool) (w : Wire) :
    getWire (flipZero x) prior w = xor (getWire x prior w) (zeroBit w) := by
  cases w with
  | inp m =>
      by_cases hm : m = 0
      · simp [getWire, flipZero, zeroBit, hm]
      · simp [getWire, flipZero, zeroBit, hm]
  | gate k => simp [getWire, zeroBit]
  | const b => simp [getWire, zeroBit]

theorem runCircuitAux_negateZero (x : Nat → Bool) :
    ∀ (prior : List Bool) (c : Circuit),
      runCircuitAux x prior (negateZero c) =
        runCircuitAux (flipZero x) prior c := by
  intro prior c
  induction c generalizing prior with
  | nil => rfl
  | cons gd rest ih =>
      have hv :
          evalGate (negGateZero gd).fn
              (getWire x prior (negGateZero gd).lhs)
              (getWire x prior (negGateZero gd).rhs) =
            evalGate gd.fn (getWire (flipZero x) prior gd.lhs)
              (getWire (flipZero x) prior gd.rhs) := by
        show evalGate (negFnZero (zeroBit gd.lhs) (zeroBit gd.rhs) gd.fn)
            (getWire x prior gd.lhs) (getWire x prior gd.rhs) = _
        rw [evalGate_negFnZero, getWire_flipZero, getWire_flipZero]
      show evalGate (negGateZero gd).fn
            (getWire x prior (negGateZero gd).lhs)
            (getWire x prior (negGateZero gd).rhs) ::
          runCircuitAux x (prior ++ [evalGate (negGateZero gd).fn
            (getWire x prior (negGateZero gd).lhs)
            (getWire x prior (negGateZero gd).rhs)]) (negateZero rest) =
        evalGate gd.fn (getWire (flipZero x) prior gd.lhs)
            (getWire (flipZero x) prior gd.rhs) ::
          runCircuitAux (flipZero x) (prior ++ [evalGate gd.fn
            (getWire (flipZero x) prior gd.lhs)
            (getWire (flipZero x) prior gd.rhs)]) rest
      rw [hv]
      exact congrArg _ (ih _)

theorem WFFrom_negateZero :
    ∀ (off : Nat) (c : Circuit), WFFrom off c → WFFrom off (negateZero c)
  | _, [], _ => trivial
  | off, _ :: rest, ⟨hl, hr, hrest⟩ =>
      ⟨hl, hr, WFFrom_negateZero (off + 1) rest hrest⟩

def bn (v : Bool) : Nat := if v then 1 else 0

/-- The lowest index outside `{i, j}`. -/
def otherLow (i j : Nat) : Nat :=
  if 0 ≠ i ∧ 0 ≠ j then 0 else if 1 ≠ i ∧ 1 ≠ j then 1 else 2

/-- Merge inputs `i, j` into input zero and send the other two inputs to
`1, 2`. -/
def mergeMap (i j : Nat) (m : Nat) : Nat :=
  if m = i ∨ m = j then 0 else if m = otherLow i j then 1 else 2

theorem popcount_three (x : Nat → Bool) :
    popcountBelow 3 x = bn (x 0) + bn (x 1) + bn (x 2) := by
  simp only [popcountBelow_succ, bn]
  simp [popcountBelow]

theorem popcount_four (x : Nat → Bool) :
    popcountBelow 4 x = bn (x 0) + bn (x 1) + bn (x 2) + bn (x 3) := by
  simp only [popcountBelow_succ, bn]
  simp [popcountBelow]

/-- With `x_j = x_i` the count is `2 x_i + x_k + x_l`; complementing
`x_i` turns residue `0` into residue `1`, since
`2 (1 - a) + b + d = 0 (mod 3)` iff `a + b + d = 1 (mod 3)`. -/
theorem merged_target (i j : Nat) (hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (x : Nat → Bool) :
    MOD 3 0 4 (fun m => flipZero x (mergeMap i j m)) = MOD 3 1 3 x := by
  unfold MOD
  rw [popcount_four, popcount_three]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hij
    | (simp only [mergeMap, otherLow, flipZero]; simp;
        cases x 0 <;> simp [bn] <;> omega)

/-- `MOD 3 1 3` is not constant. -/
theorem mod313_not_const (b : Bool) : ∃ x : Nat → Bool, MOD 3 1 3 x ≠ b := by
  cases b with
  | false =>
      refine ⟨fun m => decide (m = 0), ?_⟩
      simp [MOD, popcount_three, bn]
  | true =>
      refine ⟨fun _ => false, ?_⟩
      simp [MOD, popcount_three, bn]

/-- `MOD 3 1 3` is not a single-input projection. -/
theorem mod313_not_proj (i : Nat) (s : Bool) :
    ∃ x : Nat → Bool, MOD 3 1 3 x ≠ xor (x i) s := by
  cases s with
  | true =>
      refine ⟨fun _ => false, ?_⟩
      simp [MOD, popcount_three, bn]
  | false =>
      by_cases hi : i = 0
      · subst hi
        refine ⟨fun m => decide (m = 1), ?_⟩
        simp [MOD, popcount_three, bn]
      · refine ⟨fun m => decide (m = 0), ?_⟩
        simp [MOD, popcount_three, bn, hi]

/-- `x_j := x_i`, then relabel to three inputs with input zero complemented. -/
def mergeCircuit (i j : Nat) (c : Circuit) : Circuit :=
  negateZero (relabel (mergeMap i j) c)

theorem mergeCircuit_length (i j : Nat) (c : Circuit) :
    (mergeCircuit i j c).length = c.length := by
  simp [mergeCircuit, negateZero]

theorem WFFrom_mergeCircuit (i j : Nat) (c : Circuit) (hwf : WFFrom 0 c) :
    WFFrom 0 (mergeCircuit i j c) :=
  WFFrom_negateZero 0 _ (WFFrom_relabel _ 0 c hwf)

theorem mergeCircuit_computes (i j : Nat) (hi : i < 4) (hj : j < 4)
    (hij : i ≠ j) (c : Circuit)
    (hcomp : ∀ x : Nat → Bool, circuitOutput c x = MOD 3 0 4 x) :
    ∀ x : Nat → Bool, circuitOutput (mergeCircuit i j c) x = MOD 3 1 3 x := by
  intro x
  have h1 :
      circuitOutput (mergeCircuit i j c) x =
        circuitOutput (relabel (mergeMap i j) c) (flipZero x) := by
    unfold circuitOutput mergeCircuit
    rw [runCircuitAux_negateZero]
  rw [h1, circuitOutput_relabel, hcomp]
  exact merged_target i j hi hj hij x

theorem mergeCircuit_get (i j : Nat) (c : Circuit) (q : Nat)
    (hq : q < c.length) (hq' : q < (mergeCircuit i j c).length) :
    (mergeCircuit i j c).get ⟨q, hq'⟩ =
      negGateZero (relabelGate (mergeMap i j) (c.get ⟨q, hq⟩)) := by
  simp [mergeCircuit, negateZero, relabel]

/-- A gate reference is untouched by the substitution. -/
theorem mergeCircuit_reads_gate (i j : Nat) (c : Circuit) {q g : Nat}
    (hq : q < c.length)
    (hq' : q < (mergeCircuit i j c).length)
    (href : (c.getD q GATE_DEFAULT).lhs = Wire.gate g ∨
      (c.getD q GATE_DEFAULT).rhs = Wire.gate g) :
    ((mergeCircuit i j c).get ⟨q, hq'⟩).lhs = Wire.gate g ∨
      ((mergeCircuit i j c).get ⟨q, hq'⟩).rhs = Wire.gate g := by
  rw [mergeCircuit_get i j c q hq hq']
  rw [L4ActualGraphCounts.getD_eq_get_of_lt c q hq GATE_DEFAULT] at href
  rcases href with h | h
  · left
    show relabelWire (mergeMap i j) (c.get ⟨q, hq⟩).lhs = Wire.gate g
    rw [h]
    rfl
  · right
    show relabelWire (mergeMap i j) (c.get ⟨q, hq⟩).rhs = Wire.gate g
    rw [h]
    rfl

/-- The merged `XOR(x_i, x_j)` gate is constant after the substitution. -/
theorem mergeCircuit_xor_const (i j : Nat) (c : Circuit)
    (hwf : WFFrom 0 c) {g : Nat} (hg : g < c.length) {a : Bool}
    (hfn : (c.getD g GATE_DEFAULT).fn = GateFn.xorLike a)
    (hL : (c.getD g GATE_DEFAULT).lhs = Wire.inp i)
    (hR : (c.getD g GATE_DEFAULT).rhs = Wire.inp j) :
    ∃ b : Bool, ∀ x : Nat → Bool,
      (runCircuitAux x [] (mergeCircuit i j c)).getD g false = b := by
  have hg' : g < (mergeCircuit i j c).length := by
    rw [mergeCircuit_length]
    exact hg
  have hget := mergeCircuit_get i j c g hg hg'
  rw [← L4ActualGraphCounts.getD_eq_get_of_lt c g hg GATE_DEFAULT] at hget
  have hmi : mergeMap i j i = 0 := by simp [mergeMap]
  have hmj : mergeMap i j j = 0 := by simp [mergeMap]
  refine ⟨a, fun x => ?_⟩
  rw [runCircuitAux_getD_self x _ (WFFrom_mergeCircuit i j c hwf) g hg', hget]
  show evalGate
      (negFnZero
        (zeroBit (relabelWire (mergeMap i j) (c.getD g GATE_DEFAULT).lhs))
        (zeroBit (relabelWire (mergeMap i j) (c.getD g GATE_DEFAULT).rhs))
        (c.getD g GATE_DEFAULT).fn)
      (getWire x (runCircuitAux x [] (mergeCircuit i j c))
        (relabelWire (mergeMap i j) (c.getD g GATE_DEFAULT).lhs))
      (getWire x (runCircuitAux x [] (mergeCircuit i j c))
        (relabelWire (mergeMap i j) (c.getD g GATE_DEFAULT).rhs)) = a
  rw [hfn, hL, hR]
  simp only [relabelWire, hmi, hmj, zeroBit, negFnZero, evalGate, getWire]
  cases x 0 <;> cases a <;> rfl

/-- Two ordered readers from out-degree two. -/
theorem two_readers_of_gateOutDeg (c : Circuit) (p : Nat)
    (h : 2 ≤ gateOutDeg c p) :
    ∃ q1 q2 : Nat, q1 < c.length ∧ q2 < c.length ∧ q2 < q1 ∧
      refsGateB (c.getD q1 GATE_DEFAULT) p = true ∧
      refsGateB (c.getD q2 GATE_DEFAULT) p = true := by
  have hsorted :
      ((List.range c.length).filter
        (fun q => refsGateB (c.getD q GATE_DEFAULT) p)).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have hlen :
      2 ≤ ((List.range c.length).filter
        (fun q => refsGateB (c.getD q GATE_DEFAULT) p)).length := h
  generalize hm : (List.range c.length).filter
      (fun q => refsGateB (c.getD q GATE_DEFAULT) p) = l at hsorted hlen
  match l, hlen, hsorted with
  | a :: b :: rest, _, hs =>
      have hab : a < b := by
        rw [List.pairwise_cons] at hs
        exact hs.1 b List.mem_cons_self
      have hma : a ∈ (List.range c.length).filter
          (fun q => refsGateB (c.getD q GATE_DEFAULT) p) := by
        rw [hm]; exact List.mem_cons_self
      have hmb : b ∈ (List.range c.length).filter
          (fun q => refsGateB (c.getD q GATE_DEFAULT) p) := by
        rw [hm]; exact List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨ha, haref⟩ := List.mem_filter.mp hma
      obtain ⟨hb, hbref⟩ := List.mem_filter.mp hmb
      exact ⟨b, a, List.mem_range.mp hb, List.mem_range.mp ha, hab,
        hbref, haref⟩

theorem reads_of_refsGateB {gd : GateDef} {p : Nat}
    (h : refsGateB gd p = true) :
    gd.lhs = Wire.gate p ∨ gd.rhs = Wire.gate p := by
  unfold refsGateB at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact h

/-- **A two-input XOR with two readers is impossible** in any well-formed
six-gate circuit for `MOD 3 0 4`: after `x_j := x_i` the gate and both
readers are degenerate, and the remaining three gates would compute
`MOD 3 1 3`, contradicting `L(3,1) = 4`. -/
theorem sixGate_two_input_branching_xor_impossible
    (c : Circuit) (hsix : SixGateCounterexample c)
    {g i j : Nat} (hg : g < c.length) {a : Bool}
    (hfn : (c.getD g GATE_DEFAULT).fn = GateFn.xorLike a)
    (hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (hL : (c.getD g GATE_DEFAULT).lhs = Wire.inp i)
    (hR : (c.getD g GATE_DEFAULT).rhs = Wire.inp j)
    (hdeg : 2 ≤ gateOutDeg c g) :
    False := by
  obtain ⟨hwf, hcomp, hlen⟩ := hsix
  let m := mergeCircuit i j c
  have hwfM : WFFrom 0 m := WFFrom_mergeCircuit i j c hwf
  have hlenM : m.length = c.length := mergeCircuit_length i j c
  have hcompM : ∀ x : Nat → Bool, circuitOutput m x = MOD 3 1 3 x :=
    mergeCircuit_computes i j hi hj hij c hcomp
  obtain ⟨b, hb⟩ := mergeCircuit_xor_const i j c hwf hg hfn hL hR
  obtain ⟨q1, q2, hq1, hq2, h21, hr1, hr2⟩ :=
    two_readers_of_gateOutDeg c g hdeg
  have hq1M : q1 < m.length := by omega
  have hq2M : q2 < m.length := by omega
  have href1 :=
    mergeCircuit_reads_gate i j c hq1 hq1M (reads_of_refsGateB hr1)
  have href2 :=
    mergeCircuit_reads_gate i j c hq2 hq2M (reads_of_refsGateB hr2)
  have hg2 : g < q2 := lt_of_refsGate m hwfM g q2 hq2M href2
  have hdegG : DegenAllX m g := Or.inl ⟨b, hb⟩
  have hdeg1 : DegenAllX m q1 := cascade_degenAllX m hwfM g b hb q1 hq1M href1
  have hdeg2 : DegenAllX m q2 := cascade_degenAllX m hwfM g b hb q2 hq2M href2
  obtain ⟨d, hwfD, hcompD, hlenD⟩ :=
    shorten_three mod313_not_const mod313_not_proj hwfM hcompM
      hg2 h21 hq1M hdegG hdeg2 hdeg1
  have hlow : 4 ≤ d.length := L3StructuralLower.lower_r1_wf hwfD hcompD
  omega

end L4R4TwoInputBranchingXor
