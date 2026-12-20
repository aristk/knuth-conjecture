import KnuthConjecture.Small.L4Structural

set_option autoImplicit false
namespace L4ActualGraphCounts
open L4Structural

def bitNat (b : Bool) : Nat :=
  if b then 1 else 0

theorem getD_eq_get_of_lt
    {α : Type}
    (xs : List α) (k : Nat)
    (hk : k < xs.length)
    (d : α) :
    xs.getD k d = xs.get ⟨k, hk⟩ := by
  induction xs generalizing k with
  | nil =>
      simp at hk
  | cons a rest ih =>
      cases k with
      | zero =>
          rfl
      | succ k =>
          have hk' : k < rest.length :=
            Nat.lt_of_succ_lt_succ hk
          simpa using ih k hk'

theorem filter_length_eq_sum_bitNat
    {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length =
      (xs.map (fun x => bitNat (p x))).sum := by
  induction xs with
  | nil =>
      rfl
  | cons a xs ih =>
      cases h : p a <;>
        simp [bitNat, h, ih] <;> omega

theorem sum_map_add_nat
    {α : Type} (xs : List α)
    (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum =
      (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil =>
      rfl
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      omega

theorem sum_map_zero
    {α : Type} (xs : List α) :
    (xs.map (fun _ => 0)).sum = 0 := by
  induction xs with
  | nil =>
      rfl
  | cons a xs ih =>
      simp [ih]

theorem double_sum_swap
    {α β : Type}
    (xs : List α) (ys : List β)
    (p : α → β → Bool) :
    (xs.map
        (fun x =>
          (ys.map (fun y => bitNat (p x y))).sum)).sum =
      (ys.map
        (fun y =>
          (xs.map (fun x => bitNat (p x y))).sum)).sum := by
  induction xs with
  | nil =>
      change 0 = (ys.map (fun _ => 0)).sum
      rw [sum_map_zero ys]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      symm
      exact
        sum_map_add_nat ys
          (fun y => bitNat (p x y))
          (fun y =>
            (xs.map (fun z => bitNat (p z y))).sum)

theorem sum_filter_count_to_bitNat
    {α β : Type}
    (xs : List α) (ys : List β)
    (p : α → β → Bool) :
    (xs.map
        (fun x =>
          (ys.filter (fun y => p x y)).length)).sum =
      (xs.map
        (fun x =>
          (ys.map (fun y => bitNat (p x y))).sum)).sum := by
  induction xs with
  | nil =>
      rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [filter_length_eq_sum_bitNat ys (fun y => p x y)]
      rw [ih]

theorem sum_filter_count_swap
    {α β : Type}
    (xs : List α) (ys : List β)
    (p : α → β → Bool) :
    (xs.map
        (fun x =>
          (ys.filter (fun y => p x y)).length)).sum =
      (ys.map
        (fun y =>
          (xs.filter (fun x => p x y)).length)).sum := by
  calc
    (xs.map
        (fun x =>
          (ys.filter (fun y => p x y)).length)).sum =
        (xs.map
          (fun x =>
            (ys.map (fun y => bitNat (p x y))).sum)).sum :=
      sum_filter_count_to_bitNat xs ys p
    _ =
        (ys.map
          (fun y =>
            (xs.map (fun x => bitNat (p x y))).sum)).sum :=
      double_sum_swap xs ys p
    _ =
        (ys.map
          (fun y =>
            (xs.filter (fun x => p x y)).length)).sum :=
      (sum_filter_count_to_bitNat
        ys xs (fun y x => p x y)).symm

theorem filter_length_zero_of_forall_false
    {α : Type}
    (xs : List α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = false) :
    (xs.filter p).length = 0 := by
  induction xs with
  | nil =>
      rfl
  | cons a xs ih =>
      have ha : p a = false :=
        h a (by simp)
      have hxs : ∀ x ∈ xs, p x = false := by
        intro x hx
        exact h x (by simp [hx])
      simp [ha, ih hxs]

theorem sum_map_eq_const_mul_length
    {α : Type}
    (xs : List α) (f : α → Nat)
    (k : Nat)
    (h : ∀ x ∈ xs, f x = k) :
    (xs.map f).sum = k * xs.length := by
  induction xs with
  | nil =>
      simp
  | cons a xs ih =>
      have ha : f a = k :=
        h a (by simp)
      have hxs : ∀ x ∈ xs, f x = k := by
        intro x hx
        exact h x (by simp [hx])
      simp [ha, ih hxs, Nat.mul_add]
      omega

def degOneCount (ds : List Nat) : Nat :=
  (ds.filter (fun d => decide (d = 1))).length

def branchCount (ds : List Nat) : Nat :=
  (ds.filter (fun d => decide (2 ≤ d))).length

def excessSum (ds : List Nat) : Nat :=
  (ds.map (fun d => d - 2)).sum

theorem degree_sum_partition
    (ds : List Nat) :
    ds.sum =
      degOneCount ds + 2 * branchCount ds + excessSum ds := by
  induction ds with
  | nil =>
      rfl
  | cons d ds ih =>
      by_cases h0 : d = 0
      · subst d
        simp [degOneCount, branchCount, excessSum, ih]
      · by_cases h1 : d = 1
        · subst d
          simp [degOneCount, branchCount, excessSum, ih]
          omega
        · have h2 : 2 ≤ d := by omega
          simp [degOneCount, branchCount, excessSum,
            h1, h2, ih]
          omega

theorem one_branch_eq_length_of_pos
    (ds : List Nat)
    (hpos : ∀ d ∈ ds, 0 < d) :
    degOneCount ds + branchCount ds = ds.length := by
  induction ds with
  | nil =>
      rfl
  | cons d ds ih =>
      have hdpos : 0 < d :=
        hpos d (by simp)
      have htail : ∀ z ∈ ds, 0 < z := by
        intro z hz
        exact hpos z (by simp [hz])
      by_cases h1 : d = 1
      · subst d
        have htailEq := ih htail
        simp [degOneCount, branchCount] at htailEq ⊢
        omega
      · have h2 : 2 ≤ d := by omega
        have htailEq := ih htail
        simp [degOneCount, branchCount, h1, h2] at htailEq ⊢
        omega

theorem degOneCount_append
    (xs ys : List Nat) :
    degOneCount (xs ++ ys) =
      degOneCount xs + degOneCount ys := by
  simp [degOneCount, List.filter_append]

theorem branchCount_append
    (xs ys : List Nat) :
    branchCount (xs ++ ys) =
      branchCount xs + branchCount ys := by
  simp [branchCount, List.filter_append]

def refsWireB (gd : GateDef) (w : Wire) : Bool :=
  gd.lhs == w || gd.rhs == w

def wireOutDeg (c : Circuit) (w : Wire) : Nat :=
  ((List.range c.length).filter
    (fun q => refsWireB (c.getD q GATE_DEFAULT) w)).length

@[simp] theorem wireOutDeg_inp
    (c : Circuit) (i : Nat) :
    wireOutDeg c (.inp i) = inpOutDeg c i := by rfl

@[simp] theorem wireOutDeg_gate
    (c : Circuit) (p : Nat) :
    wireOutDeg c (.gate p) = gateOutDeg c p := by rfl

def sourceWires (n : Nat) (c : Circuit) : List Wire :=
  (List.range n).map Wire.inp ++
    (List.range c.length).map Wire.gate

def sourceReadCount
    (n : Nat) (c : Circuit) (q : Nat) : Nat :=
  (sourceWires n c).filter
    (fun w => refsWireB (c.getD q GATE_DEFAULT) w)
  |>.length

def inputDegrees (n : Nat) (c : Circuit) : List Nat :=
  (List.range n).map (inpOutDeg c)

def gateDegrees (c : Circuit) : List Nat :=
  (List.range c.length).map (gateOutDeg c)

def activeDegrees (n : Nat) (c : Circuit) : List Nat :=
  inputDegrees n c ++ gateDegrees c

def n1Actual (n : Nat) (c : Circuit) : Nat :=
  degOneCount (activeDegrees n c)

def n2Actual (n : Nat) (c : Circuit) : Nat :=
  branchCount (activeDegrees n c)

def QActual (n : Nat) (c : Circuit) : Nat :=
  excessSum (activeDegrees n c)

def d1N (n : Nat) (c : Circuit) : Nat :=
  ((List.range n).filter
    (fun i => decide (inpOutDeg c i = 1))).length

def isAndGateB (gd : GateDef) : Bool :=
  match gd.fn with
  | .xorLike _ => false
  | .andLike _ _ _ => true

def BAActual (c : Circuit) : Nat :=
  ((List.range c.length).filter
    (fun k =>
      isAndGateB (c.getD k GATE_DEFAULT) &&
        decide (2 ≤ gateOutDeg c k))).length

def qN (n : Nat) (c : Circuit) : Nat :=
  1 + L4Parity.BX c - d1N n c

/--
The local graph normal form needed by the exact G4 edge count.

`two_sources` rules out constants, extra primary inputs and duplicate operands
at the level that matters for the count: each gate has exactly two distinct
sources among the first `n` primary inputs and actual gate outputs.

`inputs_live` and `gates_live` state that every source except the final output
gate has a consumer.
-/
structure GraphReduced (n : Nat) (c : Circuit) : Prop where
  two_sources :
    ∀ q, q < c.length → sourceReadCount n c q = 2
  inputs_live :
    ∀ i, i < n → 0 < inpOutDeg c i
  gates_live :
    ∀ p, p + 1 < c.length → 0 < gateOutDeg c p

theorem source_degree_sum_eq_read_count_sum
    (n : Nat) (c : Circuit) :
    ((sourceWires n c).map (wireOutDeg c)).sum =
      ((List.range c.length).map
        (sourceReadCount n c)).sum := by
  unfold wireOutDeg sourceReadCount
  exact
    sum_filter_count_swap
      (sourceWires n c)
      (List.range c.length)
      (fun w q =>
        refsWireB (c.getD q GATE_DEFAULT) w)

theorem source_degree_sum_eq_active_degree_sum
    (n : Nat) (c : Circuit) :
    ((sourceWires n c).map (wireOutDeg c)).sum =
      (activeDegrees n c).sum := by
  simp [sourceWires, activeDegrees, inputDegrees, gateDegrees,
    Function.comp_def]

theorem read_count_sum_eq_two_mul_length
    (n : Nat) (c : Circuit)
    (hred : GraphReduced n c) :
    ((List.range c.length).map
        (sourceReadCount n c)).sum =
      2 * c.length := by
  have h :=
    sum_map_eq_const_mul_length
      (List.range c.length)
      (sourceReadCount n c)
      2
      (by
        intro q hq
        apply hred.two_sources q
        simpa using hq)
  simpa using h

/--
The real-circuit version of `hedges`.
-/
theorem actual_hedges
    (n : Nat) (c : Circuit)
    (hred : GraphReduced n c) :
    2 * c.length =
      n1Actual n c + 2 * n2Actual n c + QActual n c := by
  have hsum :
      (activeDegrees n c).sum = 2 * c.length := by
    calc
      (activeDegrees n c).sum =
          ((sourceWires n c).map (wireOutDeg c)).sum := by
            symm
            exact source_degree_sum_eq_active_degree_sum n c
      _ =
          ((List.range c.length).map
            (sourceReadCount n c)).sum :=
            source_degree_sum_eq_read_count_sum n c
      _ = 2 * c.length :=
            read_count_sum_eq_two_mul_length n c hred
  have hpart :=
    degree_sum_partition (activeDegrees n c)
  unfold n1Actual n2Actual QActual
  omega

private theorem wireRefOk_ne_gate_last
    (c : Circuit) (q : Nat) (hqC : q < c.length) {w : Wire}
    (hw : wireRefOk q w) (heq : w = Wire.gate (c.length - 1)) : False := by
  rw [heq] at hw
  have hlt : c.length - 1 < q := by simpa [wireRefOk] using hw
  omega

theorem gateOutDeg_last_eq_zero
    (c : Circuit) (hwf : WFFrom 0 c) :
    gateOutDeg c (c.length - 1) = 0 := by
  unfold gateOutDeg
  apply filter_length_zero_of_forall_false
  intro q hq
  have hqC : q < c.length := by
    simpa using hq
  have href :=
    WFFrom_get 0 c hwf q hqC
  have hlne :
      (c.getD q GATE_DEFAULT).lhs ≠
        Wire.gate (c.length - 1) := by
    intro heq
    rw [getD_eq_get_of_lt c q hqC GATE_DEFAULT] at heq
    exact wireRefOk_ne_gate_last c q hqC (by simpa using href.1) heq
  have hrne :
      (c.getD q GATE_DEFAULT).rhs ≠
        Wire.gate (c.length - 1) := by
    intro heq
    rw [getD_eq_get_of_lt c q hqC GATE_DEFAULT] at heq
    exact wireRefOk_ne_gate_last c q hqC (by simpa using href.2) heq
  unfold refsGateB
  cases hleft : (c.getD q GATE_DEFAULT).lhs == Wire.gate (c.length - 1) with
  | false =>
      cases hright : (c.getD q GATE_DEFAULT).rhs == Wire.gate (c.length - 1) with
      | false =>
          rfl
      | true =>
          have heq :
              (c.getD q GATE_DEFAULT).rhs =
                Wire.gate (c.length - 1) := by
            simpa using hright
          exact False.elim (hrne heq)
  | true =>
      have heq :
          (c.getD q GATE_DEFAULT).lhs =
            Wire.gate (c.length - 1) := by
        simpa using hleft
      exact False.elim (hlne heq)

theorem filter_map_length
    {α β : Type}
    (xs : List α) (f : α → β)
    (p : β → Bool) :
    ((xs.map f).filter p).length =
      (xs.filter (fun x => p (f x))).length := by
  induction xs with
  | nil =>
      rfl
  | cons a xs ih =>
      cases h : p (f a) <;>
        simp [h, ih]

theorem d1N_eq_degOne_inputDegrees
    (n : Nat) (c : Circuit) :
    d1N n c = degOneCount (inputDegrees n c) := by
  unfold d1N degOneCount inputDegrees
  symm
  exact
    filter_map_length
      (List.range n)
      (inpOutDeg c)
      (fun d => decide (d = 1))

theorem gate_branch_partition_list
    (c : Circuit) (ks : List Nat) :
    (ks.filter
        (fun k => decide (2 ≤ gateOutDeg c k))).length =
      (ks.filter
        (fun k =>
            L4Parity.isXorGateB (List.getD c k GATE_DEFAULT) &&
            decide (2 ≤ gateOutDeg c k))).length +
      (ks.filter
        (fun k =>
            isAndGateB (List.getD c k GATE_DEFAULT) &&
            decide (2 ≤ gateOutDeg c k))).length := by
  induction ks with
  | nil =>
      rfl
  | cons k ks ih =>
      generalize hgd : List.getD c k GATE_DEFAULT = gd
      cases hfn : gd.fn with
      | xorLike a =>
          have hx :
              L4Parity.isXorGateB (List.getD c k GATE_DEFAULT) = true := by
            rw [hgd]
            simp [L4Parity.isXorGateB, hfn]
          have ha :
              isAndGateB (List.getD c k GATE_DEFAULT) = false := by
            rw [hgd]
            simp [isAndGateB, hfn]
          have hx' :
              L4Parity.isXorGateB ((c[k]?).getD GATE_DEFAULT) = true := by
            simpa [List.getD] using hx
          have ha' :
              isAndGateB ((c[k]?).getD GATE_DEFAULT) = false := by
            simpa [List.getD] using ha
          cases hb : decide (2 ≤ gateOutDeg c k) <;>
            simp [List.getD, hb, hx', ha', ih, Nat.add_comm]
            <;> omega
      | andLike a b cc =>
          have hx :
            L4Parity.isXorGateB (List.getD c k GATE_DEFAULT) = false := by
            rw [hgd]
            simp [L4Parity.isXorGateB, hfn]
          have ha :
            isAndGateB (List.getD c k GATE_DEFAULT) = true := by
            rw [hgd]
            simp [isAndGateB, hfn]
          have hx' :
              L4Parity.isXorGateB ((c[k]?).getD GATE_DEFAULT) = false := by
            simpa [List.getD] using hx
          have ha' :
              isAndGateB ((c[k]?).getD GATE_DEFAULT) = true := by
            simpa [List.getD] using ha
          cases hb : decide (2 ≤ gateOutDeg c k) <;>
            simp [List.getD, hb, hx', ha', ih, Nat.add_comm]
            <;> omega

theorem branch_gate_degrees_eq_BX_add_BA
    (c : Circuit) :
    branchCount (gateDegrees c) =
      L4Parity.BX c + BAActual c := by
  unfold branchCount gateDegrees L4Parity.BX BAActual
  rw [filter_map_length
    (List.range c.length)
    (gateOutDeg c)
    (fun d => decide (2 ≤ d))]
  exact gate_branch_partition_list c (List.range c.length)

theorem input_partition
    (n : Nat) (c : Circuit)
    (hred : GraphReduced n c) :
    degOneCount (inputDegrees n c) +
      branchCount (inputDegrees n c) = n := by
  have hpos :
      ∀ d ∈ inputDegrees n c, 0 < d := by
    intro d hd
    rcases List.mem_map.1 hd with ⟨i, hi, rfl⟩
    apply hred.inputs_live i
    simpa using hi
  have h :=
    one_branch_eq_length_of_pos
      (inputDegrees n c) hpos
  simpa [inputDegrees] using h

/--
The real-circuit version of `hbranch`.
-/
theorem actual_hbranch
    (n : Nat) (c : Circuit)
    (hred : GraphReduced n c) :
    n2Actual n c =
      n - d1N n c + L4Parity.BX c + BAActual c := by
  have hin := input_partition n c hred
  have hd1 := d1N_eq_degOne_inputDegrees n c
  have hgate := branch_gate_degrees_eq_BX_add_BA c
  unfold n2Actual activeDegrees
  rw [branchCount_append]
  omega

theorem circuit_length_pos_of_inputs_live
    (n : Nat) (c : Circuit)
    (hn : 1 ≤ n)
    (hred : GraphReduced n c) :
    0 < c.length := by
  have h0 := hred.inputs_live 0 (by omega)
  have hcne : c.length ≠ 0 := by
    intro hc0
    have hdeg : inpOutDeg c 0 = 0 := by
      simp [inpOutDeg, hc0]
    omega
  omega

theorem gate_prefix_partition
    (c : Circuit)
    (hpos : 0 < c.length)
    (hlive :
      ∀ p, p + 1 < c.length → 0 < gateOutDeg c p)
    (hlast : gateOutDeg c (c.length - 1) = 0) :
    degOneCount (gateDegrees c) +
      branchCount (gateDegrees c) =
        c.length - 1 := by
  let m := c.length - 1
  have hlen : c.length = m + 1 := by
    dsimp [m]
    omega
  have hprefixPos :
      ∀ d ∈ (List.range m).map (gateOutDeg c), 0 < d := by
    intro d hd
    rcases List.mem_map.1 hd with ⟨p, hp, rfl⟩
    apply hlive p
    have hpM : p < m := by
      simpa using hp
    dsimp [m] at hpM
    omega
  have hprefix :=
    one_branch_eq_length_of_pos
      ((List.range m).map (gateOutDeg c))
      hprefixPos
  have hsplit :
      gateDegrees c =
        (List.range m).map (gateOutDeg c) ++
          [gateOutDeg c m] := by
    unfold gateDegrees
    rw [hlen, List.range_succ, List.map_append]
    rfl
  rw [hsplit, degOneCount_append, branchCount_append]
  have hlast' : gateOutDeg c m = 0 := by
    simpa [m] using hlast
  have hzero1 : degOneCount [gateOutDeg c m] = 0 := by
    simp [degOneCount, hlast']
  have hzero2 : branchCount [gateOutDeg c m] = 0 := by
    simp [branchCount, hlast']
  rw [hzero1, hzero2]
  simpa [m] using hprefix

/--
The real-circuit version of `hvertices`.
-/
theorem actual_hvertices
    (n : Nat) (c : Circuit)
    (hn : 1 ≤ n)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced n c) :
    n1Actual n c + n2Actual n c =
      n + c.length - 1 := by
  have hcpos :=
    circuit_length_pos_of_inputs_live n c hn hred
  have hin := input_partition n c hred
  have hlast := gateOutDeg_last_eq_zero c hwf
  have hgate :=
    gate_prefix_partition c hcpos hred.gates_live hlast
  unfold n1Actual n2Actual activeDegrees
  rw [degOneCount_append, branchCount_append]
  omega

theorem d1N_le_n
    (n : Nat) (c : Circuit)
    (hred : GraphReduced n c) :
    d1N n c ≤ n := by
  have hin := input_partition n c hred
  have hd1 := d1N_eq_degOne_inputDegrees n c
  omega

theorem qN_eq_four
    (c : Circuit) :
    qN 4 c = L4Parity.q c := by rfl

/--
All three graph equations are now instantiated by quantities computed from
the actual circuit.
-/
theorem actual_graph_equations
    (n : Nat) (c : Circuit)
    (hn : 1 ≤ n)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced n c) :
    2 * c.length =
        n1Actual n c + 2 * n2Actual n c + QActual n c ∧
    n1Actual n c + n2Actual n c =
        n + c.length - 1 ∧
    n2Actual n c =
        n - d1N n c + L4Parity.BX c + BAActual c := by
  exact
    ⟨actual_hedges n c hred,
      actual_hvertices n c hn hwf hred,
      actual_hbranch n c hred⟩

/--
Direct application of `g4_edge_identity` to a reduced real circuit.

The sole non-graph hypothesis left is `d1N n c ≤ BX c + 1`, i.e. the R1
branching inequality needed to make the natural-subtraction definition of
`q` agree with the integer identity.
-/
theorem actual_g4_edge_identity
    (n : Nat) (c : Circuit)
    (hn : 2 ≤ n)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced n c)
    (hq : d1N n c ≤ L4Parity.BX c + 1) :
    c.length =
      2 * n - 2 + BAActual c + QActual n c + qN n c := by
  rcases actual_graph_equations n c (by omega) hwf hred with
    ⟨hedges, hvertices, hbranch⟩
  exact
    g4_edge_identity
      n c.length
      (n1Actual n c)
      (n2Actual n c)
      (BAActual c)
      (L4Parity.BX c)
      (d1N n c)
      (QActual n c)
      (qN n c)
      hn
      (d1N_le_n n c hred)
      hq
      hedges
      hvertices
      hbranch
      rfl

theorem actual_g4_size_lower_bound
    (n : Nat) (c : Circuit)
    (hn : 2 ≤ n)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced n c)
    (hq : d1N n c ≤ L4Parity.BX c + 1) :
    2 * n - 2 ≤ c.length := by
  have h :=
    actual_g4_edge_identity n c hn hwf hred hq
  omega

theorem actual_g4_size_lower_bound_four
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced 4 c)
    (hq : L4Parity.d1 c ≤ L4Parity.BX c + 1) :
    6 ≤ c.length := by
  have hq' : d1N 4 c ≤ L4Parity.BX c + 1 := by
    simpa [d1N, L4Parity.d1] using hq
  have h :=
    actual_g4_size_lower_bound 4 c (by omega) hwf hred hq'
  omega

end L4ActualGraphCounts
