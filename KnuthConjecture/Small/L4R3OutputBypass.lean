import KnuthConjecture.Small.L4R3ReplaceGateAt

set_option autoImplicit false
namespace L4R3OutputBypass
open L4R3ReplaceGateAt

def flipGateFn : GateFn → GateFn
  | .xorLike a => .xorLike (!a)
  | .andLike a b c => .andLike a b (!c)

def flipGateDef (gd : GateDef) : GateDef :=
  { gd with fn := flipGateFn gd.fn }

def flipLastGate : Circuit → Circuit
  | [] => []
  | gd :: rest =>
      match rest with
      | [] => [flipGateDef gd]
      | _ :: _ => gd :: flipLastGate rest

def prefixThrough (c : Circuit) (k : Nat) : Circuit :=
  c.take (k + 1)

def truncBiasGate (c : Circuit) (k : Nat) (bias : Bool) : Circuit :=
  if bias then
    flipLastGate (prefixThrough c k)
  else
    prefixThrough c k

theorem evalGate_flipGateFn
    (fn : GateFn) (x y : Bool) :
    evalGate (flipGateFn fn) x y =
      !evalGate fn x y := by
  cases fn with
  | xorLike a =>
      cases a <;> cases x <;> cases y <;> rfl
  | andLike a b c =>
      cases a <;> cases b <;> cases c <;>
        cases x <;> cases y <;> rfl

theorem flipLastGate_length
    (c : Circuit) :
    (flipLastGate c).length = c.length := by
  induction c with
  | nil =>
      rfl
  | cons gd rest ih =>
      cases rest with
      | nil =>
          rfl
      | cons gd2 rest2 =>
          have heq :
              flipLastGate (gd :: gd2 :: rest2) =
                gd :: flipLastGate (gd2 :: rest2) := rfl
          rw [heq, List.length_cons, List.length_cons, ih]

theorem WFFrom_flipLastGate
    (off : Nat) (c : Circuit)
    (hwf : WFFrom off c) :
    WFFrom off (flipLastGate c) := by
  induction c generalizing off with
  | nil =>
      trivial
  | cons gd rest ih =>
      rcases hwf with ⟨hl, hr, hrest⟩
      cases rest with
      | nil =>
          exact ⟨hl, hr, hrest⟩
      | cons gd2 rest2 =>
          exact
            ⟨hl, hr,
              ih (off := off + 1) hrest⟩

theorem runCircuitAux_length_local
    (x : Nat → Bool) (prior : List Bool)
    (c : Circuit) :
    (runCircuitAux x prior c).length = c.length := by
  induction c generalizing prior with
  | nil =>
      rfl
  | cons gd rest ih =>
      simp [runCircuitAux, ih]

theorem runCircuitAux_take
    (x : Nat → Bool) (prior : List Bool)
    (c : Circuit) (n : Nat) :
    runCircuitAux x prior (c.take n) =
      (runCircuitAux x prior c).take n := by
  induction n generalizing prior c with
  | zero =>
      simp [runCircuitAux]
  | succ n ih =>
      cases c with
      | nil =>
          simp [runCircuitAux]
      | cons gd rest =>
          let v :=
            evalGate gd.fn
              (getWire x prior gd.lhs)
              (getWire x prior gd.rhs)
          have h :=
            ih (prior := prior ++ [v]) (c := rest)
          simpa [runCircuitAux, v] using
            congrArg (fun ys => v :: ys) h

theorem getLastD_take_succ_eq_getD
    {α : Type} (xs : List α) (d : α)
    (k : Nat) (hk : k < xs.length) :
    (xs.take (k + 1)).getLastD d =
      xs.getD k d := by
  induction xs generalizing k with
  | nil =>
      simp at hk
  | cons a xs ih =>
      cases k with
      | zero =>
          rfl
      | succ k =>
          have hk' : k < xs.length :=
            Nat.lt_of_succ_lt_succ hk
          have hne :
              (xs.take (k + 1)) ≠ [] := by
            intro h
            have hlen :
                (xs.take (k + 1)).length = k + 1 := by
              rw [List.length_take]
              omega
            rw [h] at hlen
            simp at hlen
          have hcons_eq :
              (a :: xs).take (k + 2) =
                a :: xs.take (k + 1) := rfl
          rw [hcons_eq]
          have hgetLastD_cons :
              (a :: xs.take (k + 1)).getLastD d =
                (xs.take (k + 1)).getLastD d := by
            cases hxs : xs.take (k + 1) with
            | nil => exact absurd hxs hne
            | cons b bs => rfl
          rw [hgetLastD_cons]
          exact ih k hk'

theorem WFFrom_take_local
    (off : Nat) (c : Circuit)
    (hwf : WFFrom off c)
    (n : Nat) :
    WFFrom off (c.take n) := by
  induction n generalizing off c with
  | zero =>
      trivial
  | succ n ih =>
      cases c with
      | nil =>
          trivial
      | cons gd rest =>
          rcases hwf with ⟨hl, hr, hrest⟩
          exact
            ⟨hl, hr,
              ih (off := off + 1)
                (c := rest) hrest⟩

theorem prefixThrough_length
    (c : Circuit) {k : Nat}
    (hk : k < c.length) :
    (prefixThrough c k).length = k + 1 := by
  unfold prefixThrough
  rw [List.length_take]
  omega

theorem WFFrom_prefixThrough
    (c : Circuit) (hwf : WFFrom 0 c)
    (k : Nat) :
    WFFrom 0 (prefixThrough c k) := by
  exact WFFrom_take_local 0 c hwf (k + 1)

theorem circuitOutput_prefixThrough_eq_gate
    (c : Circuit) (x : Nat → Bool)
    {k : Nat} (hk : k < c.length) :
    circuitOutput (prefixThrough c k) x =
      computedWireFrom x [] c (.gate k) := by
  unfold circuitOutput prefixThrough computedWireFrom
  rw [runCircuitAux_take]
  have hrun :
      k < (runCircuitAux x [] c).length := by
    rw [runCircuitAux_length_local]
    exact hk
  have hglast :=
    getLastD_take_succ_eq_getD
      (runCircuitAux x [] c) false k hrun
  have hgw :
      getWire x ([] ++ runCircuitAux x [] c) (Wire.gate k) =
        (runCircuitAux x [] c).getD k false := by
    simp [getWire]
  rw [hgw]
  exact hglast

private theorem getLastD_cons_runCircuitAux
    (x : Nat → Bool) (v : Bool) (prior : List Bool) (l : Circuit)
    (hlen : 0 < l.length) :
    (v :: runCircuitAux x prior l).getLastD false =
      (runCircuitAux x prior l).getLastD false := by
  cases hys : runCircuitAux x prior l with
  | nil =>
      exfalso
      have hlen' : (runCircuitAux x prior l).length = l.length :=
        runCircuitAux_length_local x prior l
      rw [hys] at hlen'
      simp at hlen'
      omega
  | cons b bs => rfl

theorem runCircuitAux_flipLastGate_getLastD
    (x : Nat → Bool) :
    ∀ (prior : List Bool) (c : Circuit),
      0 < c.length →
      (runCircuitAux x prior (flipLastGate c)).getLastD false =
        !(runCircuitAux x prior c).getLastD false := by
  intro prior c
  induction c generalizing prior with
  | nil =>
      intro h
      simp at h
  | cons gd rest ih =>
      intro hpos
      cases rest with
      | nil =>
          simp [flipLastGate, flipGateDef, runCircuitAux,
            evalGate_flipGateFn]
      | cons gd2 rest2 =>
          let v :=
            evalGate gd.fn
              (getWire x prior gd.lhs)
              (getWire x prior gd.rhs)
          have htail :
              (runCircuitAux x (prior ++ [v])
                  (flipLastGate (gd2 :: rest2))).getLastD false =
                !(runCircuitAux x (prior ++ [v])
                  (gd2 :: rest2)).getLastD false :=
            ih (prior := prior ++ [v]) (by simp)
          have hflip_eq :
              flipLastGate (gd :: gd2 :: rest2) =
                gd :: flipLastGate (gd2 :: rest2) := rfl
          have hrun_lhs :
              runCircuitAux x prior (flipLastGate (gd :: gd2 :: rest2)) =
                v :: runCircuitAux x (prior ++ [v])
                  (flipLastGate (gd2 :: rest2)) := by
            rw [hflip_eq]; rfl
          have hrun_rhs :
              runCircuitAux x prior (gd :: gd2 :: rest2) =
                v :: runCircuitAux x (prior ++ [v]) (gd2 :: rest2) := rfl
          rw [hrun_lhs, hrun_rhs]
          have hgetLastD_lhs :
              (v :: runCircuitAux x (prior ++ [v])
                (flipLastGate (gd2 :: rest2))).getLastD false =
                (runCircuitAux x (prior ++ [v])
                  (flipLastGate (gd2 :: rest2))).getLastD false :=
            getLastD_cons_runCircuitAux x v (prior ++ [v])
              (flipLastGate (gd2 :: rest2))
              (by simp [flipLastGate_length])
          have hgetLastD_rhs :
              (v :: runCircuitAux x (prior ++ [v]) (gd2 :: rest2)).getLastD false =
                (runCircuitAux x (prior ++ [v]) (gd2 :: rest2)).getLastD false :=
            getLastD_cons_runCircuitAux x v (prior ++ [v])
              (gd2 :: rest2) (by simp)
          rw [hgetLastD_lhs, hgetLastD_rhs]
          exact htail

theorem circuitOutput_flipLastGate
    (c : Circuit) (x : Nat → Bool)
    (hpos : 0 < c.length) :
    circuitOutput (flipLastGate c) x =
      !circuitOutput c x := by
  unfold circuitOutput
  exact
    runCircuitAux_flipLastGate_getLastD
      x [] c hpos

theorem truncBiasGate_length
    (c : Circuit) {k : Nat}
    (hk : k < c.length)
    (bias : Bool) :
    (truncBiasGate c k bias).length = k + 1 := by
  cases bias <;>
    simp [truncBiasGate, prefixThrough_length c hk,
      flipLastGate_length]

theorem WFFrom_truncBiasGate
    (c : Circuit) (hwf : WFFrom 0 c)
    (k : Nat) (bias : Bool) :
    WFFrom 0 (truncBiasGate c k bias) := by
  cases bias <;>
    simp [truncBiasGate, WFFrom_prefixThrough c hwf,
      WFFrom_flipLastGate]

theorem circuitOutput_truncBiasGate
    (c : Circuit) (x : Nat → Bool)
    {k : Nat} (hk : k < c.length)
    (bias : Bool) :
    circuitOutput (truncBiasGate c k bias) x =
      xor (computedWireFrom x [] c (.gate k)) bias := by
  cases bias with
  | false =>
      simpa [truncBiasGate] using
        circuitOutput_prefixThrough_eq_gate c x hk
  | true =>
      have hlen :
          0 < (prefixThrough c k).length := by
        rw [prefixThrough_length c hk]
        omega
      rw [show truncBiasGate c k true =
        flipLastGate (prefixThrough c k) by rfl]
      rw [circuitOutput_flipLastGate
        (prefixThrough c k) x hlen]
      rw [circuitOutput_prefixThrough_eq_gate c x hk]
      cases computedWireFrom x [] c (.gate k) <;> rfl

/--
A degenerate output whose surviving wire is an earlier gate can be bypassed
without adding a bias gate.  The circuit is truncated through the surviving
gate, and the gate's own output polarity is flipped when needed.
-/
theorem delete_degenerate_output_gate
    (c : Circuit)
    (hwf : WFFrom 0 c)
    {k : Nat}
    (hk : k < c.length)
    (hproper : k + 1 < c.length)
    (bias : Bool)
    (hout :
      ∀ x : Nat → Bool,
        circuitOutput c x =
          xor (computedWireFrom x [] c (.gate k)) bias) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x = circuitOutput c x) ∧
      d.length + 1 ≤ c.length := by
  refine
    ⟨truncBiasGate c k bias,
      WFFrom_truncBiasGate c hwf k bias,
      ?_, ?_⟩
  · intro x
    rw [circuitOutput_truncBiasGate c x hk bias]
    exact (hout x).symm
  · rw [truncBiasGate_length c hk bias]
    omega

end L4R3OutputBypass
