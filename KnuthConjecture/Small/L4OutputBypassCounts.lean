import KnuthConjecture.Small.L4R3Eliminate2Counts

set_option autoImplicit false
namespace L4OutputBypassCounts
open L4R3OutputBypass
open L4R3ReplaceGateAt

/-- Flipping the output polarity of a gate never changes its weight. -/
theorem weight_flipGateFn
    (fn : GateFn) :
    weight (flipGateFn fn) = weight fn := by
  cases fn <;> rfl

/-- Flipping only the last gate preserves the weighted measure. -/
theorem mu_flipLastGate
    (c : Circuit) :
    mu (flipLastGate c) = mu c := by
  induction c with
  | nil =>
      rfl
  | cons gd rest ih =>
      cases rest with
      | nil =>
          simp [flipLastGate, flipGateDef, mu_cons,
            weight_flipGateFn]
      | cons gd2 rest2 =>
          have hshape :
              flipLastGate (gd :: gd2 :: rest2) =
                gd :: flipLastGate (gd2 :: rest2) := rfl
          rw [hshape, mu_cons, mu_cons, ih]

/-- The optional output flip in `truncBiasGate` does not affect `mu`. -/
theorem mu_truncBiasGate_eq_prefix
    (c : Circuit) (k : Nat) (bias : Bool) :
    mu (truncBiasGate c k bias) =
      mu (prefixThrough c k) := by
  cases bias with
  | false =>
      rfl
  | true =>
      exact mu_flipLastGate (prefixThrough c k)

/--
Deleting the last list element is the same as taking the prefix before it.
This local list lemma lets us reuse the already-proved `mu_removeAt`.
-/
theorem removeAt_last_eq_take
    {α : Type} (xs : List α) (q : Nat)
    (hq : q + 1 = xs.length) :
    removeAt q xs = xs.take q := by
  induction xs generalizing q with
  | nil =>
      simp at hq
  | cons a xs ih =>
      cases q with
      | zero =>
          cases xs with
          | nil =>
              rfl
          | cons b rest =>
              simp at hq
      | succ q =>
          have htail : q + 1 = xs.length := by
            simp at hq
            omega
          change
            a :: removeAt q xs =
              a :: xs.take q
          rw [ih q htail]

/--
If `k` is immediately before the output position, `prefixThrough c k`
is exactly the circuit obtained by deleting the old output gate.
-/
theorem prefixThrough_eq_removeAt_next
    (c : Circuit) (k : Nat)
    (hnext : k + 2 = c.length) :
    prefixThrough c k =
      removeAt (k + 1) c := by
  unfold prefixThrough
  have hlast :
      (k + 1) + 1 = c.length := by omega
  exact
    (removeAt_last_eq_take c (k + 1) hlast).symm

/--
A prefix strictly before the last gate is unchanged by `flipLastGate`.
-/
theorem take_flipLastGate_of_lt_length
    (c : Circuit) (n : Nat)
    (hn : n < c.length) :
    (flipLastGate c).take n = c.take n := by
  induction c generalizing n with
  | nil =>
      simp at hn
  | cons gd rest ih =>
      cases rest with
      | nil =>
          have hn0 : n = 0 := by
            simp at hn
            omega
          subst n
          rfl
      | cons gd2 rest2 =>
          cases n with
          | zero =>
              rfl
          | succ n =>
              have hnTail :
                  n < (gd2 :: rest2).length := by
                simp at hn ⊢
                omega
              change
                gd ::
                    (flipLastGate
                      (gd2 :: rest2)).take n =
                  gd :: (gd2 :: rest2).take n
              exact
                congrArg (List.cons gd)
                  (ih n hnTail)

/--
Everything strictly before the surviving gate `k` has exactly the same
circuit prefix after `truncBiasGate`.
-/
theorem take_truncBiasGate_of_lt
    (c : Circuit) (k : Nat) (bias : Bool)
    (p : Nat)
    (hp : p < k)
    (hk : k < c.length) :
    (truncBiasGate c k bias).take (p + 1) =
      c.take (p + 1) := by
  cases bias with
  | false =>
      simp only [truncBiasGate, prefixThrough,
        Bool.false_eq_true, ↓reduceIte]
      rw [List.take_take]
      have hmin :
          min (p + 1) (k + 1) = p + 1 :=
        Nat.min_eq_left (by omega)
      rw [hmin]
  | true =>
      have hprefixLen :
          (p + 1) <
            (prefixThrough c k).length := by
        rw [prefixThrough_length c hk]
        omega
      change
        (flipLastGate
          (prefixThrough c k)).take (p + 1) =
          c.take (p + 1)
      rw [take_flipLastGate_of_lt_length
            (prefixThrough c k) (p + 1)
            hprefixLen]
      unfold prefixThrough
      rw [List.take_take]
      have hmin :
          min (p + 1) (k + 1) = p + 1 :=
        Nat.min_eq_left (by omega)
      rw [hmin]

/--
If two lists have the same prefix through position `p`, their `getD p`
values agree.
-/
theorem getD_eq_of_take_succ_eq
    {α : Type}
    (xs ys : List α) (d : α) (p : Nat)
    (h :
      xs.take (p + 1) =
        ys.take (p + 1)) :
    xs.getD p d = ys.getD p d := by
  induction p generalizing xs ys with
  | zero =>
      cases xs with
      | nil =>
          cases ys <;> simp_all [List.getD]
      | cons x xs =>
          cases ys with
          | nil =>
              simp_all
          | cons y ys =>
              simp_all [List.getD]
  | succ p ih =>
      cases xs with
      | nil =>
          cases ys <;> simp_all [List.getD]
      | cons x xs =>
          cases ys with
          | nil =>
              simp_all [List.getD]
          | cons y ys =>
              have htail :
                  xs.take (p + 1) =
                    ys.take (p + 1) := by
                injection h
              simpa only [List.getD_cons_succ]
                using ih xs ys htail

/--
Values of gates strictly before the surviving gate are unchanged by the
output bypass/truncation.
-/
theorem runCircuitAux_getD_truncBiasGate_of_lt
    (c : Circuit) (k : Nat) (bias : Bool)
    (p : Nat)
    (hp : p < k)
    (hk : k < c.length)
    (x : Nat → Bool) :
    (runCircuitAux x []
        (truncBiasGate c k bias)).getD p false =
      (runCircuitAux x [] c).getD p false := by
  have hcPrefix :=
    take_truncBiasGate_of_lt
      c k bias p hp hk
  have hrunPrefix :
      (runCircuitAux x []
          (truncBiasGate c k bias)).take (p + 1) =
        (runCircuitAux x [] c).take (p + 1) := by
    calc
      (runCircuitAux x []
          (truncBiasGate c k bias)).take (p + 1) =
          runCircuitAux x []
            ((truncBiasGate c k bias).take
              (p + 1)) :=
        (runCircuitAux_take
          x [] (truncBiasGate c k bias)
          (p + 1)).symm
      _ =
          runCircuitAux x []
            (c.take (p + 1)) := by
        rw [hcPrefix]
      _ =
          (runCircuitAux x [] c).take
            (p + 1) :=
        runCircuitAux_take x [] c (p + 1)
  exact
    getD_eq_of_take_succ_eq
      (runCircuitAux x []
        (truncBiasGate c k bias))
      (runCircuitAux x [] c)
      false p hrunPrefix

/--
Any wire whose gate dependency lies at or before `p < k` has the same
value before and after the bypass.
-/
theorem getWire_truncBiasGate_of_le
    (c : Circuit) (k : Nat) (bias : Bool)
    (p : Nat)
    (hp : p < k)
    (hk : k < c.length)
    (z : Wire)
    (hz : ∀ j, z = Wire.gate j → j ≤ p)
    (x : Nat → Bool) :
    getWire x
        (runCircuitAux x []
          (truncBiasGate c k bias)) z =
      getWire x (runCircuitAux x [] c) z := by
  cases z with
  | inp i =>
      rfl
  | const b =>
      rfl
  | gate j =>
      have hjp : j ≤ p :=
        hz j rfl
      simp only [getWire]
      exact
        runCircuitAux_getD_truncBiasGate_of_lt
          c k bias j (by omega) hk x

/--
A `DegenAllX` fact strictly before the surviving gate is preserved by
the output bypass, even when the new last gate is polarity-flipped.
-/
theorem DegenAllX_truncBiasGate_of_lt
    (c : Circuit) (k : Nat) (bias : Bool)
    (p : Nat)
    (hp : p < k)
    (hk : k < c.length)
    (hdeg : DegenAllX c p) :
    DegenAllX (truncBiasGate c k bias) p := by
  rcases hdeg with
    ⟨b, hb⟩ |
    ⟨z, s, hz, hzne, hval⟩
  · exact
      Or.inl
        ⟨b, fun x => by
          rw [
            runCircuitAux_getD_truncBiasGate_of_lt
              c k bias p hp hk x]
          exact hb x⟩
  · refine
      Or.inr
        ⟨z, s, hz, hzne, ?_⟩
    intro x
    calc
      (runCircuitAux x []
          (truncBiasGate c k bias)).getD p false =
          (runCircuitAux x [] c).getD p false :=
        runCircuitAux_getD_truncBiasGate_of_lt
          c k bias p hp hk x
      _ =
          xor
            (getWire x
              (runCircuitAux x [] c) z) s :=
        hval x
      _ =
          xor
            (getWire x
              (runCircuitAux x []
                (truncBiasGate c k bias)) z) s := by
        rw [
          getWire_truncBiasGate_of_le
            c k bias p hp hk z hz x]

end L4OutputBypassCounts
