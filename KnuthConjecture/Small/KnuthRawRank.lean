import KnuthConjecture.Small.KnuthF3

set_option autoImplicit false
namespace KnuthAnchor
open KnuthShift KnuthDeg4

/-- The change of an input operand under the shift `v`; other operands change only through
earlier gates. -/
def inpVal (w : Wire) (v : Nat → Bool) : Bool :=
  match w with
  | .inp i => v i
  | _ => false

theorem xor_shift_cancel (a b dl dr s : Bool) (h : xor dl dr = false) :
    xor (xor (xor a dl) (xor b dr)) s = xor (xor a b) s := by
  revert h
  cases a <;> cases b <;> cases dl <;> cases dr <;> cases s <;> simp

/-- **Invariance under a shift.** If every gate below `B` has input operands unchanged by `v`,
or is an XOR gate whose two input changes cancel, the gates below `B` have the same value at
`x` and `x ⊕ v`. -/
theorem shift_inv {c : Circuit} (hwf : WFFrom 0 c) (v : Nat → Bool) (B : Nat)
    (hg : ∀ t, t < B → t < c.length →
      (inpVal (c.getD t GATE_DEFAULT).lhs v = false ∧
        inpVal (c.getD t GATE_DEFAULT).rhs v = false) ∨
      ((∃ s, (c.getD t GATE_DEFAULT).fn = .xorLike s) ∧
        xor (inpVal (c.getD t GATE_DEFAULT).lhs v) (inpVal (c.getD t GATE_DEFAULT).rhs v) = false))
    (x : Nat → Bool) :
    ∀ t, t < B → t < c.length →
      (runCircuitAux (shiftIn v x) [] c).getD t false = (runCircuitAux x [] c).getD t false := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro htB ht
    rw [val_gate hwf ht (shiftIn v x), val_gate hwf ht x]
    have hok := refOk hwf ht
    have hw : ∀ w : Wire, wireRefOk t w →
        getWire (shiftIn v x) (runCircuitAux (shiftIn v x) [] c) w =
          xor (getWire x (runCircuitAux x [] c) w) (inpVal w v) := by
      intro w hwk
      cases w with
      | inp i => rfl
      | const b =>
          show b = xor b false
          rw [Bool.xor_false]
      | gate k =>
          have hk : k < t := hwk
          show (runCircuitAux (shiftIn v x) [] c).getD k false =
            xor ((runCircuitAux x [] c).getD k false) false
          rw [Bool.xor_false]
          exact ih k hk (by omega) (by omega)
    rw [hw _ hok.1, hw _ hok.2]
    rcases hg t htB ht with ⟨h1, h2⟩ | ⟨⟨s, hs⟩, hx⟩
    · rw [h1, h2, Bool.xor_false, Bool.xor_false]
    · rw [hs]
      exact xor_shift_cancel _ _ _ _ s hx

/-- The input of a wire, as a form. -/
def inpAt (w : Wire) (k : Nat) : Bool :=
  match w with
  | .inp i => decide (k = i)
  | _ => false

/-- The **row** of a gate: the form of its input operands. -/
def row (gd : GateDef) (k : Nat) : Bool := xor (inpAt gd.lhs k) (inpAt gd.rhs k)

end KnuthAnchor
namespace KnuthRawRank
open KnuthAnchor KnuthMenu KnuthShift KnuthCofactorParity
open L4GraphReducedMinimal

def NoInputAND (c : Circuit) : Prop :=
  ∀ t, t < c.length → ∀ a b cc : Bool, (c.getD t GATE_DEFAULT).fn = .andLike a b cc →
    ∀ i, ¬ ((c.getD t GATE_DEFAULT).lhs = .inp i ∨ (c.getD t GATE_DEFAULT).rhs = .inp i)

def RowsOrth (n : Nat) (c : Circuit) (v : Nat → Bool) : Prop :=
  ∀ t, t < c.length → ∀ s, (c.getD t GATE_DEFAULT).fn = .xorLike s →
    dot n (row (c.getD t GATE_DEFAULT)) v = false

def ControlsRows (n : Nat) (c : Circuit) (Ls : List (Nat → Bool)) : Prop :=
  ∀ v : Nat → Bool, (∀ i, n ≤ i → v i = false) →
    (∀ L ∈ Ls, dot n L v = false) → RowsOrth n c v

/-- Pairing a supported shift with a primary wire selects its coordinate. -/
theorem dot_input (n : Nat) (w : Wire) (v : Nat → Bool)
    (hsupp : ∀ i, n ≤ i → v i = false) : dot n (inpAt w) v = inpVal w v := by
  cases w with
  | inp i =>
      by_cases hi : i < n
      · exact dot_single_lt i v n hi
      · change dot n (fun j => decide (j = i)) v = v i
        rw [hsupp i (by omega)]
        exact dot_zero_coeff _ v n (fun j hj => by simp; omega)
  | gate k => exact dot_zero_coeff _ v n (fun _ _ => rfl)
  | const b => exact dot_zero_coeff _ v n (fun _ _ => rfl)

/-- The direct primary part of a gate measures its two primary changes. -/
theorem dot_row (n : Nat) (gd : GateDef) (v : Nat → Bool)
    (hsupp : ∀ i, n ≤ i → v i = false) :
    dot n (row gd) v = xor (inpVal gd.lhs v) (inpVal gd.rhs v) := by
  show dot n (fun k => xor (inpAt gd.lhs k) (inpAt gd.rhs k)) v = _
  rw [dot_xor, dot_input n gd.lhs v hsupp, dot_input n gd.rhs v hsupp]

/-- Under K1, an orthogonal shift leaves every gate below the bound unchanged. -/
theorem rows_inv (n : Nat) (c : Circuit) (hwf : WFFrom 0 c) (hk1 : NoInputAND c)
    (v : Nat → Bool) (hsupp : ∀ i, n ≤ i → v i = false) (B : Nat)
    (horth : ∀ t, t < B → t < c.length → ∀ s, (c.getD t GATE_DEFAULT).fn = .xorLike s →
      dot n (row (c.getD t GATE_DEFAULT)) v = false) (x : Nat → Bool) :
    ∀ t, t < B → t < c.length →
      (runCircuitAux (shiftIn v x) [] c).getD t false = (runCircuitAux x [] c).getD t false := by
  apply shift_inv hwf v B _ x
  intro t htB ht
  cases hf : (c.getD t GATE_DEFAULT).fn with
  | andLike a b cc =>
      left
      have hz : ∀ w, ((c.getD t GATE_DEFAULT).lhs = w ∨
          (c.getD t GATE_DEFAULT).rhs = w) → inpVal w v = false := by
        intro w hw
        cases w with
        | inp i => exact (hk1 t ht a b cc hf i hw).elim
        | gate k => rfl
        | const b => rfl
      exact ⟨hz _ (Or.inl rfl), hz _ (Or.inr rfl)⟩
  | xorLike s =>
      right
      refine ⟨⟨s, rfl⟩, ?_⟩
      rw [← dot_row n _ v hsupp]
      exact horth t htB ht s hf

/-- A shift orthogonal to all physical XOR rows leaves the output unchanged. -/
theorem output_inv (n : Nat) (c : Circuit) (hwf : WFFrom 0 c) (hpos : 0 < c.length)
    (hk1 : NoInputAND c) (v : Nat → Bool) (hsupp : ∀ i, n ≤ i → v i = false)
    (horth : RowsOrth n c v) (x : Nat → Bool) :
    circuitOutput c (shiftIn v x) = circuitOutput c x := by
  rw [output_eq_getD_last c _ hpos, output_eq_getD_last c x hpos]
  exact rows_inv n c hwf hk1 v hsupp c.length
    (fun t _ ht s hs => horth t ht s hs) x _ (by omega) (by omega)

/-- A null shift of all physical rows is zero or all ones. -/
theorem rows_null (n r : Nat) (hn : 3 ≤ n) (hcrit : (n + r) % 3 = 0)
    (c : Circuit) (hwf : WFFrom 0 c) (hpos : 0 < c.length)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x) (hk1 : NoInputAND c)
    (v : Nat → Bool) (hsupp : ∀ i, n ≤ i → v i = false) (horth : RowsOrth n c v) :
    (∀ i, i < n → v i = false) ∨ (∀ i, i < n → v i = true) := by
  apply KnuthCriticalShift.shift_class n r hn hcrit v false
  intro x
  rw [Bool.xor_false, ← shiftIn_eq_flipBelow n v x hsupp, ← hcomp, ← hcomp]
  exact output_inv n c hwf hpos hk1 v hsupp horth x

/-- Fewer than n controlling forms all vanish on the all-ones direction. -/
theorem forms_ones (n r : Nat) (hn : 3 ≤ n) (hcrit : (n + r) % 3 = 0)
    (c : Circuit) (hwf : WFFrom 0 c) (hpos : 0 < c.length)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x) (hk1 : NoInputAND c)
    (Ls : List (Nat → Bool)) (hlen : Ls.length < n) (hcover : ControlsRows n c Ls) :
    ∀ L ∈ Ls, dot n L (fun i => decide (i < n)) = false := by
  obtain ⟨v, hsupp, ⟨i, hi, hvi⟩, horth⟩ := exists_orth n Ls hlen
  rcases rows_null n r hn hcrit c hwf hpos hcomp hk1 v hsupp (hcover v hsupp horth) with hz | ho
  · rw [hz i hi] at hvi
    cases hvi
  · intro L hL
    rw [← dot_congr L v (fun i => decide (i < n)) n
      (fun j hj => by simp only [ho j hj, decide_eq_true hj])]
    exact horth L hL

/-- An odd physical XOR row requires at least n controlling forms. -/
theorem forms_length_of_odd_row (n r : Nat) (hn : 3 ≤ n) (hcrit : (n + r) % 3 = 0)
    (c : Circuit) (hwf : WFFrom 0 c) (hpos : 0 < c.length)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x) (hk1 : NoInputAND c)
    (Ls : List (Nat → Bool)) (hcover : ControlsRows n c Ls)
    (k : Nat) (hk : k < c.length) (s : Bool) (hfn : (c.getD k GATE_DEFAULT).fn = .xorLike s)
    (hodd : dot n (row (c.getD k GATE_DEFAULT)) (fun i => decide (i < n)) = true) :
    n ≤ Ls.length := by
  apply Classical.byContradiction
  intro hlt
  have heven := forms_ones n r hn hcrit c hwf hpos hcomp hk1 Ls (by omega) hcover
  have hz := hcover (fun i => decide (i < n)) (by intro i hi; simp; omega) heven k hk s hfn
  rw [hodd] at hz
  cases hz

end KnuthRawRank
namespace KnuthCritGeneral.CritAt
variable {m s : Nat} {D : Circuit}

/-- The certified general K1 package supplies the no-primary-AND hypothesis. -/
theorem noInputAND (h : CritAt m s D) : KnuthRawRank.NoInputAND D := by
  intro t ht a b cc hfn i hw
  exact h.K1 t ht a b cc hfn i hw

/-- The physical row kernel classification for every critical optimum. -/
theorem raw_rows_null (h : CritAt m s D) (v : Nat → Bool)
    (hsupp : ∀ i, m + 1 ≤ i → v i = false) (horth : KnuthRawRank.RowsOrth (m + 1) D v) :
    (∀ i, i < m + 1 → v i = false) ∨ (∀ i, i < m + 1 → v i = true) :=
  KnuthRawRank.rows_null (m + 1) s (by have := h.hm; omega) h.hδ
    D h.minimal.wf h.pos h.minimal.computes h.noInputAND v hsupp horth

end KnuthCritGeneral.CritAt
