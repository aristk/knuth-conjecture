import KnuthConjecture.Small.L4R4ConeANDResidualClosed

set_option autoImplicit false
namespace CircuitAffine
open L4R4ConeANDResidualClosed
open R1Star
open L4R3ReplaceGateAt

/-- Pointwise xor of two assignments. -/
def vxor (u v : Nat → Bool) : Nat → Bool := fun k => xor (u k) (v k)

/-- The all-false assignment. -/
def zeroPt : Nat → Bool := fun _ => false

/-- Affine over GF(2). -/
def Aff (g : (Nat → Bool) → Bool) : Prop :=
  ∀ u v w : Nat → Bool,
    g (vxor (vxor u v) w) = xor (xor (g u) (g v)) (g w)

theorem vxor_zero (v : Nat → Bool) : vxor v zeroPt = v := by
  funext k
  simp [vxor, zeroPt]

theorem vxor_assoc (u v w : Nat → Bool) :
    vxor (vxor u v) w = vxor u (vxor v w) := by
  funext k
  simp [vxor]

theorem aff_const (b : Bool) : Aff (fun _ => b) := by
  intro u v w
  cases b <;> rfl

theorem aff_coord (k : Nat) : Aff (fun x => x k) := by
  intro u v w
  rfl

theorem aff_xor {g h : (Nat → Bool) → Bool} (hg : Aff g) (hh : Aff h) :
    Aff (fun x => xor (g x) (h x)) := by
  intro u v w
  simp only
  rw [hg, hh]
  cases g u <;> cases g v <;> cases g w <;> cases h u <;> cases h v <;>
    cases h w <;> rfl

theorem aff_xor_const {g : (Nat → Bool) → Bool} (hg : Aff g) (b : Bool) :
    Aff (fun x => xor (g x) b) :=
  aff_xor hg (aff_const b)

theorem aff_congr {g h : (Nat → Bool) → Bool} (hh : Aff h)
    (heq : ∀ x, g x = h x) : Aff g := by
  intro u v w
  rw [heq, heq, heq, heq]
  exact hh u v w

/-- The derivative of an affine function is constant. -/
theorem aff_deriv {g : (Nat → Bool) → Bool} (hg : Aff g) (v d : Nat → Bool) :
    g (vxor v d) = xor (g v) (xor (g d) (g zeroPt)) := by
  have h := hg v d zeroPt
  rw [vxor_zero] at h
  rw [h]
  cases g v <;> cases g d <;> cases g zeroPt <;> rfl

/-- Three points of `P` whose sum is in `P` and on which `g` has a nonzero
second difference. -/
def NonAffOn (P : (Nat → Bool) → Prop) (g : (Nat → Bool) → Bool) : Prop :=
  ∃ v0 v1 v2 : Nat → Bool,
    P v0 ∧ P v1 ∧ P v2 ∧ P (vxor (vxor v0 v1) v2) ∧
    xor (xor (g v0) (g v1)) (xor (g v2) (g (vxor (vxor v0 v1) v2))) = true

theorem not_nonAffOn_of_affine_on
    {P : (Nat → Bool) → Prop} {g ℓ : (Nat → Bool) → Bool}
    (hℓ : Aff ℓ) (κ : Bool) (h : ∀ v, P v → g v = xor (ℓ v) κ) :
    ¬ NonAffOn P g := by
  rintro ⟨v0, v1, v2, h0, h1, h2, h3, hsum⟩
  rw [h v0 h0, h v1 h1, h v2 h2, h _ h3, hℓ v0 v1 v2] at hsum
  revert hsum
  cases ℓ v0 <;> cases ℓ v1 <;> cases ℓ v2 <;> cases κ <;> simp

/-- The value of an `andLike` gate whose left input is the constant `κ`. -/
theorem evalGate_andLike_left_const (a b cc κ u : Bool) :
    evalGate (.andLike a b cc) κ u =
      if xor κ a then xor (xor u b) cc else cc := by
  cases κ <;> cases a <;> cases b <;> cases cc <;> cases u <;> rfl

theorem evalGate_andLike_right_const (a b cc κ u : Bool) :
    evalGate (.andLike a b cc) u κ =
      if xor κ b then xor (xor u a) cc else cc := by
  cases κ <;> cases a <;> cases b <;> cases cc <;> cases u <;> rfl

/-- `g = ℓ ⊕ AND(U₁, U₂)` with `U₁` constant on `P` is affine on `P`. -/
theorem not_nonAffOn_left_const
    {P : (Nat → Bool) → Prop} {g ℓ U1 U2 : (Nat → Bool) → Bool}
    {a b cc : Bool} (hℓ : Aff ℓ) (h2 : Aff U2)
    (hg : ∀ v, P v → g v = xor (ℓ v) (evalGate (.andLike a b cc) (U1 v) (U2 v)))
    (κ : Bool) (hκ : ∀ v, P v → U1 v = κ) :
    ¬ NonAffOn P g := by
  cases hk : xor κ a with
  | true =>
      apply not_nonAffOn_of_affine_on (aff_xor hℓ h2) (xor b cc)
      intro v hv
      rw [hg v hv, hκ v hv, evalGate_andLike_left_const, hk]
      simp only [ite_true]
      cases ℓ v <;> cases U2 v <;> cases b <;> cases cc <;> rfl
  | false =>
      apply not_nonAffOn_of_affine_on hℓ cc
      intro v hv
      rw [hg v hv, hκ v hv, evalGate_andLike_left_const, hk]
      rfl

theorem not_nonAffOn_right_const
    {P : (Nat → Bool) → Prop} {g ℓ U1 U2 : (Nat → Bool) → Bool}
    {a b cc : Bool} (hℓ : Aff ℓ) (h1 : Aff U1)
    (hg : ∀ v, P v → g v = xor (ℓ v) (evalGate (.andLike a b cc) (U1 v) (U2 v)))
    (κ : Bool) (hκ : ∀ v, P v → U2 v = κ) :
    ¬ NonAffOn P g := by
  cases hk : xor κ b with
  | true =>
      apply not_nonAffOn_of_affine_on (aff_xor hℓ h1) (xor a cc)
      intro v hv
      rw [hg v hv, hκ v hv, evalGate_andLike_right_const, hk]
      simp only [ite_true]
      cases ℓ v <;> cases U1 v <;> cases a <;> cases cc <;> rfl
  | false =>
      apply not_nonAffOn_of_affine_on hℓ cc
      intro v hv
      rw [hg v hv, hκ v hv, evalGate_andLike_right_const, hk]
      rfl

/-- `g = ℓ ⊕ AND(U₁, U₂)` with `U₁ ⊕ U₂` constant on `P` is affine on `P`:
the product of two literals of one affine function is affine. -/
theorem not_nonAffOn_sum_const
    {P : (Nat → Bool) → Prop} {g ℓ U1 U2 : (Nat → Bool) → Bool}
    {a b cc : Bool} (hℓ : Aff ℓ) (h1 : Aff U1)
    (hg : ∀ v, P v → g v = xor (ℓ v) (evalGate (.andLike a b cc) (U1 v) (U2 v)))
    (κ : Bool) (hκ : ∀ v, P v → xor (U1 v) (U2 v) = κ) :
    ¬ NonAffOn P g := by
  have hU2 : ∀ v, P v → U2 v = xor (U1 v) κ := by
    intro v hv
    have h := hκ v hv
    revert h
    cases U1 v <;> cases U2 v <;> cases κ <;> simp
  cases hk : xor (xor κ a) b with
  | false =>
      apply not_nonAffOn_of_affine_on (aff_xor hℓ h1) (xor a cc)
      intro v hv
      rw [hg v hv, hU2 v hv]
      revert hk
      cases ℓ v <;> cases U1 v <;> cases κ <;> cases a <;> cases b <;>
        cases cc <;> simp [evalGate]
  | true =>
      apply not_nonAffOn_of_affine_on hℓ cc
      intro v hv
      rw [hg v hv, hU2 v hv]
      revert hk
      cases ℓ v <;> cases U1 v <;> cases κ <;> cases a <;> cases b <;>
        cases cc <;> simp [evalGate]

/-- **Limit degree with one product.**  If `g = ℓ ⊕ AND(U₁, U₂)` on `P`
with `ℓ, U₁, U₂` affine, the shift by `d` preserves `P` and `g` on `P`, and
`g` is not affine on `P`, then `d` is a period of `U₁` and of `U₂`
everywhere. -/
theorem one_product_period
    {P : (Nat → Bool) → Prop} {g ℓ U1 U2 : (Nat → Bool) → Bool}
    {a b cc : Bool} {d : Nat → Bool}
    (hℓ : Aff ℓ) (h1 : Aff U1) (h2 : Aff U2)
    (hg : ∀ v, P v → g v = xor (ℓ v) (evalGate (.andLike a b cc) (U1 v) (U2 v)))
    (hP : ∀ v, P v → P (vxor v d))
    (hper : ∀ v, P v → g (vxor v d) = g v)
    (hnon : NonAffOn P g) :
    (∀ v, U1 (vxor v d) = U1 v) ∧ (∀ v, U2 (vxor v d) = U2 v) := by
  -- the three constant derivatives
  have hd1 := aff_deriv h1
  have hd2 := aff_deriv h2
  have hdl := aff_deriv hℓ
  -- on `P`, the product's derivative equals the constant `δℓ`
  have hkey : ∀ v, P v →
      xor (evalGate (.andLike a b cc)
            (xor (U1 v) (xor (U1 d) (U1 zeroPt)))
            (xor (U2 v) (xor (U2 d) (U2 zeroPt))))
        (evalGate (.andLike a b cc) (U1 v) (U2 v)) =
      xor (ℓ d) (ℓ zeroPt) := by
    intro v hv
    have e := hper v hv
    rw [hg _ (hP v hv), hg v hv, hdl, hd1, hd2] at e
    revert e
    cases ℓ v <;> cases ℓ d <;> cases ℓ zeroPt <;>
      cases evalGate (.andLike a b cc)
        (xor (U1 v) (xor (U1 d) (U1 zeroPt)))
        (xor (U2 v) (xor (U2 d) (U2 zeroPt))) <;>
      cases evalGate (.andLike a b cc) (U1 v) (U2 v) <;> simp
  cases hδ1 : xor (U1 d) (U1 zeroPt) <;> cases hδ2 : xor (U2 d) (U2 zeroPt)
  · -- both derivatives vanish
    refine ⟨fun v => ?_, fun v => ?_⟩
    · rw [hd1 v d, hδ1]; simp
    · rw [hd2 v d, hδ2]; simp
  · -- `δ₁ = 0`, `δ₂ = 1`: `U₁` is constant on `P`
    exfalso
    refine absurd hnon
      (not_nonAffOn_left_const hℓ h2 hg (xor (xor (ℓ d) (ℓ zeroPt)) a) ?_)
    intro v hv
    have e := hkey v hv
    rw [hδ1, hδ2] at e
    revert e
    cases U1 v <;> cases U2 v <;> cases a <;> cases b <;> cases cc <;>
      cases ℓ d <;> cases ℓ zeroPt <;> simp [evalGate]
  · -- `δ₁ = 1`, `δ₂ = 0`: `U₂` is constant on `P`
    exfalso
    refine absurd hnon
      (not_nonAffOn_right_const hℓ h1 hg (xor (xor (ℓ d) (ℓ zeroPt)) b) ?_)
    intro v hv
    have e := hkey v hv
    rw [hδ1, hδ2] at e
    revert e
    cases U1 v <;> cases U2 v <;> cases a <;> cases b <;> cases cc <;>
      cases ℓ d <;> cases ℓ zeroPt <;> simp [evalGate]
  · -- both derivatives are one: `U₁ ⊕ U₂` is constant on `P`
    exfalso
    refine absurd hnon (not_nonAffOn_sum_const hℓ h1 hg
      (xor (xor (xor (ℓ d) (ℓ zeroPt)) a) (xor b true)) ?_)
    intro v hv
    have e := hkey v hv
    rw [hδ1, hδ2] at e
    revert e
    cases U1 v <;> cases U2 v <;> cases a <;> cases b <;> cases cc <;>
      cases ℓ d <;> cases ℓ zeroPt <;> simp [evalGate]

/-- The value of a wire read at position `q`, decomposed along gate `s`. -/
def AffAlong (c : Circuit) (s : Nat) (h : (Nat → Bool) → Bool) (below : Bool) :
    Prop :=
  ∃ ℓ : (Nat → Bool) → Bool, ∃ lam : Bool,
    Aff ℓ ∧ (below = true → lam = false) ∧
      ∀ x, h x = xor (ℓ x) (lam && gateValue c x s)

theorem affAlong_xor {c : Circuit} {s : Nat} {h1 h2 : (Nat → Bool) → Bool}
    {below : Bool} (H1 : AffAlong c s h1 below) (H2 : AffAlong c s h2 below)
    (a : Bool) :
    AffAlong c s (fun x => xor (xor (h1 x) (h2 x)) a) below := by
  obtain ⟨ℓ1, l1, hA1, hb1, he1⟩ := H1
  obtain ⟨ℓ2, l2, hA2, hb2, he2⟩ := H2
  refine ⟨fun x => xor (xor (ℓ1 x) (ℓ2 x)) a, xor l1 l2,
    aff_xor_const (aff_xor hA1 hA2) a, ?_, ?_⟩
  · intro hb
    rw [hb1 hb, hb2 hb]
    rfl
  · intro x
    simp only
    rw [he1 x, he2 x]
    cases ℓ1 x <;> cases ℓ2 x <;> cases a <;> cases l1 <;> cases l2 <;>
      cases gateValue c x s <;> rfl

theorem affAlong_const (c : Circuit) (s : Nat) (b below : Bool) :
    AffAlong c s (fun _ => b) below :=
  ⟨fun _ => b, false, aff_const b, fun _ => rfl, fun x => by cases b <;> rfl⟩

/-- An `andLike` gate with one constant input is a literal of the other. -/
theorem affAlong_andLike_left_const {c : Circuit} {s : Nat}
    {h2 : (Nat → Bool) → Bool} {below : Bool}
    (H2 : AffAlong c s h2 below) (a b cc κ : Bool) :
    AffAlong c s (fun x => evalGate (.andLike a b cc) κ (h2 x)) below := by
  cases hk : xor κ a with
  | true =>
      have H := affAlong_xor H2 (affAlong_const c s b below) cc
      obtain ⟨ℓ, l, hA, hb, he⟩ := H
      refine ⟨ℓ, l, hA, hb, fun x => ?_⟩
      have e := he x
      dsimp only at e ⊢
      rw [evalGate_andLike_left_const, hk, ← e]
      rfl
  | false =>
      obtain ⟨ℓ, l, hA, hb, he⟩ := affAlong_const c s cc below
      refine ⟨ℓ, l, hA, hb, fun x => ?_⟩
      have e := he x
      dsimp only at e ⊢
      rw [evalGate_andLike_left_const, hk, ← e]
      rfl

theorem affAlong_andLike_right_const {c : Circuit} {s : Nat}
    {h1 : (Nat → Bool) → Bool} {below : Bool}
    (H1 : AffAlong c s h1 below) (a b cc κ : Bool) :
    AffAlong c s (fun x => evalGate (.andLike a b cc) (h1 x) κ) below := by
  cases hk : xor κ b with
  | true =>
      have H := affAlong_xor H1 (affAlong_const c s a below) cc
      obtain ⟨ℓ, l, hA, hb, he⟩ := H
      refine ⟨ℓ, l, hA, hb, fun x => ?_⟩
      have e := he x
      dsimp only at e ⊢
      rw [evalGate_andLike_right_const, hk, ← e]
      rfl
  | false =>
      obtain ⟨ℓ, l, hA, hb, he⟩ := affAlong_const c s cc below
      refine ⟨ℓ, l, hA, hb, fun x => ?_⟩
      have e := he x
      dsimp only at e ⊢
      rw [evalGate_andLike_right_const, hk, ← e]
      rfl

/-- **Decomposition along the only free product.**  If every `andLike` gate
other than `s` has an operand with a constant value, then every gate value
is an affine function xor, possibly, the value of gate `s`; below `s` it is
affine. -/
theorem gate_affine_decomp (c : Circuit) (hwf : WFFrom 0 c) (s : Nat)
    (hlin : ∀ q, q < c.length → q ≠ s → ∀ a b cc : Bool,
      (c.getD q GATE_DEFAULT).fn = .andLike a b cc →
      (∃ κ, ∀ x, getWire x (runCircuitAux x [] c)
          (c.getD q GATE_DEFAULT).lhs = κ) ∨
      (∃ κ, ∀ x, getWire x (runCircuitAux x [] c)
          (c.getD q GATE_DEFAULT).rhs = κ)) :
    ∀ q, q < c.length →
      AffAlong c s (fun x => gateValue c x q) (decide (q < s)) := by
  intro q
  induction q using Nat.strongRecOn with
  | _ q ih =>
      intro hq
      -- operands of `q`
      have hwire : ∀ w : Wire, wireRefOk q w →
          AffAlong c s (fun x => getWire x (runCircuitAux x [] c) w)
            (decide (q ≤ s)) := by
        intro w hw
        cases w with
        | inp k =>
            exact ⟨fun x => x k, false, aff_coord k, fun _ => rfl,
              fun x => by show x k = xor (x k) (false && gateValue c x s); cases x k <;> rfl⟩
        | const b =>
            exact affAlong_const c s b _
        | gate m =>
            have hmq : m < q := hw
            obtain ⟨ℓ, l, hA, hb, he⟩ := ih m hmq (by omega)
            refine ⟨ℓ, l, hA, fun hqs => hb ?_, fun x => he x⟩
            have : q ≤ s := of_decide_eq_true hqs
            exact decide_eq_true (by omega)
      have hrefs := WFFrom_getD_local 0 c hwf q hq
      simp only [Nat.zero_add] at hrefs
      have hL := hwire _ hrefs.1
      have hR := hwire _ hrefs.2
      by_cases hqs : q = s
      · subst hqs
        refine ⟨fun _ => false, true, aff_const false, ?_, fun x => ?_⟩
        · intro h
          exact absurd (of_decide_eq_true h) (Nat.lt_irrefl q)
        · show gateValue c x q = xor false (true && gateValue c x q)
          cases gateValue c x q <;> rfl
      · -- weaken `q ≤ s` to `q < s` in the operand decompositions
        have hweak : ∀ {h : (Nat → Bool) → Bool},
            AffAlong c s h (decide (q ≤ s)) → AffAlong c s h (decide (q < s)) := by
          intro h ⟨ℓ, l, hA, hb, he⟩
          refine ⟨ℓ, l, hA, fun hlt => hb ?_, he⟩
          have : q < s := of_decide_eq_true hlt
          exact decide_eq_true (by omega)
        have hL' := hweak hL
        have hR' := hweak hR
        have hval : ∀ x, gateValue c x q =
            evalGate (c.getD q GATE_DEFAULT).fn
              (getWire x (runCircuitAux x [] c) (c.getD q GATE_DEFAULT).lhs)
              (getWire x (runCircuitAux x [] c) (c.getD q GATE_DEFAULT).rhs) :=
          fun x => gateValue_self c hwf hq x
        cases hfn : (c.getD q GATE_DEFAULT).fn with
        | xorLike a =>
            obtain ⟨ℓ, l, hA, hb, he⟩ := affAlong_xor hL' hR' a
            refine ⟨ℓ, l, hA, hb, fun x => ?_⟩
            have e := he x
            dsimp only at e ⊢
            rw [hval x, hfn, ← e]
            rfl
        | andLike a b cc =>
            rcases hlin q hq hqs a b cc hfn with ⟨κ, hκ⟩ | ⟨κ, hκ⟩
            · obtain ⟨ℓ, l, hA, hb, he⟩ := affAlong_andLike_left_const hR' a b cc κ
              refine ⟨ℓ, l, hA, hb, fun x => ?_⟩
              have e := he x
              dsimp only at e ⊢
              rw [hval x, hfn, hκ x, ← e]
            · obtain ⟨ℓ, l, hA, hb, he⟩ := affAlong_andLike_right_const hL' a b cc κ
              refine ⟨ℓ, l, hA, hb, fun x => ?_⟩
              have e := he x
              dsimp only at e ⊢
              rw [hval x, hfn, hκ x, ← e]

/-- The operands of the free product are affine. -/
theorem operand_affine_of_decomp (c : Circuit) (s : Nat)
    (hdec : ∀ q, q < c.length →
      AffAlong c s (fun x => gateValue c x q) (decide (q < s)))
    (w : Wire) (hw : wireRefOk s w) :
    Aff (fun x => getWire x (runCircuitAux x [] c) w) := by
  cases w with
  | inp k => exact aff_coord k
  | const b => exact aff_const b
  | gate m =>
      have hms : m < s := hw
      by_cases hm : m < c.length
      · obtain ⟨ℓ, l, hA, hb, he⟩ := hdec m hm
        have hl : l = false := hb (decide_eq_true hms)
        subst hl
        exact aff_congr hA (fun x => by
          show gateValue c x m = ℓ x
          have e := he x
          dsimp only at e
          rw [e]
          cases ℓ x <;> rfl)
      · have hnone : ∀ x, getWire x (runCircuitAux x [] c) (Wire.gate m) = false := by
          intro x
          show (runCircuitAux x [] c).getD m false = false
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none
            (by rw [runCircuitAux_length]; omega)]
          rfl
        exact aff_congr (aff_const false) hnone

end CircuitAffine
