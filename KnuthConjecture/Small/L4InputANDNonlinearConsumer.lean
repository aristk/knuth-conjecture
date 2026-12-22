import KnuthConjecture.Foundations.BooleanRing
import KnuthConjecture.Small.L4InputANDNonlinearCore

set_option autoImplicit false
namespace L4InputANDNonlinearConsumer
open L4Canonical
open L4Structural
open L4Parity
open L4R3ReplaceGateAt
open L4R3Antichain
open L4R4TwoInputBranchingXor
open L4R4ConeANDResidualClosed
open L4GraphReducedMinimal
open L4ActualGraphCounts
open L4SixGateActualSlack
open L4FormulaUnrollBridge
open R1Star
open CircuitAffine
open L4InputANDNonlinearTools
open L4InputANDNonlinearCore

/-- `p` with both inputs replaced by the blocking constant `0`. -/
def frozenGate {c : Circuit} (K : Core c) : GateDef :=
  { c.getD K.p GATE_DEFAULT with lhs := Wire.const false, rhs := Wire.const false }

def frozen {c : Circuit} (K : Core c) : Circuit :=
  replaceGateAt K.p (frozenGate K) c

section Frozen
variable {c : Circuit} (hcan : Canonical40 c) (K : Core c)

theorem frozen_length : (frozen K).length = c.length :=
  replaceGateAt_length c K.p (frozenGate K)

include hcan in

theorem frozen_wf : WFFrom 0 (frozen K) := by
  apply WFFrom_replaceGateAt 0 c hcan.1.1 K.p (frozenGate K)
  · trivial
  · trivial

theorem frozen_getD_ne {q : Nat} (hq : q < c.length) (hqp : q ≠ K.p) :
    (frozen K).getD q GATE_DEFAULT = c.getD q GATE_DEFAULT :=
  replaceGateAt_getD_of_ne c K.hp hq hqp (frozenGate K)

theorem frozen_getD_p : (frozen K).getD K.p GATE_DEFAULT = frozenGate K :=
  replaceGateAt_getD_self c K.hp (frozenGate K)

include hcan in

theorem frozen_pval (x : Nat → Bool) : gateValue (frozen K) x K.p = K.cc := by
  have hpF : K.p < (frozen K).length := by rw [frozen_length]; exact K.hp
  rw [gateValue_self _ (frozen_wf hcan K) hpF x, frozen_getD_p]
  show evalGate (c.getD K.p GATE_DEFAULT).fn false false = K.cc
  rw [K.hpfn]
  exact evalGate_andLike_blocked false false K.cc _

include hcan in

/-- Gates other than `p` agree below `H`, and everywhere once `H` agrees. -/
theorem frozen_agree (x : Nat → Bool) :
    ∀ q, q < c.length → q ≠ K.p →
      (q < K.H ∨ gateValue c x K.H = gateValue (frozen K) x K.H) →
      gateValue c x q = gateValue (frozen K) x q := by
  apply values_agree_off c (frozen K) hcan.1.1 (frozen_wf hcan K) (frozen_length K)
    (fun q hq hqp => frozen_getD_ne K hq hqp)
  intro q hq hqH hread
  exact hqH (K.hHonly q hq ((refsGateB_true_iff_reads _ _).2 hread))

include hcan in

theorem frozen_V (x : Nat → Bool) :
    getWire x (runCircuitAux x [] c) K.V =
      getWire x (runCircuitAux x [] (frozen K)) K.V := by
  cases hV : K.V with
  | inp m => rfl
  | const b => rfl
  | gate m =>
      have hsrc := K.hVsrc
      rw [hV] at hsrc
      have hmH : m < K.H := by cases hsrc with | gate _ h => exact h
      have hmp : m ≠ K.p := by
        intro h; apply K.hVp; rw [hV, h]
      exact frozen_agree hcan K x m (by have := K.hH; omega) hmp (Or.inl hmH)

include hcan in

theorem frozen_Hval (x : Nat → Bool) :
    gateValue (frozen K) x K.H =
      evalGate (.andLike K.hc K.hv K.c2) K.cc
        (getWire x (runCircuitAux x [] (frozen K)) K.V) := by
  have hHp : K.H ≠ K.p := by have := K.hpH; omega
  rw [K.hHval (frozen K) (frozen_wf hcan K) (by rw [frozen_length]; exact K.hH)
    (frozen_getD_ne K K.hH hHp) x, frozen_pval hcan K x]

include hcan in

theorem frozen_output_agree (x : Nat → Bool)
    (hH : gateValue c x K.H = gateValue (frozen K) x K.H) :
    circuitOutput c x = circuitOutput (frozen K) x := by
  have hpos : 0 < c.length := by have := K.hp; omega
  have hposF : 0 < (frozen K).length := by rw [frozen_length]; exact hpos
  rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c x hpos,
    CircuitTwoBadBridge.circuitOutput_eq_gateValue_last _ x hposF, frozen_length]
  exact frozen_agree hcan K x (c.length - 1) (by omega)
    (by have := K.hpInt; omega) (Or.inr hH)

include hcan in

/-- On the faces `x_i = 0` and `x_j = 0` the frozen circuit computes the
target. -/
theorem frozen_face (x : Nat → Bool) (hx : x K.i = false ∨ x K.j = false) :
    circuitOutput (frozen K) x = MOD 3 0 4 x := by
  rw [← hcan.1.2.1 x]
  symm
  apply frozen_output_agree hcan K x
  rw [K.hHval c hcan.1.1 K.hH rfl x, frozen_Hval hcan K x, K.pval hcan.1.1 x, frozen_V hcan K x]
  congr 1
  rcases hx with h | h <;> rw [h]
  · exact evalGate_andLike_blocked false false K.cc _
  · rw [evalGate_andLike_swap]; exact evalGate_andLike_blocked false false K.cc _

end Frozen
private theorem reverse_three (a b c : Bool) :
    (bn (xor a true) + bn (xor b true) + bn (xor c true)) % 3 = 0 ↔
      (bn a + bn b + bn c) % 3 = 0 := by
  have pair (v : Bool) : bn (xor v true) + bn v = 1 := by cases v <;> rfl
  have := pair a
  have := pair b
  have := pair c
  omega

section Points
variable {i j k l : Nat} (hi : i < 4) (hj : j < 4) (hk : k < 4) (hl : l < 4)
  (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
  (hpop : ∀ x : Nat → Bool, popcountBelow 4 x = bn (x i) + bn (x j) + bn (x k) + bn (x l))
include hij hik hil hjk hjl hkl hpop in

theorem mod_pt4 (bi bj bk bl : Bool) :
    MOD 3 0 4 (pt4 i j k l bi bj bk bl) = decide ((bn bi + bn bj + bn bk + bn bl) % 3 = 0) :=
  MOD_pt4 hij hik hil hjk hjl hkl hpop bi bj bk bl

include hij hik hil hjk hjl hkl hpop in

/-- On the face `x_i = 0`, flipping `x_j, x_k, x_l` preserves `MOD 3 0 4`. -/
theorem mod_face_period (x : Nat → Bool) (hx : x i = false) :
    MOD 3 0 4 (vxor x (pt4 i j k l false true true true)) = MOD 3 0 4 x := by
  unfold MOD
  rw [hpop, hpop]
  simp only [vxor, pt4_i, pt4_j hij, pt4_k hik hjk, pt4_l hil hjl hkl, hx]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_iff, Bool.xor_false,show bn false = 0 from rfl, Nat.zero_add]
  exact reverse_three _ _ _

end Points

/-- A nonzero second difference of `F` on points of `P`. -/
theorem nonAff_of_values {P : (Nat → Bool) → Prop} {F : (Nat → Bool) → Bool}
    (v0 v1 v2 : Nat → Bool) (h0 : P v0) (h1 : P v1) (h2 : P v2)
    (h3 : P (vxor (vxor v0 v1) v2))
    (hsum : xor (xor (F v0) (F v1)) (xor (F v2) (F (vxor (vxor v0 v1) v2))) = true) :
    NonAffOn P F :=
  ⟨v0, v1, v2, h0, h1, h2, h3, hsum⟩

theorem mod_face_period_j {i j k l : Nat}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hpop : ∀ x : Nat → Bool, popcountBelow 4 x = bn (x i) + bn (x j) + bn (x k) + bn (x l))
    (x : Nat → Bool) (hx : x j = false) :
    MOD 3 0 4 (vxor x (pt4 i j k l true false true true)) = MOD 3 0 4 x := by
  unfold MOD
  rw [hpop, hpop]
  simp only [vxor, pt4_i, pt4_j hij, pt4_k hik hjk, pt4_l hil hjl hkl, hx]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_iff, Bool.xor_false,show bn false = 0 from rfl, Nat.add_zero]
  exact reverse_three _ _ _

theorem bool_cancel {a b c d h : Bool} (e : b = xor a (xor c d))
    (u : xor a h = true) (v : xor b h = true) : c = d := by
  subst e
  have same := Bool.xor_left_inj.mp (v.trans u.symm)
  have zero : xor c d = false := Bool.xor_right_inj.mp (same.trans (Bool.xor_false a).symm)
  simpa using zero

section B2
variable {c : Circuit} (hcan : Canonical40 c) (K : Core c)

/-- The operands of gate `s` and the operand `V` of `H`, read in the frozen
circuit. -/
def opL (K : Core c) (s : Nat) (x : Nat → Bool) : Bool :=
  getWire x (runCircuitAux x [] (frozen K)) (c.getD s GATE_DEFAULT).lhs

def opR (K : Core c) (s : Nat) (x : Nat → Bool) : Bool :=
  getWire x (runCircuitAux x [] (frozen K)) (c.getD s GATE_DEFAULT).rhs

def VF (K : Core c) (x : Nat → Bool) : Bool :=
  getWire x (runCircuitAux x [] (frozen K)) K.V

include hcan in

theorem s_val {s : Nat} (hs : s < c.length) (hsp : s ≠ K.p) {as bs ds : Bool}
    (hsfn : (c.getD s GATE_DEFAULT).fn = .andLike as bs ds) (x : Nat → Bool) :
    gateValue (frozen K) x s = evalGate (.andLike as bs ds) (opL K s x) (opR K s x) := by
  rw [gateValue_self _ (frozen_wf hcan K) (by rw [frozen_length]; exact hs) x,
    frozen_getD_ne K hs hsp, hsfn]
  rfl

section Witnesses
variable {k l : Nat} (hk : k < 4) (hl : l < 4) (hki : k ≠ K.i) (hkj : k ≠ K.j)
  (hli : l ≠ K.i) (hlj : l ≠ K.j) (hkl : k ≠ l)
  (hpop : ∀ x : Nat → Bool,
    popcountBelow 4 x = bn (x K.i) + bn (x K.j) + bn (x k) + bn (x l))
include hcan hki hkj hli hlj hkl hpop in

theorem nonAff_face_i : NonAffOn (fun x => x K.i = false) (circuitOutput (frozen K)) := by
  have hij := K.hij
  have hik : K.i ≠ k := Ne.symm hki
  have hil : K.i ≠ l := Ne.symm hli
  have hjk : K.j ≠ k := Ne.symm hkj
  have hjl : K.j ≠ l := Ne.symm hlj
  have hv : vxor (vxor (pt4 K.i K.j k l false false false false)
      (pt4 K.i K.j k l false true false false)) (pt4 K.i K.j k l false false true false) =
      pt4 K.i K.j k l false true true false := by
    rw [vxor_pt4 hij hik hil hjk hjl hkl, vxor_pt4 hij hik hil hjk hjl hkl]; rfl
  apply nonAff_of_values _ _ _ (pt4_i _ _ _ _) (pt4_i _ _ _ _) (pt4_i _ _ _ _)
    (by rw [hv]; exact pt4_i _ _ _ _)
  rw [hv, frozen_face hcan K _ (Or.inl (pt4_i _ _ _ _)),
    frozen_face hcan K _ (Or.inl (pt4_i _ _ _ _)),
    frozen_face hcan K _ (Or.inl (pt4_i _ _ _ _)),
    frozen_face hcan K _ (Or.inl (pt4_i _ _ _ _))]
  simp only [mod_pt4 hij hik hil hjk hjl hkl hpop]
  rfl

include hcan hki hkj hli hlj hkl hpop in

theorem nonAff_face_j : NonAffOn (fun x => x K.j = false) (circuitOutput (frozen K)) := by
  have hij := K.hij
  have hik : K.i ≠ k := Ne.symm hki
  have hil : K.i ≠ l := Ne.symm hli
  have hjk : K.j ≠ k := Ne.symm hkj
  have hjl : K.j ≠ l := Ne.symm hlj
  have hv : vxor (vxor (pt4 K.i K.j k l false false false false)
      (pt4 K.i K.j k l true false false false)) (pt4 K.i K.j k l false false true false) =
      pt4 K.i K.j k l true false true false := by
    rw [vxor_pt4 hij hik hil hjk hjl hkl, vxor_pt4 hij hik hil hjk hjl hkl]; rfl
  apply nonAff_of_values _ _ _ (pt4_j hij _ _ _ _) (pt4_j hij _ _ _ _) (pt4_j hij _ _ _ _)
    (by rw [hv]; exact pt4_j hij _ _ _ _)
  rw [hv, frozen_face hcan K _ (Or.inr (pt4_j hij _ _ _ _)),
    frozen_face hcan K _ (Or.inr (pt4_j hij _ _ _ _)),
    frozen_face hcan K _ (Or.inr (pt4_j hij _ _ _ _)),
    frozen_face hcan K _ (Or.inr (pt4_j hij _ _ _ _))]
  simp only [mod_pt4 hij hik hil hjk hjl hkl hpop]
  rfl

include hcan hki hkj hli hlj hkl hpop in

/-- Second difference on the face `x_i = 0, x_k = 0`. -/
theorem nonAff_subface_k :
    NonAffOn (fun x => x K.i = false ∧ x k = false) (circuitOutput (frozen K)) := by
  have hij := K.hij
  have hik : K.i ≠ k := Ne.symm hki
  have hil : K.i ≠ l := Ne.symm hli
  have hjk : K.j ≠ k := Ne.symm hkj
  have hjl : K.j ≠ l := Ne.symm hlj
  have hv : vxor (vxor (pt4 K.i K.j k l false false false false)
      (pt4 K.i K.j k l false true false false)) (pt4 K.i K.j k l false false false true) =
      pt4 K.i K.j k l false true false true := by
    rw [vxor_pt4 hij hik hil hjk hjl hkl, vxor_pt4 hij hik hil hjk hjl hkl]; rfl
  have hP : ∀ bj bl : Bool, (pt4 K.i K.j k l false bj false bl) K.i = false ∧
      (pt4 K.i K.j k l false bj false bl) k = false :=
    fun bj bl => ⟨pt4_i _ _ _ _, pt4_k hik hjk _ _ _ _⟩
  apply nonAff_of_values _ _ _ (hP _ _) (hP _ _) (hP _ _) (by rw [hv]; exact hP _ _)
  rw [hv, frozen_face hcan K _ (Or.inl (pt4_i _ _ _ _)),
    frozen_face hcan K _ (Or.inl (pt4_i _ _ _ _)),
    frozen_face hcan K _ (Or.inl (pt4_i _ _ _ _)),
    frozen_face hcan K _ (Or.inl (pt4_i _ _ _ _))]
  simp only [mod_pt4 hij hik hil hjk hjl hkl hpop]
  rfl

include hcan hki hkj hli hlj hkl hpop in

/-- Second difference on the face `x_i = 0, x_l = 0`. -/
theorem nonAff_subface_l :
    NonAffOn (fun x => x K.i = false ∧ x l = false) (circuitOutput (frozen K)) := by
  have hij := K.hij
  have hik : K.i ≠ k := Ne.symm hki
  have hil : K.i ≠ l := Ne.symm hli
  have hjk : K.j ≠ k := Ne.symm hkj
  have hjl : K.j ≠ l := Ne.symm hlj
  have hv : vxor (vxor (pt4 K.i K.j k l false false false false)
      (pt4 K.i K.j k l false true false false)) (pt4 K.i K.j k l false false true false) =
      pt4 K.i K.j k l false true true false := by
    rw [vxor_pt4 hij hik hil hjk hjl hkl, vxor_pt4 hij hik hil hjk hjl hkl]; rfl
  have hP : ∀ bj bk : Bool, (pt4 K.i K.j k l false bj bk false) K.i = false ∧
      (pt4 K.i K.j k l false bj bk false) l = false :=
    fun bj bk => ⟨pt4_i _ _ _ _, pt4_l hil hjl hkl _ _ _ _⟩
  apply nonAff_of_values _ _ _ (hP _ _) (hP _ _) (hP _ _) (by rw [hv]; exact hP _ _)
  rw [hv, frozen_face hcan K _ (Or.inl (pt4_i _ _ _ _)),
    frozen_face hcan K _ (Or.inl (pt4_i _ _ _ _)),
    frozen_face hcan K _ (Or.inl (pt4_i _ _ _ _)),
    frozen_face hcan K _ (Or.inl (pt4_i _ _ _ _))]
  simp only [mod_pt4 hij hik hil hjk hjl hkl hpop]
  rfl

end Witnesses
include hcan in

/-- The decomposition `F = ℓ ⊕ S` of the frozen output along the third AND. -/
theorem b2_decomp (hB2 : K.hc ≠ K.cc) :
    ∃ s : Nat, ∃ as bs ds : Bool, ∃ ℓ : (Nat → Bool) → Bool,
      s < c.length ∧ s ≠ K.p ∧ s ≠ K.H ∧
      (c.getD s GATE_DEFAULT).fn = .andLike as bs ds ∧
      (∀ q, q < c.length → ∀ a b d : Bool,
        (c.getD q GATE_DEFAULT).fn = .andLike a b d → q = K.p ∨ q = K.H ∨ q = s) ∧
      (∀ q, q < (frozen K).length →
        AffAlong (frozen K) s (fun x => gateValue (frozen K) x q) (decide (q < s))) ∧
      Aff ℓ ∧
      ∀ x, circuitOutput (frozen K) x = xor (ℓ x) (gateValue (frozen K) x s) := by
  have hA := core_Acount_three c hcan K hB2
  obtain ⟨s, hs, hsp, hsH, ⟨as, bs, ds, hsfn⟩, hands⟩ := core_third_and c K hA
  have hwfF := frozen_wf hcan K
  have hlin : ∀ q, q < (frozen K).length → q ≠ s → ∀ a b d : Bool,
      ((frozen K).getD q GATE_DEFAULT).fn = .andLike a b d →
      (∃ κ, ∀ x, getWire x (runCircuitAux x [] (frozen K))
          ((frozen K).getD q GATE_DEFAULT).lhs = κ) ∨
      (∃ κ, ∀ x, getWire x (runCircuitAux x [] (frozen K))
          ((frozen K).getD q GATE_DEFAULT).rhs = κ) := by
    intro q hq hqs a b d hf
    by_cases hqp : q = K.p
    · subst hqp
      left
      exact ⟨false, fun x => by rw [frozen_getD_p]; rfl⟩
    · have hqc : q < c.length := by rwa [frozen_length] at hq
      rw [frozen_getD_ne K hqc hqp] at hf ⊢
      rcases hands q hqc a b d hf with h | h | h
      · exact absurd h hqp
      · rw [h]
        rcases K.hHops with ⟨hl, _⟩ | ⟨_, hr⟩
        · left
          exact ⟨K.cc, fun x => by rw [hl]; exact frozen_pval hcan K x⟩
        · right
          exact ⟨K.cc, fun x => by rw [hr]; exact frozen_pval hcan K x⟩
      · exact absurd h hqs
  have hdec := gate_affine_decomp (frozen K) hwfF s hlin
  have hpos : 0 < (frozen K).length := by rw [frozen_length]; have := K.hp; omega
  obtain ⟨ℓ, lam, hℓ, _, he⟩ := hdec ((frozen K).length - 1) (by omega)
  have hout : ∀ x, circuitOutput (frozen K) x = xor (ℓ x) (lam && gateValue (frozen K) x s) := by
    intro x
    rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last _ x hpos]
    exact he x
  cases lam with
  | false =>
      exfalso
      obtain ⟨k, l, hk, hl, hki, hkj, hli, hlj, hkl, hpop⟩ := exists_other_two K.hi K.hj K.hij
      exact not_nonAffOn_of_affine_on hℓ false (fun x _ => by rw [hout x]; rfl)
        (nonAff_face_i hcan K hki hkj hli hlj hkl hpop)
  | true =>
      exact ⟨s, as, bs, ds, ℓ, hs, hsp, hsH, hsfn, hands, hdec, hℓ,
        fun x => by rw [hout x]; rfl⟩

include hcan in

theorem b2_affine_V_impossible (hB2 : K.hc ≠ K.cc)
    {s : Nat} {as bs ds : Bool} {ℓ : (Nat → Bool) → Bool}
    (hs : s < c.length) (hsp : s ≠ K.p)
    (hsfn : (c.getD s GATE_DEFAULT).fn = .andLike as bs ds)
    (hdec : ∀ q, q < (frozen K).length →
      AffAlong (frozen K) s (fun x => gateValue (frozen K) x q) (decide (q < s)))
    (hℓ : Aff ℓ)
    (hF : ∀ x, circuitOutput (frozen K) x = xor (ℓ x) (gateValue (frozen K) x s))
    (hVaff : Aff (VF K)) : False := by
  have hwf := hcan.1.1
  obtain ⟨k, l, hk, hl, hki, hkj, hli, hlj, hkl, hpop⟩ := exists_other_two K.hi K.hj K.hij
  have hij := K.hij
  have hik : K.i ≠ k := Ne.symm hki
  have hil : K.i ≠ l := Ne.symm hli
  have hjk : K.j ≠ k := Ne.symm hkj
  have hjl : K.j ≠ l := Ne.symm hlj
  let F := circuitOutput (frozen K)
  -- the operands of `s` are affine
  have hrefs := WFFrom_getD_local 0 c hwf s hs
  simp only [Nat.zero_add] at hrefs
  have hU1 : Aff (opL K s) := operand_affine_of_decomp (frozen K) s hdec _ hrefs.1
  have hU2 : Aff (opR K s) := operand_affine_of_decomp (frozen K) s hdec _ hrefs.2
  have hg : ∀ x, F x = xor (ℓ x) (evalGate (.andLike as bs ds) (opL K s x) (opR K s x)) := by
    intro x
    show circuitOutput (frozen K) x = _
    rw [hF x, s_val hcan K hs hsp hsfn x]
  -- periods on the two faces
  obtain ⟨h1i, h2i⟩ := one_product_period (P := fun x => x K.i = false)
    (d := pt4 K.i K.j k l false true true true) hℓ hU1 hU2 (fun x _ => hg x)
    (fun x hx => by
      show xor (x K.i) (pt4 K.i K.j k l false true true true K.i) = false
      rw [pt4_i, hx]; rfl)
    (fun x hx => by
      have hx' : (vxor x (pt4 K.i K.j k l false true true true)) K.i = false := by
        show xor (x K.i) (pt4 K.i K.j k l false true true true K.i) = false
        rw [pt4_i, hx]; rfl
      show circuitOutput (frozen K) _ = circuitOutput (frozen K) _
      rw [frozen_face hcan K _ (Or.inl hx'), frozen_face hcan K _ (Or.inl hx)]
      exact mod_face_period hij hik hil hjk hjl hkl hpop x hx)
    (nonAff_face_i hcan K hki hkj hli hlj hkl hpop)
  obtain ⟨h1j, h2j⟩ := one_product_period (P := fun x => x K.j = false)
    (d := pt4 K.i K.j k l true false true true) hℓ hU1 hU2 (fun x _ => hg x)
    (fun x hx => by
      show xor (x K.j) (pt4 K.i K.j k l true false true true K.j) = false
      rw [pt4_j hij, hx]; rfl)
    (fun x hx => by
      have hx' : (vxor x (pt4 K.i K.j k l true false true true)) K.j = false := by
        show xor (x K.j) (pt4 K.i K.j k l true false true true K.j) = false
        rw [pt4_j hij, hx]; rfl
      show circuitOutput (frozen K) _ = circuitOutput (frozen K) _
      rw [frozen_face hcan K _ (Or.inr hx'), frozen_face hcan K _ (Or.inr hx)]
      exact mod_face_period_j hij hik hil hjk hjl hkl hpop x hx)
    (nonAff_face_j hcan K hki hkj hli hlj hkl hpop)
  -- invariance under flipping `x_i, x_j` together
  let D := pt4 K.i K.j k l true true false false
  have hD : vxor (pt4 K.i K.j k l false true true true) (pt4 K.i K.j k l true false true true) = D := by
    rw [vxor_pt4 hij hik hil hjk hjl hkl]; rfl
  have hUD : ∀ (U : (Nat → Bool) → Bool),
      (∀ v, U (vxor v (pt4 K.i K.j k l false true true true)) = U v) →
      (∀ v, U (vxor v (pt4 K.i K.j k l true false true true)) = U v) →
      ∀ x, U (vxor x D) = U x := by
    intro U hA hB x
    rw [← hD, ← vxor_assoc, hB, hA]
  have hSD : ∀ x, gateValue (frozen K) (vxor x D) s = gateValue (frozen K) x s := by
    intro x
    rw [s_val hcan K hs hsp hsfn, s_val hcan K hs hsp hsfn, hUD _ h1i h1j x, hUD _ h2i h2j x]
  have hFD : ∀ x, F (vxor x D) = xor (F x) (xor (ℓ D) (ℓ zeroPt)) := by
    intro x
    show circuitOutput (frozen K) _ = xor (circuitOutput (frozen K) _) _
    rw [hF, hF, aff_deriv hℓ, hSD]
    bool_ring
  have hκ : xor (ℓ D) (ℓ zeroPt) = false := by
    have e := hFD (pt4 K.i K.j k l true false false false)
    have hvx : vxor (pt4 K.i K.j k l true false false false) D = pt4 K.i K.j k l false true false false := by
      rw [vxor_pt4 hij hik hil hjk hjl hkl]; rfl
    rw [hvx] at e
    have e1 : F (pt4 K.i K.j k l false true false false) = false := by
      show circuitOutput (frozen K) _ = false
      rw [frozen_face hcan K _ (Or.inl (pt4_i _ _ _ _)), mod_pt4 hij hik hil hjk hjl hkl hpop]; rfl
    have e2 : F (pt4 K.i K.j k l true false false false) = false := by
      show circuitOutput (frozen K) _ = false
      rw [frozen_face hcan K _ (Or.inr (pt4_j hij _ _ _ _)), mod_pt4 hij hik hil hjk hjl hkl hpop]; rfl
    rw [e1, e2] at e
    revert e
    cases xor (ℓ D) (ℓ zeroPt) <;> simp
  -- at three points of the face `x_i = x_j = 1`, `V` unblocks `H`
  have hcc : K.cc = !K.hc := by revert hB2; cases K.hc <;> cases K.cc <;> simp
  have hunb : ∀ bk bl : Bool,
      MOD 3 0 4 (pt4 K.i K.j k l false false bk bl) ≠ MOD 3 0 4 (pt4 K.i K.j k l true true bk bl) →
      xor (VF K (pt4 K.i K.j k l true true bk bl)) K.hv = true := by
    intro bk bl hne
    let w := pt4 K.i K.j k l true true bk bl
    have hw : vxor (pt4 K.i K.j k l false false bk bl) D = w := by
      rw [vxor_pt4 hij hik hil hjk hjl hkl]
      cases bk <;> cases bl <;> rfl
    have hFw : F w = MOD 3 0 4 (pt4 K.i K.j k l false false bk bl) := by
      rw [← hw, hFD, hκ, Bool.xor_false]
      exact frozen_face hcan K _ (Or.inl (pt4_i _ _ _ _))
    have hHne : gateValue c w K.H ≠ gateValue (frozen K) w K.H := by
      intro hH
      apply hne
      rw [← hFw]
      show circuitOutput (frozen K) w = MOD 3 0 4 w
      rw [← frozen_output_agree hcan K w hH]
      exact hcan.1.2.1 w
    rw [core_H_blocked_at_one c hcan K hB2 w (pt4_i _ _ _ _) (pt4_j hij _ _ _ _),
      frozen_Hval hcan K w, hcc, evalGate_andLike_pass] at hHne
    revert hHne
    show K.c2 ≠ xor (xor (VF K w) K.hv) K.c2 → xor (VF K w) K.hv = true
    intro ne
    apply Bool.ne_false_iff.mp
    intro off
    exact ne (by rw [off,Bool.false_xor])
  have hmod : ∀ bi bj bk bl : Bool, MOD 3 0 4 (pt4 K.i K.j k l bi bj bk bl) =
      decide ((bn bi + bn bj + bn bk + bn bl) % 3 = 0) :=
    mod_pt4 hij hik hil hjk hjl hkl hpop
  have u00 := hunb false false (by rw [hmod, hmod]; simp [bn])
  have u10 := hunb true false (by rw [hmod, hmod]; simp [bn])
  have u01 := hunb false true (by rw [hmod, hmod]; simp [bn])
  -- hence `V` does not depend on `x_k, x_l`
  have hz : zeroPt = pt4 K.i K.j k l false false false false := zeroPt_eq_pt4 _ _ _ _
  have hVk : VF K (pt4 K.i K.j k l false false true false) =
      VF K (pt4 K.i K.j k l false false false false) := by
    have e := aff_deriv hVaff (pt4 K.i K.j k l true true false false)
      (pt4 K.i K.j k l false false true false)
    rw [vxor_pt4 hij hik hil hjk hjl hkl, hz] at e
    have e' : VF K (pt4 K.i K.j k l true true true false) =
        xor (VF K (pt4 K.i K.j k l true true false false))
          (xor (VF K (pt4 K.i K.j k l false false true false))
            (VF K (pt4 K.i K.j k l false false false false))) := e
    exact bool_cancel e' u00 u10
  have hVl : VF K (pt4 K.i K.j k l false false false true) =
      VF K (pt4 K.i K.j k l false false false false) := by
    have e := aff_deriv hVaff (pt4 K.i K.j k l true true false false)
      (pt4 K.i K.j k l false false false true)
    rw [vxor_pt4 hij hik hil hjk hjl hkl, hz] at e
    have e' : VF K (pt4 K.i K.j k l true true false true) =
        xor (VF K (pt4 K.i K.j k l true true false false))
          (xor (VF K (pt4 K.i K.j k l false false false true))
            (VF K (pt4 K.i K.j k l false false false false))) := e
    exact bool_cancel e' u00 u01
  have hVoff : ∀ bk bl : Bool, VF K (pt4 K.i K.j k l false false bk bl) =
      VF K (pt4 K.i K.j k l false false false false) := by
    intro bk bl
    cases bk <;> cases bl
    · rfl
    · exact hVl
    · exact hVk
    · have e := aff_deriv hVaff (pt4 K.i K.j k l false false true false)
        (pt4 K.i K.j k l false false false true)
      rw [vxor_pt4 hij hik hil hjk hjl hkl, hz] at e
      have e' : VF K (pt4 K.i K.j k l false false true true) =
          xor (VF K (pt4 K.i K.j k l false false true false))
            (xor (VF K (pt4 K.i K.j k l false false false true))
              (VF K (pt4 K.i K.j k l false false false false))) := e
      rw [e', hVk, hVl]
      cases VF K (pt4 K.i K.j k l false false false false) <;> rfl
  -- `V` depends only on `x_i, x_j`
  have hlow : ∀ x, VF K x = VF K (fun m => if m < 4 then x m else false) := by
    intro x
    have hsrc := K.hVsrc
    cases hV : K.V with
    | inp m =>
        rw [hV] at hsrc
        have hm : m < 4 := by cases hsrc with | inp _ h => exact h
        unfold VF
        rw [hV]
        show x m = if m < 4 then x m else false
        rw [ite_eq_left hm]
    | const b => simp [VF, hV, getWire]
    | gate m =>
        have hVx := frozen_V hcan K x
        have hVx' := frozen_V hcan K (fun m => if m < 4 then x m else false)
        unfold VF
        rw [← hVx, ← hVx', hV]
        rw [hV] at hsrc
        have hmH : m < K.H := by cases hsrc with | gate _ h => exact h
        exact values_agree_of_inputs c hwf c.length (fun t => t < 4)
          (fun q _ hq t ht => by
            obtain ⟨sL, sR, _⟩ := sources_of c hcan hq
            rcases ht with h | h
            · rw [h] at sL; cases sL with | inp _ h => exact h
            · rw [h] at sR; cases sR with | inp _ h => exact h)
          x _ (fun t ht => by simp [ht]) m (by have := K.hH; omega) (by have := K.hH; omega)
  have hpair : ∀ x, VF K x = VF K (pt4 K.i K.j k l (x K.i) (x K.j) false false) := by
    intro x
    rw [hlow x, restrict4_eq_pt4 K.hi K.hj hk hl hij hik hil hjk hjl hkl x]
    have hsplit : pt4 K.i K.j k l (x K.i) (x K.j) (x k) (x l) =
        vxor (pt4 K.i K.j k l (x K.i) (x K.j) false false)
          (pt4 K.i K.j k l false false (x k) (x l)) := by
      rw [vxor_pt4 hij hik hil hjk hjl hkl]
      simp
    rw [hsplit, aff_deriv hVaff, hVoff, ← hz]
    cases VF K (pt4 K.i K.j k l (x K.i) (x K.j) false false) <;>
      cases VF K zeroPt <;> rfl
  -- `H` is a function of `x_i, x_j`
  let φ : Bool → Bool → Bool := fun u1 u2 =>
    evalGate (.andLike K.hc K.hv K.c2) (evalGate (.andLike false false K.cc) u1 u2)
      (VF K (pt4 K.i K.j k l u1 u2 false false))
  apply replace_by_input_pair_impossible (hmin_of c hcan) K.hH K.hpInt K.hHonly K.i K.j φ
  intro x
  rw [K.hHval c hwf K.hH rfl x, K.pval hwf x, frozen_V hcan K x]
  show _ = evalGate _ _ (VF K _)
  rw [← hpair x]
  rfl

theorem other_is_k_or_l {i j k l t : Nat} (ht : t < 4) (hti : t ≠ i) (htj : t ≠ j)
    (hi : i < 4) (hj : j < 4) (hk : k < 4) (hl : l < 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    t = k ∨ t = l := by
  omega

/-- Six distinct gates, three of them above `s`: the rest lie below `s`. -/
theorem pigeon_below {p H s R Ei Ej q : Nat} (hR : R < 6) (hpH : p < H) (hsH : s < H)
    (hHR : H < R) (hEi : Ei < s) (hEj : Ej < s) (hq : q < s) (hEE : Ei ≠ Ej) (hsp : s ≠ p)
    (hEip : Ei ≠ p) (hEjp : Ej ≠ p) :
    q = p ∨ q = Ei ∨ q = Ej := by
  omega

theorem pt4_unit_off {i j k l t : Nat} (ht : t ≠ i) :
    pt4 i j k l true false false false t = false := by
  simp [pt4, ht]

theorem pt4_unit_j_off {i j k l t : Nat} (ht : t ≠ j) :
    pt4 i j k l false true false false t = false := by
  unfold pt4
  by_cases hti : t = i
  · simp [hti]
  · simp [hti, ht]

include hcan in

/-- If no gate of the frozen circuit below `B` reads input `t`, then flipping
`x_t` leaves every gate below `B` unchanged. -/
theorem frozen_flip_below {B t : Nat} (u : Nat → Bool) (hu : ∀ m, m ≠ t → u m = false)
    (hno : ∀ q, q < B → q < (frozen K).length → ∀ m,
      ((frozen K).getD q GATE_DEFAULT).lhs = Wire.inp m ∨
        ((frozen K).getD q GATE_DEFAULT).rhs = Wire.inp m → m ≠ t)
    (x : Nat → Bool) {q : Nat} (hqB : q < B) (hq : q < (frozen K).length) :
    gateValue (frozen K) (vxor x u) q = gateValue (frozen K) x q := by
  symm
  exact values_agree_of_inputs (frozen K) (frozen_wf hcan K) B (fun m => m ≠ t) hno
    x (vxor x u) (fun m hm => by simp [vxor, hu m hm]) q hqB hq

/-- In the frozen circuit the only reader of `x_t` (for `t ∈ {i, j}`) is its
XOR reader. -/
theorem frozen_reader_eq {t E : Nat} (hdeg : inpOutDeg c t = 2) (hE : E < c.length)
    (hEp : E ≠ K.p)
    (hpt : (c.getD K.p GATE_DEFAULT).lhs = .inp t ∨ (c.getD K.p GATE_DEFAULT).rhs = .inp t)
    (hEt : (c.getD E GATE_DEFAULT).lhs = .inp t ∨ (c.getD E GATE_DEFAULT).rhs = .inp t) :
    ∀ q, q < E → q < (frozen K).length → ∀ m,
      ((frozen K).getD q GATE_DEFAULT).lhs = Wire.inp m ∨
        ((frozen K).getD q GATE_DEFAULT).rhs = Wire.inp m → m ≠ t := by
  intro q hq hqF m hread hmt
  rw [hmt] at hread
  by_cases hqp : q = K.p
  · rw [hqp, frozen_getD_p] at hread
    rcases hread with h | h <;> cases h
  · have hqc : q < c.length := by rwa [frozen_length] at hqF
    rw [frozen_getD_ne K hqc hqp] at hread
    rcases reader_eq_of_deg_two c hdeg K.hp hE hqc (Ne.symm hEp) hpt hEt hread with h | h
    · exact hqp h
    · omega

include hcan in

theorem b2_V_uses_s_impossible (hB2 : K.hc ≠ K.cc)
    {s : Nat} {as bs ds : Bool} {ℓ : (Nat → Bool) → Bool}
    (hs : s < c.length) (hsp : s ≠ K.p) (hsH : s ≠ K.H)
    (hsfn : (c.getD s GATE_DEFAULT).fn = .andLike as bs ds)
    (hdec : ∀ q, q < (frozen K).length →
      AffAlong (frozen K) s (fun x => gateValue (frozen K) x q) (decide (q < s)))
    (hℓ : Aff ℓ)
    (hF : ∀ x, circuitOutput (frozen K) x = xor (ℓ x) (gateValue (frozen K) x s))
    {m : Nat} (hVm : K.V = .gate m) (hsm : s ≤ m) : False := by
  have hwf := hcan.1.1
  have hlen6 : c.length = 6 := hcan.1.2.2
  obtain ⟨k, l, hk, hl, hki, hkj, hli, hlj, hkl, hpop⟩ := exists_other_two K.hi K.hj K.hij
  have hij := K.hij
  have hi4 := K.hi
  have hj4 := K.hj
  have hik : K.i ≠ k := Ne.symm hki
  have hil : K.i ≠ l := Ne.symm hli
  have hjk : K.j ≠ k := Ne.symm hkj
  have hjl : K.j ≠ l := Ne.symm hlj
  have hmH : m < K.H := by
    have hsrc := K.hVsrc
    rw [hVm] at hsrc
    cases hsrc with | gate _ h => exact h
  have hsH' : s < K.H := Nat.lt_of_le_of_lt hsm hmH
  have hHint := core_H_internal c hcan K hB2
  obtain ⟨R, hR, hRread⟩ := exists_reader c hcan hHint
  have hHR : K.H < R := lt_of_reads_gate c hwf hR hRread
  have hpH := K.hpH
  have hEip := K.hEip
  have hEjp := K.hEjp
  have hEE := core_Ei_ne_Ej c hcan K
  have hsF : s < (frozen K).length := by rw [frozen_length]; exact hs
  have hrefs := WFFrom_getD_local 0 c hwf s hs
  simp only [Nat.zero_add] at hrefs
  have hU1 : Aff (opL K s) := operand_affine_of_decomp (frozen K) s hdec _ hrefs.1
  have hU2 : Aff (opR K s) := operand_affine_of_decomp (frozen K) s hdec _ hrefs.2
  have hg : ∀ x, circuitOutput (frozen K) x =
      xor (ℓ x) (evalGate (.andLike as bs ds) (opL K s x) (opR K s x)) := by
    intro x
    rw [hF x, s_val hcan K hs hsp hsfn x]
  have hface : ∀ bi bj bk bl : Bool, (bi = false ∨ bj = false) →
      circuitOutput (frozen K) (pt4 K.i K.j k l bi bj bk bl) =
        decide ((bn bi + bn bj + bn bk + bn bl) % 3 = 0) := by
    intro bi bj bk bl h
    rw [frozen_face hcan K _ (by
      rcases h with h | h
      · exact Or.inl (by rw [pt4_i]; exact h)
      · exact Or.inr (by rw [pt4_j hij]; exact h))]
    exact mod_pt4 hij hik hil hjk hjl hkl hpop bi bj bk bl
  -- both XOR readers lie below `s`
  have hbelow : ∀ {t E : Nat} (u : Nat → Bool),
      (∀ m, m ≠ t → u m = false) →
      inpOutDeg c t = 2 → E < c.length → E ≠ K.p →
      ((c.getD K.p GATE_DEFAULT).lhs = .inp t ∨ (c.getD K.p GATE_DEFAULT).rhs = .inp t) →
      ((c.getD E GATE_DEFAULT).lhs = .inp t ∨ (c.getD E GATE_DEFAULT).rhs = .inp t) →
      s < E →
      ∀ x, circuitOutput (frozen K) (vxor x u) =
        xor (circuitOutput (frozen K) x) (xor (ℓ u) (ℓ zeroPt)) := by
    intro t E u hu hdeg hE hEp hpt hEt hsE x
    have hS := frozen_flip_below hcan K u hu
      (frozen_reader_eq K hdeg hE hEp hpt hEt) x hsE hsF
    rw [hF, hF, aff_deriv hℓ, hS]
    bool_ring
  have hEis : K.Ei < s := by
    apply Classical.byContradiction
    intro hnot
    have hne : K.Ei ≠ s := by
      intro h; have h1 := K.hEifn; rw [h, hsfn] at h1; cases h1
    have hsE : s < K.Ei := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnot) (Ne.symm hne)
    have e := hbelow (pt4 K.i K.j k l true false false false) (fun m hm => pt4_unit_off hm)
      K.hdi K.hEi K.hEip K.hpread_i K.hEiread hsE
    have a0 := e (pt4 K.i K.j k l false false false false)
    have a1 := e (pt4 K.i K.j k l false false true false)
    rw [vxor_pt4 hij hik hil hjk hjl hkl] at a0 a1
    simp only [Bool.false_xor, Bool.xor_false] at a0 a1
    rw [hface _ _ _ _ (Or.inr rfl), hface _ _ _ _ (Or.inr rfl)] at a0 a1
    revert a0 a1
    cases xor (ℓ (pt4 K.i K.j k l true false false false)) (ℓ zeroPt) <;> simp [bn]
  have hEjs : K.Ej < s := by
    apply Classical.byContradiction
    intro hnot
    have hne : K.Ej ≠ s := by
      intro h; have h1 := K.hEjfn; rw [h, hsfn] at h1; cases h1
    have hsE : s < K.Ej := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnot) (Ne.symm hne)
    have e := hbelow (pt4 K.i K.j k l false true false false) (fun m hm => pt4_unit_j_off hm)
      K.hdj K.hEj K.hEjp K.hpread_j K.hEjread hsE
    have a0 := e (pt4 K.i K.j k l false false false false)
    have a1 := e (pt4 K.i K.j k l false false true false)
    rw [vxor_pt4 hij hik hil hjk hjl hkl] at a0 a1
    simp only [Bool.false_xor, Bool.xor_false] at a0 a1
    rw [hface _ _ _ _ (Or.inl rfl), hface _ _ _ _ (Or.inl rfl)] at a0 a1
    revert a0 a1
    cases xor (ℓ (pt4 K.i K.j k l false true false false)) (ℓ zeroPt) <;> simp [bn]
  -- the positions below `s` are `p, E_i, E_j`
  have hR6 : R < 6 := hlen6 ▸ hR
  have hlow : ∀ q, q < s → q = K.p ∨ q = K.Ei ∨ q = K.Ej :=
    fun q hq => pigeon_below hR6 K.hpH hsH' hHR hEis hEjs hq hEE hsp K.hEip K.hEjp
  -- the operands of `s` on the face `x_i = 0`
  have hclass : ∀ w : Wire,
      ((c.getD s GATE_DEFAULT).lhs = w ∨ (c.getD s GATE_DEFAULT).rhs = w) →
      (∃ t, (t = k ∨ t = l) ∧ ∃ ψ : Bool → Bool, ∀ x, x K.i = false →
          getWire x (runCircuitAux x [] (frozen K)) w = ψ (x t)) ∨
      (∃ κ, ∀ x, x K.i = false →
          getWire x (runCircuitAux x [] (frozen K)) w =
            xor (gateValue (frozen K) x K.Ej) κ) := by
    intro w hw
    obtain ⟨sL, sR, _⟩ := sources_of c hcan hs
    have src : Source4Before s w := by
      rcases hw with h | h
      · rw [← h]; exact sL
      · rw [← h]; exact sR
    cases src with
    | inp t ht4 =>
        have hti : t ≠ K.i := by
          intro h
          rw [h] at hw
          rcases reader_eq_of_deg_two c K.hdi K.hp K.hEi hs (Ne.symm K.hEip) K.hpread_i
            K.hEiread hw with h' | h'
          · exact hsp h'
          · exact absurd hEis (by rw [h']; exact Nat.lt_irrefl _)
        have htj : t ≠ K.j := by
          intro h
          rw [h] at hw
          rcases reader_eq_of_deg_two c K.hdj K.hp K.hEj hs (Ne.symm K.hEjp) K.hpread_j
            K.hEjread hw with h' | h'
          · exact hsp h'
          · exact absurd hEjs (by rw [h']; exact Nat.lt_irrefl _)
        left
        exact ⟨t, other_is_k_or_l ht4 hti htj hi4 hj4 hk hl hij hik hil hjk hjl hkl, id,
          fun x _ => rfl⟩
    | gate q hq =>
        rcases hlow q hq with h | h | h
        · exfalso
          rw [h] at hw
          exact hsH (K.hHonly s hs ((refsGateB_true_iff_reads _ _).2 hw))
        · -- `w = E_i`: its value on the face is that of its other operand
          rw [h]
          have hEiF : (frozen K).getD K.Ei GATE_DEFAULT = c.getD K.Ei GATE_DEFAULT :=
            frozen_getD_ne K K.hEi K.hEip
          have hval : ∀ x, getWire x (runCircuitAux x [] (frozen K)) (Wire.gate K.Ei) =
              evalGate (.xorLike K.ai)
                (getWire x (runCircuitAux x [] (frozen K)) (c.getD K.Ei GATE_DEFAULT).lhs)
                (getWire x (runCircuitAux x [] (frozen K)) (c.getD K.Ei GATE_DEFAULT).rhs) := by
            intro x
            show gateValue (frozen K) x K.Ei = _
            rw [gateValue_self _ (frozen_wf hcan K) (by rw [frozen_length]; exact K.hEi) x,
              hEiF, K.hEifn]
          obtain ⟨eL, eR, ene⟩ := sources_of c hcan K.hEi
          -- the other operand `α` of `E_i`
          obtain ⟨α, hαops, hαsrc, hαi, hαne⟩ : ∃ α : Wire,
              (∀ x, x K.i = false →
                evalGate (.xorLike K.ai)
                  (getWire x (runCircuitAux x [] (frozen K)) (c.getD K.Ei GATE_DEFAULT).lhs)
                  (getWire x (runCircuitAux x [] (frozen K)) (c.getD K.Ei GATE_DEFAULT).rhs) =
                xor (getWire x (runCircuitAux x [] (frozen K)) α) K.ai) ∧
              Source4Before K.Ei α ∧
              ((c.getD K.Ei GATE_DEFAULT).lhs = α ∨ (c.getD K.Ei GATE_DEFAULT).rhs = α) ∧
              α ≠ Wire.inp K.i := by
            rcases K.hEiread with hL | hR'
            · refine ⟨(c.getD K.Ei GATE_DEFAULT).rhs, fun x hx => ?_, eR, Or.inr rfl,
                fun h => ene (hL.trans h.symm)⟩
              rw [hL]
              show xor (xor (x K.i) _) K.ai = _
              rw [hx, Bool.false_xor]
            · refine ⟨(c.getD K.Ei GATE_DEFAULT).lhs, fun x hx => ?_, eL, Or.inl rfl,
                fun h => ene (h.trans hR'.symm)⟩
              rw [hR']
              show xor (xor _ (x K.i)) K.ai = _
              rw [hx, Bool.xor_false]
          cases hαsrc with
          | inp t ht4 =>
              have hti : t ≠ K.i := fun h' => hαne (by rw [h'])
              have htj : t ≠ K.j := by
                intro h'
                rw [h'] at hαi
                rcases reader_eq_of_deg_two c K.hdj K.hp K.hEj K.hEi (Ne.symm K.hEjp)
                  K.hpread_j K.hEjread hαi with h'' | h''
                · exact K.hEip h''
                · exact hEE h''
              left
              exact ⟨t, other_is_k_or_l ht4 hti htj hi4 hj4 hk hl hij hik hil hjk hjl hkl,
                fun b => xor b K.ai,
                fun x hx => by rw [hval x, hαops x hx]; rfl⟩
          | gate q' hq' =>
              rcases hlow q' (Nat.lt_trans hq' hEis) with h' | h' | h'
              · exfalso
                rw [h'] at hαi
                exact K.hEiH (K.hHonly K.Ei K.hEi ((refsGateB_true_iff_reads _ _).2 hαi))
              · exact absurd hq' (by rw [h']; exact Nat.lt_irrefl _)
              · right
                exact ⟨K.ai, fun x hx => by rw [hval x, hαops x hx, h']; rfl⟩
        · right
          rw [h]
          exact ⟨false, fun x _ => by
            show gateValue (frozen K) x K.Ej = xor (gateValue (frozen K) x K.Ej) false
            rw [Bool.xor_false]⟩
  -- every case makes `F` affine on a two-dimensional face
  have hPg : ∀ (P : (Nat → Bool) → Prop) (v : Nat → Bool), P v →
      circuitOutput (frozen K) v =
        xor (ℓ v) (evalGate (.andLike as bs ds) (opL K s v) (opR K s v)) :=
    fun _ v _ => hg v
  rcases hclass _ (Or.inl rfl) with ⟨t, ht, ψ, hψ⟩ | ⟨κ1, h1⟩
  · rcases ht with rfl | rfl
    · exact not_nonAffOn_left_const (P := fun x => x K.i = false ∧ x t = false)
        hℓ hU2 (hPg _) (ψ false) (fun x hx => by
          show getWire x _ _ = _
          rw [hψ x hx.1, hx.2])
        (nonAff_subface_k hcan K hki hkj hli hlj hkl hpop)
    · exact not_nonAffOn_left_const (P := fun x => x K.i = false ∧ x t = false)
        hℓ hU2 (hPg _) (ψ false) (fun x hx => by
          show getWire x _ _ = _
          rw [hψ x hx.1, hx.2])
        (nonAff_subface_l hcan K hki hkj hli hlj hkl hpop)
  · rcases hclass _ (Or.inr rfl) with ⟨t, ht, ψ, hψ⟩ | ⟨κ2, h2⟩
    · rcases ht with rfl | rfl
      · exact not_nonAffOn_right_const (P := fun x => x K.i = false ∧ x t = false)
          hℓ hU1 (hPg _) (ψ false) (fun x hx => by
            show getWire x _ _ = _
            rw [hψ x hx.1, hx.2])
          (nonAff_subface_k hcan K hki hkj hli hlj hkl hpop)
      · exact not_nonAffOn_right_const (P := fun x => x K.i = false ∧ x t = false)
          hℓ hU1 (hPg _) (ψ false) (fun x hx => by
            show getWire x _ _ = _
            rw [hψ x hx.1, hx.2])
          (nonAff_subface_l hcan K hki hkj hli hlj hkl hpop)
    · exact not_nonAffOn_sum_const (P := fun x => x K.i = false)
        hℓ hU1 (hPg _) (xor κ1 κ2) (fun x hx => by
          show xor (getWire x _ _) (getWire x _ _) = _
          rw [h1 x hx, h2 x hx]
          bool_ring)
        (nonAff_face_i hcan K hki hkj hli hlj hkl hpop)

include hcan in

theorem core_B2_impossible (hB2 : K.hc ≠ K.cc) : False := by
  obtain ⟨s, as, bs, ds, ℓ, hs, hsp, hsH, hsfn, _hands, hdec, hℓ, hF⟩ := b2_decomp hcan K hB2
  cases hV : K.V with
  | inp t =>
      exact b2_affine_V_impossible hcan K hB2 hs hsp hsfn hdec hℓ hF (by
        unfold VF; rw [hV]; exact aff_coord t)
  | const b =>
      exact b2_affine_V_impossible hcan K hB2 hs hsp hsfn hdec hℓ hF (by
        unfold VF; rw [hV]; exact aff_const b)
  | gate m =>
      have hsrc := K.hVsrc
      rw [hV] at hsrc
      have hmH : m < K.H := by cases hsrc with | gate _ h => exact h
      have hmF : m < (frozen K).length := by rw [frozen_length]; have := K.hH; omega
      obtain ⟨ℓm, lam, hℓm, hb, he⟩ := hdec m hmF
      cases lam with
      | false =>
          exact b2_affine_V_impossible hcan K hB2 hs hsp hsfn hdec hℓ hF (by
            unfold VF
            rw [hV]
            exact aff_congr hℓm (fun x => by
              show gateValue (frozen K) x m = ℓm x
              have e := he x
              dsimp only at e
              rw [e]
              cases ℓm x <;> rfl))
      | true =>
          have hsm : s ≤ m := by
            apply Classical.byContradiction
            intro h
            have := hb (decide_eq_true (by omega))
            cases this
          exact b2_V_uses_s_impossible hcan K hB2 hs hsp hsH hsfn hdec hℓ hF hV hsm

end B2

/-- **`InputANDNonlinearConsumerImpossible40` holds for every canonical
six-gate `MOD 3 0 4` circuit.** -/
theorem inputANDNonlinearConsumerImpossible40_of_canonical40
    (c : Circuit) (hcan : Canonical40 c) :
    InputANDNonlinearConsumerImpossible40 c := by
  intro hnl
  obtain ⟨K⟩ := exists_core c hcan hnl
  by_cases hB1 : K.hc = K.cc
  · exact core_B1_impossible c hcan K hB1
  · exact core_B2_impossible hcan K hB1

end L4InputANDNonlinearConsumer
