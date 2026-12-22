import KnuthConjecture.Small.KnuthCritTransfer
import KnuthConjecture.Small.KnuthPairRestrict
import KnuthConjecture.Small.KnuthPlusTwo

set_option autoImplicit false
namespace KnuthHeightLemma
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

theorem exists_three_others {c d : Nat} (hc : c < 5) (hd : d < 5) (hcd : c ≠ d) :
    ∃ e1 e2 e3, e1 < 5 ∧ e2 < 5 ∧ e3 < 5 ∧ e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 ∧
      e1 ≠ c ∧ e1 ≠ d ∧ e2 ≠ c ∧ e2 ≠ d ∧ e3 ≠ c ∧ e3 ≠ d := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hcd
    | (refine ⟨0, 1, 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    | (refine ⟨0, 1, 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    | (refine ⟨0, 1, 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    | (refine ⟨0, 2, 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    | (refine ⟨0, 2, 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    | (refine ⟨0, 3, 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    | (refine ⟨1, 2, 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    | (refine ⟨1, 2, 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    | (refine ⟨1, 3, 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    | (refine ⟨2, 3, 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)

/-- `MOD₃^{5,r}` takes the value 1 with any two inputs fixed: the three other
inputs carry weights `w, w + 1, w + 2`. -/
theorem MOD35_true_at (r : Nat) {c d : Nat} (hc : c < 5) (hd : d < 5) (hcd : c ≠ d)
    (vc vd : Bool) : ∃ x : Nat → Bool, x c = vc ∧ x d = vd ∧ MOD 3 r 5 x = true := by
  obtain ⟨e1, e2, e3, he1, he2, _, h12, _, _, h1c, h1d, h2c, h2d, _, _⟩ :=
    exists_three_others hc hd hcd
  let y0 : Nat → Bool := upd (upd (fun _ => false) c vc) d vd
  let y1 : Nat → Bool := upd y0 e1 true
  let y2 : Nat → Bool := upd y1 e2 true
  have hy0c : y0 c = vc := by simp [y0, upd, hcd]
  have hy0d : y0 d = vd := by simp [y0, upd]
  have hy1 : ∀ i, i ≠ e1 → y1 i = y0 i := fun i hi => by simp [y1, upd, hi]
  have hy2 : ∀ i, i ≠ e2 → y2 i = y1 i := fun i hi => by simp [y2, upd, hi]
  have hp1 : popcountBelow 5 y1 = popcountBelow 5 y0 + 1 := by
    have h := popcountBelow_upd_lt 5 e1 he1 true y0
    have : y0 e1 = false := by simp [y0, upd, h1c, h1d]
    rw [this] at h
    simpa using h
  have hp2 : popcountBelow 5 y2 = popcountBelow 5 y1 + 1 := by
    have h := popcountBelow_upd_lt 5 e2 he2 true y1
    have : y1 e2 = false := by rw [hy1 e2 (Ne.symm h12)]; simp [y0, upd, h2c, h2d]
    rw [this] at h
    simpa using h
  have hres : popcountBelow 5 y0 % 3 = r % 3 ∨ popcountBelow 5 y1 % 3 = r % 3 ∨
      popcountBelow 5 y2 % 3 = r % 3 := by omega
  rcases hres with h | h | h
  · exact ⟨y0, hy0c, hy0d, by simp [MOD, h]⟩
  · exact ⟨y1, by rw [hy1 c (Ne.symm h1c)]; exact hy0c, by rw [hy1 d (Ne.symm h1d)]; exact hy0d,
      by simp [MOD, h]⟩
  · exact ⟨y2, by rw [hy2 c (Ne.symm h2c), hy1 c (Ne.symm h1c)]; exact hy0c,
      by rw [hy2 d (Ne.symm h2d), hy1 d (Ne.symm h1d)]; exact hy0d, by simp [MOD, h]⟩

/-- An AND gate takes both values. -/
theorem and_attains (a b cc bb : Bool) : ∃ u v, evalGate (.andLike a b cc) u v = bb := by
  cases a <;> cases b <;> cases cc <;> cases bb <;>
    first
      | exact ⟨false, false, rfl⟩
      | exact ⟨false, true, rfl⟩
      | exact ⟨true, false, rfl⟩
      | exact ⟨true, true, rfl⟩

theorem gateOutDeg_of_gates {c d : Circuit} (σ : Nat → Nat) (hlen : d.length = c.length)
    (hget : ∀ p (hp : p < c.length) (hp' : p < d.length),
      d.get ⟨p, hp'⟩ = relabelGate σ (c.get ⟨p, hp⟩)) (g : Nat) :
    gateOutDeg d g = gateOutDeg c g := by
  unfold gateOutDeg
  rw [hlen]
  congr 1
  apply List.filter_congr
  intro q hq
  have hql := List.mem_range.mp hq
  rw [getD_eq_get_of_lt d q (by omega), getD_eq_get_of_lt c q hql, hget q hql (by omega),
    refsGateB_relabelGate]

/-- **An input XOR is private** in the nine-gate counterexample: a second
reader would make the merge of its inputs a menu witness. -/
theorem inputXor_private (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) {g : Nat}
    (hg : g < C.length) {s : Bool} (hfn : (C.getD g GATE_DEFAULT).fn = .xorLike s) {i j : Nat}
    (hi : i < 5) (hj : j < 5) (hij : i ≠ j)
    (hl : (C.getD g GATE_DEFAULT).lhs = .inp i) (hr : (C.getD g GATE_DEFAULT).rhs = .inp j) :
    gateOutDeg C g ≤ 1 := by
  obtain ⟨σ, d, dmin, dlen, dback, hσi, hσj, dget⟩ :=
    KnuthMixedReaders.exists_pair_last (k := 3) hmin hi hj hij
  have hgd : g < d.length := by omega
  have hget := getD_eq_get_of_lt C g hg GATE_DEFAULT
  have hdg := dget g hg hgd
  rw [← gateOutDeg_of_gates σ dlen dget g]
  refine xor_pair_private (k := 3) (by omega) dmin.wf dmin.computes
    (fun hw => KnuthMixedReaders.five_no_menu r hδ hlen (dback hw)) g hgd s
    (by rw [hdg]; show (C.get ⟨g, hg⟩).fn = _; rw [← hget]; exact hfn) (Or.inl ⟨?_, ?_⟩)
  · rw [hdg]
    show relabelWire σ (C.get ⟨g, hg⟩).lhs = _
    rw [← hget, hl, show Wire.inp 3 = Wire.inp (σ i) by rw [hσi]]
    rfl
  · rw [hdg]
    show relabelWire σ (C.get ⟨g, hg⟩).rhs = _
    rw [← hget, hr, show Wire.inp (3 + 1) = Wire.inp (σ j) by rw [hσj]]
    rfl

theorem xor_value {C : Circuit} (hwf : WFFrom 0 C) {u : Nat} (hu : u < C.length) {s : Bool}
    (hfu : (C.getD u GATE_DEFAULT).fn = .xorLike s) {c d : Nat}
    (hru : KnuthMixedReaders.ReadsPair (C.getD u GATE_DEFAULT) c d) (x : Nat → Bool) :
    (runCircuitAux x [] C).getD u false = xor (xor (x c) (x d)) s := by
  rw [runCircuitAux_getD_self x C hwf u hu, ← getD_eq_get_of_lt C u hu GATE_DEFAULT, hfu]
  rcases hru with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [hl, hr]
    rfl
  · rw [hl, hr]
    show xor (xor (x d) (x c)) s = _
    cases x c <;> cases x d <;> rfl

/-- **Blocked by a gate on two inputs.** If every path from input `z` passes a
chain `S` into the AND `M`, and the blocker `u ∉ S` of `M` takes the blocking
value whenever inputs `c, d` take the values `vc, vd`, then `MOD₃^{5,r}`
vanishes there (`chain_blocked_zero`), which `MOD35_true_at` forbids. -/
theorem input_blocker_false (r : Nat) {C : Circuit} (hwf : WFFrom 0 C)
    (hcomp : ∀ x, circuitOutput C x = MOD 3 r 5 x) (z : Nat) (hz : z < 5) (S : Nat → Prop)
    (M : Nat) (hM : M < C.length) (a b cc bb : Bool)
    (hfn : (C.getD M GATE_DEFAULT).fn = .andLike a b cc) (u : Nat)
    (hbb : ((C.getD M GATE_DEFAULT).lhs = .gate u ∧ bb = a) ∨
      ((C.getD M GATE_DEFAULT).rhs = .gate u ∧ bb = b))
    (hin : ∀ q : Nat, q < C.length →
      ((C.getD q GATE_DEFAULT).lhs = Wire.inp z ∨ (C.getD q GATE_DEFAULT).rhs = Wire.inp z) →
        S q ∨ q = M)
    (hS : ∀ q s : Nat, q < C.length → S s →
      ((C.getD q GATE_DEFAULT).lhs = Wire.gate s ∨ (C.getD q GATE_DEFAULT).rhs = Wire.gate s) →
        S q ∨ q = M)
    (hSu : ¬ S u) (hlast : ¬ S (C.length - 1)) {c d : Nat} (hc : c < 5) (hd : d < 5)
    (hcd : c ≠ d) (vc vd : Bool)
    (hval : ∀ x, x c = vc → x d = vd → (runCircuitAux x [] C).getD u false = bb) : False := by
  obtain ⟨x, hxc, hxd, hmod⟩ := MOD35_true_at r hc hd hcd vc vd
  have h0 := KnuthOutputGuard.chain_blocked_zero 5 r C hwf hcomp z hz S M hM a b cc bb hfn
    (.gate u) hbb hin hS (fun h => Wire.noConfusion h) (fun k hk => by cases hk; exact hSu)
    hlast x (hval x hxc hxd)
  rw [hmod] at h0
  cases h0

/-- **Blocked by a parity**: `input_blocker_false` for `u = x_c ⊕ x_d ⊕ s`. -/
theorem parity_blocker_false (r : Nat) {C : Circuit} (hwf : WFFrom 0 C)
    (hcomp : ∀ x, circuitOutput C x = MOD 3 r 5 x) (z : Nat) (hz : z < 5) (S : Nat → Prop)
    (M : Nat) (hM : M < C.length) (a b cc bb : Bool)
    (hfn : (C.getD M GATE_DEFAULT).fn = .andLike a b cc) (u : Nat)
    (hbb : ((C.getD M GATE_DEFAULT).lhs = .gate u ∧ bb = a) ∨
      ((C.getD M GATE_DEFAULT).rhs = .gate u ∧ bb = b))
    (hin : ∀ q : Nat, q < C.length →
      ((C.getD q GATE_DEFAULT).lhs = Wire.inp z ∨ (C.getD q GATE_DEFAULT).rhs = Wire.inp z) →
        S q ∨ q = M)
    (hS : ∀ q s : Nat, q < C.length → S s →
      ((C.getD q GATE_DEFAULT).lhs = Wire.gate s ∨ (C.getD q GATE_DEFAULT).rhs = Wire.gate s) →
        S q ∨ q = M)
    (hSu : ¬ S u) (hlast : ¬ S (C.length - 1))
    (hu : u < C.length) {s : Bool} (hfu : (C.getD u GATE_DEFAULT).fn = .xorLike s) {c d : Nat}
    (hc : c < 5) (hd : d < 5) (hcd : c ≠ d)
    (hru : KnuthMixedReaders.ReadsPair (C.getD u GATE_DEFAULT) c d) : False :=
  input_blocker_false r hwf hcomp z hz S M hM a b cc bb hfn u hbb hin hS hSu hlast hc hd hcd
    (xor bb s) false (fun x hxc hxd => by
      rw [xor_value hwf hu hfu hru x, hxc, hxd]
      cases bb <;> cases s <;> rfl)

theorem gate_value {c : Circuit} (hwf : WFFrom 0 c) {q : Nat} (hq : q < c.length)
    (x : Nat → Bool) :
    (runCircuitAux x [] c).getD q false =
      evalGate (c.getD q GATE_DEFAULT).fn
        (getWire x (runCircuitAux x [] c) (c.getD q GATE_DEFAULT).lhs)
        (getWire x (runCircuitAux x [] c) (c.getD q GATE_DEFAULT).rhs) := by
  rw [runCircuitAux_getD_self x c hwf q hq, ← getD_eq_get_of_lt c q hq GATE_DEFAULT]

theorem replaceGateAt_getD : ∀ (c : Circuit) (k : Nat) (gd' : GateDef) (q : Nat),
    q < c.length →
      (L4R3ReplaceGateAt.replaceGateAt k gd' c).getD q GATE_DEFAULT =
        if q = k then gd' else c.getD q GATE_DEFAULT
  | [], _, _, _, hq => absurd hq (Nat.not_lt_zero _)
  | _ :: _, 0, _, 0, _ => rfl
  | _ :: _, 0, _, _ + 1, _ => rfl
  | _ :: _, _ + 1, _, 0, _ => rfl
  | _ :: rest, k + 1, gd', q + 1, hq => by
      show (L4R3ReplaceGateAt.replaceGateAt k gd' rest).getD q GATE_DEFAULT = _
      rw [replaceGateAt_getD rest k gd' q (by simpa using hq)]
      by_cases h : q = k
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
        rfl

/-- The AND of `u ⊕ p` and `u ⊕ v ⊕ q` is one AND gate on `u, v`. -/
theorem and_shear (p q γ u v : Bool) :
    evalGate (.andLike p (!(xor p q)) γ) u v = xor ((xor u p) && (xor (xor u v) q)) γ := by
  cases p <;> cases q <;> cases γ <;> cases u <;> cases v <;> rfl

theorem and_shear' (k1 k2 α β γ u v : Bool) :
    evalGate (.andLike (xor k1 α) (!(xor (xor k1 α) (xor k2 β))) γ) u v =
      evalGate (.andLike α β γ) (xor u k1) (xor (xor u v) k2) := by
  rw [and_shear]
  simp only [evalGate, Bool.xor_assoc]

theorem evalGate_and_swap (α β γ u v : Bool) :
    evalGate (.andLike α β γ) u v = evalGate (.andLike β α γ) v u := by
  simp only [evalGate, Bool.and_comm]

/-- Two private input XORs `Q`, `R` whose only reader is the AND gate `H`. -/
structure XorPairUnderAnd (C : Circuit) (Q R H : Nat) : Prop where
  hQ : Q < C.length
  hR : R < C.length
  hH : H < C.length
  xorQ : ∃ s, (C.getD Q GATE_DEFAULT).fn = .xorLike s
  xorR : ∃ s, (C.getD R GATE_DEFAULT).fn = .xorLike s
  andH : ∃ α β γ, (C.getD H GATE_DEFAULT).fn = .andLike α β γ
  ops : ((C.getD H GATE_DEFAULT).lhs = .gate Q ∧ (C.getD H GATE_DEFAULT).rhs = .gate R) ∨
    ((C.getD H GATE_DEFAULT).lhs = .gate R ∧ (C.getD H GATE_DEFAULT).rhs = .gate Q)
  onlyQ : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = H
  onlyR : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) R = true → t = H

theorem getD_ops {C : Circuit} {q : Nat} (hq : q < C.length) :
    (C.getD q GATE_DEFAULT) = C.get ⟨q, hq⟩ := getD_eq_get_of_lt C q hq GATE_DEFAULT

/-- An AND gate `H` over a private input XOR `Q` and a gate `R` read only by
`H`; `R` may be of either kind. -/
structure AndOverPair (C : Circuit) (Q R H : Nat) : Prop where
  hQ : Q < C.length
  hR : R < C.length
  hH : H < C.length
  xorQ : ∃ s, (C.getD Q GATE_DEFAULT).fn = .xorLike s
  andH : ∃ α β γ, (C.getD H GATE_DEFAULT).fn = .andLike α β γ
  ops : ((C.getD H GATE_DEFAULT).lhs = .gate Q ∧ (C.getD H GATE_DEFAULT).rhs = .gate R) ∨
    ((C.getD H GATE_DEFAULT).lhs = .gate R ∧ (C.getD H GATE_DEFAULT).rhs = .gate Q)
  onlyR : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) R = true → t = H

theorem XorPairUnderAnd.toAndOverPair {C : Circuit} {Q R H : Nat}
    (h : XorPairUnderAnd C Q R H) : AndOverPair C Q R H :=
  ⟨h.hQ, h.hR, h.hH, h.xorQ, h.andH, h.ops, h.onlyR⟩

theorem AndOverPair.lt_H {C : Circuit} {Q R H : Nat} (hwf : WFFrom 0 C)
    (h : AndOverPair C Q R H) : Q < H ∧ R < H := by
  constructor
  · apply gate_operand_lt hwf h.hH
    rcases h.ops with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · apply gate_operand_lt hwf h.hH
    rcases h.ops with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr h2
    · exact Or.inl h1

theorem AndOverPair.transport {C D : Circuit} (σ : Nat → Nat) (hlen : D.length = C.length)
    (hget : ∀ p, p < C.length → D.getD p GATE_DEFAULT = relabelGate σ (C.getD p GATE_DEFAULT))
    {Q R H : Nat} (h : AndOverPair C Q R H) : AndOverPair D Q R H := by
  obtain ⟨hQ, hR, hH, ⟨sQ, hfQ⟩, ⟨α, β, γ, hfH⟩, hops, honlyR⟩ := h
  have hgateW : ∀ w k, w = Wire.gate k → relabelWire σ w = .gate k := by
    intro w k hw
    rw [hw]
    rfl
  refine ⟨by omega, by omega, by omega, ⟨sQ, by rw [hget Q hQ]; exact hfQ⟩,
    ⟨α, β, γ, by rw [hget H hH]; exact hfH⟩, ?_, ?_⟩
  · rw [hget H hH]
    rcases hops with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hgateW _ _ h1, hgateW _ _ h2⟩
    · exact Or.inr ⟨hgateW _ _ h1, hgateW _ _ h2⟩
  · intro t ht hread
    rw [hget t (by omega), refsGateB_relabelGate] at hread
    exact honlyR t (by omega) hread

theorem XorPairUnderAnd.lt_H {C : Circuit} {Q R H : Nat} (hwf : WFFrom 0 C)
    (h : XorPairUnderAnd C Q R H) : Q < H ∧ R < H :=
  h.toAndOverPair.lt_H hwf

/-- **§5.2 with the shared private leaf read twice**, at input 4. Fixing
input 4 at the cheap bit turns `H` into an AND of `x_z` and `x_b`; one gate
on these inputs replaces it, `Q` and `R` die, and the other reader of input 4
degenerates: three deletions against threshold 3. -/
theorem intersect_fix_last (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) {Q R H z b : Nat}
    (hcfg : XorPairUnderAnd C Q R H)
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) z 4)
    (hRr : KnuthMixedReaders.ReadsPair (C.getD R GATE_DEFAULT) z b)
    (hz4 : z ≠ 4) (hb4 : b ≠ 4) (hdeg : 2 ≤ inpOutDeg C 4) : False := by
  have hwf := hmin.wf
  obtain ⟨β0, hβ0⟩ := fixThr_delta_zero 5 r hδ
  obtain ⟨sQ, hfQ⟩ := hcfg.xorQ
  obtain ⟨sR, hfR⟩ := hcfg.xorR
  obtain ⟨α, β, γ, hfH⟩ := hcfg.andH
  have hQ := hcfg.hQ
  have hR := hcfg.hR
  have hH := hcfg.hH
  obtain ⟨hQH, hRH⟩ := hcfg.lt_H hwf
  have hQR : Q ≠ R := by
    intro he
    rw [he] at hQr
    rcases hQr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hRr with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h2] at h4; cases h4; exact hb4 rfl
    · rw [h2] at h4; cases h4; exact hz4 rfl
    · rw [h1] at h3; cases h3; exact hz4 rfl
    · rw [h1] at h3; cases h3; exact hb4 rfl
  let c1 := fixInput 4 β0 C
  have hwf1 : WFFrom 0 c1 := WFFrom_fixInput 0 4 β0 C hwf
  have hlen1 : c1.length = C.length := fixInput_length 4 β0 C
  have hcomp1 : ∀ x, circuitOutput c1 x = MOD 3 (r + 2 * bn β0) 4 x := by
    intro x
    rw [circuitOutput_fixInput, hmin.computes, MOD_fixLast]
  have hvQ : ∀ x, (runCircuitAux x [] c1).getD Q false = xor (x z) (xor β0 sQ) := by
    intro x
    rw [gate_value hwf1 (by rw [hlen1]; exact hQ) x, fix4_getD β0 hQ]
    show evalGate (C.getD Q GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 4 β0 (C.getD Q GATE_DEFAULT).lhs))
      (getWire x _ (fixInputWire 4 β0 (C.getD Q GATE_DEFAULT).rhs)) = _
    rw [hfQ]
    rcases hQr with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]
      simp only [fixInputWire, hz4, ite_false, ite_true, getWire, evalGate, Bool.xor_assoc]
    · rw [hl, hr]
      simp only [fixInputWire, hz4, ite_false, ite_true, getWire, evalGate]
      cases x z <;> cases β0 <;> cases sQ <;> rfl
  have hvR : ∀ x, (runCircuitAux x [] c1).getD R false = xor (xor (x z) (x b)) sR := by
    intro x
    rw [gate_value hwf1 (by rw [hlen1]; exact hR) x, fix4_getD β0 hR]
    show evalGate (C.getD R GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 4 β0 (C.getD R GATE_DEFAULT).lhs))
      (getWire x _ (fixInputWire 4 β0 (C.getD R GATE_DEFAULT).rhs)) = _
    rw [hfR]
    rcases hRr with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]
      simp only [fixInputWire, hz4, hb4, ite_false, getWire, evalGate]
    · rw [hl, hr]
      simp only [fixInputWire, hz4, hb4, ite_false, getWire, evalGate]
      cases x z <;> cases x b <;> cases sR <;> rfl
  -- `H` after the fixation is one AND gate on `x_z, x_b`.
  obtain ⟨φ', hφ'⟩ : ∃ φ' : GateFn, ∀ x,
      evalGate φ' (x z) (x b) =
        evalGate (c1.getD H GATE_DEFAULT).fn
          (getWire x (runCircuitAux x [] c1) (c1.getD H GATE_DEFAULT).lhs)
          (getWire x (runCircuitAux x [] c1) (c1.getD H GATE_DEFAULT).rhs) := by
    rw [fix4_getD β0 hH]
    rcases hcfg.ops with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · refine ⟨.andLike (xor (xor β0 sQ) α) (!(xor (xor (xor β0 sQ) α) (xor sR β))) γ,
        fun x => ?_⟩
      show _ = evalGate (C.getD H GATE_DEFAULT).fn
        (getWire x _ (fixInputWire 4 β0 (C.getD H GATE_DEFAULT).lhs))
        (getWire x _ (fixInputWire 4 β0 (C.getD H GATE_DEFAULT).rhs))
      rw [hfH, hl, hr]
      show _ = evalGate (.andLike α β γ) ((runCircuitAux x [] c1).getD Q false)
        ((runCircuitAux x [] c1).getD R false)
      rw [hvQ x, hvR x, and_shear']
    · refine ⟨.andLike (xor (xor β0 sQ) β) (!(xor (xor (xor β0 sQ) β) (xor sR α))) γ,
        fun x => ?_⟩
      show _ = evalGate (C.getD H GATE_DEFAULT).fn
        (getWire x _ (fixInputWire 4 β0 (C.getD H GATE_DEFAULT).lhs))
        (getWire x _ (fixInputWire 4 β0 (C.getD H GATE_DEFAULT).rhs))
      rw [hfH, hl, hr]
      show _ = evalGate (.andLike α β γ) ((runCircuitAux x [] c1).getD R false)
        ((runCircuitAux x [] c1).getD Q false)
      rw [hvQ x, hvR x, evalGate_and_swap α β γ, and_shear']
  let H' : GateDef := { fn := φ', lhs := .inp z, rhs := .inp b }
  let c2 := L4R3ReplaceGateAt.replaceGateAt H H' c1
  have hlen2 : c2.length = C.length := by
    rw [L4R3ReplaceGateAt.replaceGateAt_length, hlen1]
  have hwf2 : WFFrom 0 c2 := L4R3ReplaceGateAt.WF_replaceGateAt c1 hwf1 H H' trivial trivial
  have hcomp2 : ∀ x, circuitOutput c2 x = MOD 3 (r + 2 * bn β0) 4 x := by
    intro x
    rw [L4R3ReplaceGateAt.circuitOutput_replaceGateAt c1 hwf1 H (by omega) H' trivial trivial
      (fun y => hφ' y) x, hcomp1]
  have hget2 : ∀ t, t < C.length → t ≠ H →
      c2.getD t GATE_DEFAULT = fixInputGate 4 β0 (C.getD t GATE_DEFAULT) := by
    intro t ht htH
    rw [replaceGateAt_getD c1 H H' t (by omega), ite_eq_right htH, fix4_getD β0 ht]
  have hdead : ∀ p, (∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) p = true → t = H) →
      ∀ t (ht : t < c2.length),
        ¬ ((c2.get ⟨t, ht⟩).lhs = .gate p ∨ (c2.get ⟨t, ht⟩).rhs = .gate p) := by
    intro p honly t ht hread
    have htC : t < C.length := by omega
    rw [← getD_eq_get_of_lt c2 t ht GATE_DEFAULT] at hread
    by_cases htH : t = H
    · rw [htH, replaceGateAt_getD c1 H H' H (by omega), ite_eq_left rfl] at hread
      rcases hread with h | h <;> cases h
    · rw [hget2 t htC htH] at hread
      apply htH
      apply honly t htC
      rw [← KnuthMenuLemmas.refsGateB_fixInputGate 4 β0 _ p]
      rcases hread with h | h
      · exact KnuthCritical.refsGateB_of_lhs h
      · exact KnuthCritical.refsGateB_of_rhs h
  -- The other reader `q4` of input 4.
  obtain ⟨q4, hq4, hq4Q, hq4r⟩ := KnuthInputAND.other_input_reader (p := Q) hdeg
  rw [← getD_ops hq4] at hq4r
  have hq4R : q4 ≠ R := by
    rintro rfl
    rcases hRr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq4r with h | h
    · rw [h1] at h; cases h; exact hz4 rfl
    · rw [h2] at h; cases h; exact hb4 rfl
    · rw [h1] at h; cases h; exact hb4 rfl
    · rw [h2] at h; cases h; exact hz4 rfl
  have hq4H : q4 ≠ H := by
    rintro rfl
    rcases hcfg.ops with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq4r with h | h
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
  obtain ⟨d', hd'wf, hd'comp, hd'len⟩ := KnuthConstify.shorten_constify
    (MOD3_not_const _ 4 (by omega)) (MOD3_not_proj _ 4 (by omega)) hwf2 hcomp2
    [Q, R] (fun _ => false)
    (fun p hp => by
      refine Or.inr (fun t ht hread => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact (hdead p hcfg.onlyQ t ht hread).elim
      · exact (hdead p hcfg.onlyR t ht hread).elim)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega)
    (by omega)
    (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
    [q4] (by simp; omega)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      refine ⟨by omega, KnuthConstify.constify_degen_const _ hwf2 (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) ?_⟩
      rw [← getD_eq_get_of_lt c2 q (by omega) GATE_DEFAULT, hget2 q hq4 hq4H]
      rcases hq4r with h | h
      · exact Or.inl ⟨β0, by show fixInputWire 4 β0 _ = _; rw [h]; simp [fixInputWire]⟩
      · exact Or.inr ⟨β0, by show fixInputWire 4 β0 _ = _; rw [h]; simp [fixInputWire]⟩)
  have hK := knuthK_fix 4 r β0 (by omega)
  have hK5 : knuthK 5 r = 10 := by simp [knuthK, knuthDelta, hδ]
  simp only [Nat.reduceAdd] at hK
  rw [hβ0, hK5] at hK
  have hlow := kLower_four (r + 2 * bn β0) d' hd'wf hd'comp
  simp only [List.length_cons, List.length_nil] at hd'len
  omega

/-- The configuration survives a relabelling of the inputs. -/
theorem XorPairUnderAnd.transport {C D : Circuit} (σ : Nat → Nat) (hlen : D.length = C.length)
    (hget : ∀ p, p < C.length → D.getD p GATE_DEFAULT = relabelGate σ (C.getD p GATE_DEFAULT))
    {Q R H : Nat} (h : XorPairUnderAnd C Q R H) : XorPairUnderAnd D Q R H := by
  obtain ⟨hQ, hR, hH, ⟨sQ, hfQ⟩, ⟨sR, hfR⟩, ⟨α, β, γ, hfH⟩, hops, honlyQ, honlyR⟩ := h
  have hgateW : ∀ w k, w = Wire.gate k → relabelWire σ w = .gate k := by
    intro w k hw
    rw [hw]
    rfl
  refine ⟨by omega, by omega, by omega, ⟨sQ, by rw [hget Q hQ]; exact hfQ⟩,
    ⟨sR, by rw [hget R hR]; exact hfR⟩, ⟨α, β, γ, by rw [hget H hH]; exact hfH⟩, ?_, ?_, ?_⟩
  · rw [hget H hH]
    rcases hops with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hgateW _ _ h1, hgateW _ _ h2⟩
    · exact Or.inr ⟨hgateW _ _ h1, hgateW _ _ h2⟩
  · intro t ht hread
    rw [hget t (by omega), refsGateB_relabelGate] at hread
    exact honlyQ t (by omega) hread
  · intro t ht hread
    rw [hget t (by omega), refsGateB_relabelGate] at hread
    exact honlyR t (by omega) hread

theorem XorPairUnderAnd.relabel (σ : Nat → Nat) {C : Circuit} {Q R H : Nat}
    (h : XorPairUnderAnd C Q R H) : XorPairUnderAnd (relabel σ C) Q R H :=
  h.transport σ (relabel_length σ C) (fun _ hp => relabel_getD σ hp)

/-- **A leaf read once.** If the leaf `a` of `Q` has no other reader, its
only path `Q → H` is blocked by the parity `R` (`parity_blocker_false`). -/
theorem leaf_once_false (r : Nat) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 5) C)
    {Q R H a e c d : Nat} (hcfg : XorPairUnderAnd C Q R H)
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a e)
    (hRr : KnuthMixedReaders.ReadsPair (C.getD R GATE_DEFAULT) c d)
    (ha : a < 5) (hc : c < 5) (hd : d < 5) (hcd : c ≠ d) (hRQ : R ≠ Q)
    (ha1 : inpOutDeg C a = 1) : False := by
  have hwf := hmin.wf
  obtain ⟨sR, hfR⟩ := hcfg.xorR
  obtain ⟨α, β, γ, hfH⟩ := hcfg.andH
  obtain ⟨hQH, _⟩ := hcfg.lt_H hwf
  obtain ⟨bb, hbb⟩ : ∃ bb, ((C.getD H GATE_DEFAULT).lhs = .gate R ∧ bb = α) ∨
      ((C.getD H GATE_DEFAULT).rhs = .gate R ∧ bb = β) := by
    rcases hcfg.ops with ⟨_, h⟩ | ⟨h, _⟩
    · exact ⟨β, Or.inr ⟨h, rfl⟩⟩
    · exact ⟨α, Or.inl ⟨h, rfl⟩⟩
  exact parity_blocker_false r hwf hmin.computes a ha (fun q => q = Q) H hcfg.hH α β γ bb hfH R
    hbb
    (fun q hq hread => by
      left
      apply Classical.byContradiction
      intro hqQ
      have := KnuthInputAND.only_reader_getD ha1 hcfg.hQ hQr.reads_left q hq hqQ
      rw [refsInpB_of_reads hread] at this
      cases this)
    (fun q s hq hs hread => by
      right
      rw [hs] at hread
      exact hcfg.onlyQ q hq (by
        rcases hread with h | h
        · exact KnuthCritical.refsGateB_of_lhs h
        · exact KnuthCritical.refsGateB_of_rhs h))
    hRQ (by have := hcfg.hH; omega) hcfg.hR hfR hc hd hcd hRr

/-- **§5.2.** Two private input XORs sharing exactly one input, under one AND,
are impossible. If the unshared leaf `a` of `Q` is read once,
`leaf_once_false` applies; otherwise move it onto input 4 and apply
`intersect_fix_last`. -/
theorem no_intersecting_pair (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) {Q R H z a b : Nat}
    (hcfg : XorPairUnderAnd C Q R H)
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) z a)
    (hRr : KnuthMixedReaders.ReadsPair (C.getD R GATE_DEFAULT) z b)
    (hz : z < 5) (ha : a < 5) (hb : b < 5) (hza : z ≠ a) (hzb : z ≠ b) (hab : a ≠ b) : False := by
  have hwf := hmin.wf
  by_cases ha2 : 2 ≤ inpOutDeg C a
  · let σ := swapIdx a 4
    have hwf' : WFFrom 0 (relabel σ C) := WFFrom_relabel σ 0 C hwf
    have hmin' : LengthMinimalFor (MOD 3 r 5) (relabel σ C) :=
      lengthMinimalFor_of_same_length hmin hwf'
        (computes_swap r 5 a 4 ha (by omega) C hmin.computes) (relabel_length σ C)
    have hσa : σ a = 4 := swapIdx_self a 4
    have hQr' : KnuthMixedReaders.ReadsPair ((relabel σ C).getD Q GATE_DEFAULT) (σ z) 4 := by
      rw [relabel_getD σ hcfg.hQ, ← hσa]
      exact hQr.relabel σ
    have hRr' : KnuthMixedReaders.ReadsPair ((relabel σ C).getD R GATE_DEFAULT) (σ z) (σ b) := by
      rw [relabel_getD σ hcfg.hR]
      exact hRr.relabel σ
    exact intersect_fix_last r hδ hmin' (by rw [relabel_length]; exact hlen) (hcfg.relabel σ)
      hQr' hRr' (fun h => hza ((swapIdx_eq_right a 4 z).mp h))
      (fun h => hab ((swapIdx_eq_right a 4 b).mp h).symm)
      (by rw [inpOutDeg_swap]; exact ha2)
  · have ha1 : inpOutDeg C a = 1 := by
      have := inputs_live_of_lengthMinimal hmin (MOD3_profile r 5 (by omega)) a ha
      omega
    have hRQ : R ≠ Q := by
      intro he
      rw [he] at hRr
      rcases hQr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hRr with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h2] at h4; cases h4; exact hab rfl
      · rw [h2] at h4; cases h4; exact hza rfl
      · rw [h1] at h3; cases h3; exact hza rfl
      · rw [h1] at h3; cases h3; exact hab rfl
    exact leaf_once_false r hmin hcfg hQr.symm hRr ha hz hb hzb hRQ ha1

theorem fix2_getD {C : Circuit} (b1 b2 : Bool) {q : Nat} (hq : q < C.length) :
    (KnuthPairRestrict.fix2 3 b1 b2 C).getD q GATE_DEFAULT =
      fixInputGate 3 b2 (fixInputGate 4 b1 (C.getD q GATE_DEFAULT)) := by
  show ((C.map (fixInputGate 4 b1)).map (fixInputGate 3 b2)).getD q GATE_DEFAULT = _
  rw [getD_map_gate _ _ (by simpa using hq), getD_map_gate _ C hq]

theorem fix2_refsGateB {C : Circuit} (b1 b2 : Bool) {q : Nat} (hq : q < C.length) (k : Nat) :
    refsGateB ((KnuthPairRestrict.fix2 3 b1 b2 C).getD q GATE_DEFAULT) k =
      refsGateB (C.getD q GATE_DEFAULT) k := by
  rw [fix2_getD b1 b2 hq, KnuthMenuLemmas.refsGateB_fixInputGate,
    KnuthMenuLemmas.refsGateB_fixInputGate]

theorem fix2_inp_const (b1 b2 : Bool) {i : Nat} (hi : i = 3 ∨ i = 4) :
    ∃ b, fixInputWire 3 b2 (fixInputWire 4 b1 (.inp i)) = .const b := by
  rcases hi with rfl | rfl
  · exact ⟨b2, by simp [fixInputWire]⟩
  · exact ⟨b1, by simp [fixInputWire]⟩

/-- A reader of a fixed input has a constant operand after `fix2`. -/
theorem fix2_const_operand {C : Circuit} (b1 b2 : Bool) {q i : Nat} (hq : q < C.length)
    (hi : i = 3 ∨ i = 4)
    (hr : (C.getD q GATE_DEFAULT).lhs = .inp i ∨ (C.getD q GATE_DEFAULT).rhs = .inp i) :
    (∃ b, ((KnuthPairRestrict.fix2 3 b1 b2 C).get ⟨q, by simpa using hq⟩).lhs = .const b) ∨
      (∃ b, ((KnuthPairRestrict.fix2 3 b1 b2 C).get ⟨q, by simpa using hq⟩).rhs = .const b) := by
  rw [← getD_eq_get_of_lt (KnuthPairRestrict.fix2 3 b1 b2 C) q (by simpa using hq) GATE_DEFAULT,
    fix2_getD b1 b2 hq]
  obtain ⟨b, hb⟩ := fix2_inp_const b1 b2 hi
  rcases hr with h | h
  · exact Or.inl ⟨b, by show fixInputWire 3 b2 (fixInputWire 4 b1 _) = _; rw [h]; exact hb⟩
  · exact Or.inr ⟨b, by show fixInputWire 3 b2 (fixInputWire 4 b1 _) = _; rw [h]; exact hb⟩

/-- A gate with two constant operands is constant. -/
theorem const_of_operands {c : Circuit} (hwf : WFFrom 0 c) {t : Nat} (ht : t < c.length)
    {vl vr : Bool}
    (hl : ∀ x, getWire x (runCircuitAux x [] c) (c.getD t GATE_DEFAULT).lhs = vl)
    (hr : ∀ x, getWire x (runCircuitAux x [] c) (c.getD t GATE_DEFAULT).rhs = vr) :
    ∀ x, (runCircuitAux x [] c).getD t false = evalGate (c.getD t GATE_DEFAULT).fn vl vr := by
  intro x
  rw [gate_value hwf ht x, hl x, hr x]

/-- A reader of a fixed input and of a constant gate is constant after `fix2`. -/
theorem fix2_reader_const {C : Circuit} (hwf : WFFrom 0 C) (b1 b2 : Bool) {k t i : Nat}
    (ht : t < C.length) (hi : i = 3 ∨ i = 4)
    (htk : refsGateB (C.getD t GATE_DEFAULT) k = true)
    (hti : refsInpB (C.getD t GATE_DEFAULT) i = true) {v : Bool}
    (hv : ∀ x, (runCircuitAux x [] (KnuthPairRestrict.fix2 3 b1 b2 C)).getD k false = v) :
    ∃ v', ∀ x, (runCircuitAux x [] (KnuthPairRestrict.fix2 3 b1 b2 C)).getD t false = v' := by
  have hwf1 := KnuthPairRestrict.WFFrom_fix2 3 b1 b2 C hwf
  have ht1 : t < (KnuthPairRestrict.fix2 3 b1 b2 C).length := by simpa using ht
  obtain ⟨b, hb⟩ := fix2_inp_const b1 b2 hi
  have hgw : ∀ w, w = Wire.gate k → ∀ x,
      getWire x (runCircuitAux x [] (KnuthPairRestrict.fix2 3 b1 b2 C))
        (fixInputWire 3 b2 (fixInputWire 4 b1 w)) = v := by
    intro w hw x
    rw [hw]
    exact hv x
  have hiw : ∀ w, w = Wire.inp i → ∀ x,
      getWire x (runCircuitAux x [] (KnuthPairRestrict.fix2 3 b1 b2 C))
        (fixInputWire 3 b2 (fixInputWire 4 b1 w)) = b := by
    intro w hw x
    rw [hw, hb]
    rfl
  rcases reads_of_refsGateB htk with hk | hk <;> rcases reads_of_refsInpB hti with hj | hj
  · rw [hk] at hj
    cases hj
  · exact ⟨_, const_of_operands hwf1 ht1 (by rw [fix2_getD b1 b2 ht]; exact hgw _ hk)
      (by rw [fix2_getD b1 b2 ht]; exact hiw _ hj)⟩
  · exact ⟨_, const_of_operands hwf1 ht1 (by rw [fix2_getD b1 b2 ht]; exact hiw _ hj)
      (by rw [fix2_getD b1 b2 ht]; exact hgw _ hk)⟩
  · rw [hk] at hj
    cases hj

theorem fix2_const_not_last {r : Nat} {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 5) C)
    (b1 b2 : Bool) {k : Nat} (hk : k < C.length) {v : Bool}
    (hv : ∀ x, (runCircuitAux x [] (KnuthPairRestrict.fix2 3 b1 b2 C)).getD k false = v) :
    k + 1 < C.length := by
  apply Nat.lt_of_le_of_ne (by omega)
  intro he
  obtain ⟨x, hx⟩ := MOD3_not_const (r + 2 * bn b1 + 2 * bn b2) 3 (by omega) v
  apply hx
  rw [← KnuthPairRestrict.fix2_computes (k := 3) hmin.computes b1 b2 x,
    output_eq_getD_last _ x (by simp; omega), KnuthPairRestrict.fix2_length,
    show C.length - 1 = k by omega]
  exact hv x

/-- **Exit after a pair fixation.** Constant propagation from a constant gate
through readers of the fixed inputs reaches a gate that reads a constant gate
and neither fixed input. -/
theorem exit_of_const2 {r : Nat} {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 5) C)
    (b1 b2 : Bool) :
    ∀ fuel k, C.length - k ≤ fuel → k < C.length →
      (∃ v, ∀ x, (runCircuitAux x [] (KnuthPairRestrict.fix2 3 b1 b2 C)).getD k false = v) →
      ∃ t k', k ≤ k' ∧ k' < t ∧ t < C.length ∧
        refsGateB (C.getD t GATE_DEFAULT) k' = true ∧
        (∃ v, ∀ x, (runCircuitAux x [] (KnuthPairRestrict.fix2 3 b1 b2 C)).getD k' false = v) ∧
        refsInpB (C.getD t GATE_DEFAULT) 3 = false ∧ refsInpB (C.getD t GATE_DEFAULT) 4 = false
  | 0, k, hf, hk, _ => by omega
  | fuel + 1, k, hf, hk, ⟨v, hv⟩ => by
      have hwf := hmin.wf
      have hint := fix2_const_not_last hmin b1 b2 hk hv
      obtain ⟨t, ht, htk⟩ := exists_reader_of_pos (gates_live_of_lengthMinimal hmin k hint)
      have hkt : k < t := gate_operand_lt hwf ht (reads_of_refsGateB htk)
      have step : ∀ i, i = 3 ∨ i = 4 → refsInpB (C.getD t GATE_DEFAULT) i = true →
          ∃ t k', k ≤ k' ∧ k' < t ∧ t < C.length ∧
            refsGateB (C.getD t GATE_DEFAULT) k' = true ∧
            (∃ v, ∀ x, (runCircuitAux x [] (KnuthPairRestrict.fix2 3 b1 b2 C)).getD k' false = v) ∧
            refsInpB (C.getD t GATE_DEFAULT) 3 = false ∧
            refsInpB (C.getD t GATE_DEFAULT) 4 = false := by
        intro i hi hti
        obtain ⟨t', k', hk', ht'k', ht', hr', hc', h3', h4'⟩ := exit_of_const2 hmin b1 b2 fuel t
          (by omega) ht (fix2_reader_const hwf b1 b2 ht hi htk hti hv)
        exact ⟨t', k', by omega, ht'k', ht', hr', hc', h3', h4'⟩
      by_cases h3 : refsInpB (C.getD t GATE_DEFAULT) 3 = true
      · exact step 3 (Or.inl rfl) h3
      by_cases h4 : refsInpB (C.getD t GATE_DEFAULT) 4 = true
      · exact step 4 (Or.inr rfl) h4
      exact ⟨t, k, Nat.le_refl k, hkt, ht, htk, ⟨v, hv⟩, by simpa using h3, by simpa using h4⟩

/-- A kept gate reading a kept constant gate degenerates after constification. -/
theorem constify_degen_reads_const {P : List Nat} {val : Nat → Bool} {c : Circuit}
    (hwf : WFFrom 0 c) (hP : KnuthConstify.Admissible P val c) {k t : Nat} (hk : k < c.length)
    (hkeep : KnuthConstify.Keep P val c k) {v : Bool}
    (hv : ∀ x, (runCircuitAux x [] c).getD k false = v) (ht : t < c.length) (htP : t ∉ P)
    (hread : (c.get ⟨t, ht⟩).lhs = .gate k ∨ (c.get ⟨t, ht⟩).rhs = .gate k) :
    DegenAllX (KnuthConstify.constify P val c) t := by
  apply cascade_degenAllX _ (KnuthConstify.WFFrom_constify P val c hwf) k v
    (fun x => by rw [KnuthConstify.constify_values hwf hP x k hk hkeep]; exact hv x) t
    (by simpa using ht)
  rw [KnuthConstify.constify_get_not_mem val c ht htP]
  exact hread

/-- **§5.3 with the pair of `Q` at inputs `3, 4`.** Fixing `x₄ = 1, x₃ = 0`
gives `Q` the value blocking `H` (`input_xor_reader_not_blocked`). `H` and the
dead `R` are constified; `Q`, the second readers `S₃, S₄` of the fixed inputs
and the exit of the constant chain from `H` degenerate: six deletions against
`K(5,r) - K(3,r+2) = 6`. The kind of `R` does not matter (§7.3 uses an input
AND). -/
theorem disjoint_fix_last (r : Nat) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hno : ¬ MenuWitness 5 r C) {Q R H S3 S4 : Nat}
    (hcfg : AndOverPair C Q R H)
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) 3 4) (hQR : Q ≠ R)
    (hS3 : S3 < C.length)
    (hS3r : (C.getD S3 GATE_DEFAULT).lhs = .inp 3 ∨ (C.getD S3 GATE_DEFAULT).rhs = .inp 3)
    (hS4 : S4 < C.length)
    (hS4r : (C.getD S4 GATE_DEFAULT).lhs = .inp 4 ∨ (C.getD S4 GATE_DEFAULT).rhs = .inp 4)
    (hS3Q : S3 ≠ Q) (hS4Q : S4 ≠ Q) (hS34 : S3 ≠ S4) (hS3R : S3 ≠ R) (hS4R : S4 ≠ R) :
    False := by
  have hwf := hmin.wf
  obtain ⟨sQ, hfQ⟩ := hcfg.xorQ
  obtain ⟨α, β, γ, hfH⟩ := hcfg.andH
  have hQ := hcfg.hQ
  have hH := hcfg.hH
  obtain ⟨hQH, hRH⟩ := hcfg.lt_H hwf
  obtain ⟨bb, hbb⟩ : ∃ bb, ((C.getD H GATE_DEFAULT).lhs = .gate Q ∧ bb = α) ∨
      ((C.getD H GATE_DEFAULT).rhs = .gate Q ∧ bb = β) := by
    rcases hcfg.ops with ⟨h, _⟩ | ⟨_, h⟩
    · exact ⟨α, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨β, Or.inr ⟨h, rfl⟩⟩
  have hsb : sQ ≠ bb := by
    intro he
    refine KnuthMixedReaders.input_xor_reader_not_blocked (k := 3) (by omega) hmin hno
      (i := 3) (j := 4) (by omega) (by omega) (by omega) hQ sQ
      (by rw [← getD_ops hQ]; exact hfQ) (by rw [← getD_ops hQ]; exact hQr) H hH α β γ
      (by rw [← getD_ops hH]; exact hfH) ?_
    rw [← getD_ops hH]
    rcases hbb with ⟨h, hb⟩ | ⟨h, hb⟩
    · exact Or.inl ⟨h, he.trans hb⟩
    · exact Or.inr ⟨h, he.trans hb⟩
  -- Fix `x₄ := 1`, `x₃ := 0`.
  let c1 := KnuthPairRestrict.fix2 3 true false C
  have hwf1 : WFFrom 0 c1 := KnuthPairRestrict.WFFrom_fix2 3 true false C hwf
  have hlen1 : c1.length = C.length := KnuthPairRestrict.fix2_length 3 true false C
  have e3 : fixInputWire 3 false (fixInputWire 4 true (.inp 3)) = .const false := by
    simp [fixInputWire]
  have e4 : fixInputWire 3 false (fixInputWire 4 true (.inp 4)) = .const true := by
    simp [fixInputWire]
  have hvQ : ∀ x, (runCircuitAux x [] c1).getD Q false = bb := by
    intro x
    rw [gate_value hwf1 (by omega) x, fix2_getD true false hQ]
    show evalGate (C.getD Q GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 3 false (fixInputWire 4 true (C.getD Q GATE_DEFAULT).lhs)))
      (getWire x _ (fixInputWire 3 false (fixInputWire 4 true (C.getD Q GATE_DEFAULT).rhs))) = _
    rw [hfQ]
    revert hsb
    rcases hQr with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr, e3, e4] <;>
      cases sQ <;> cases bb <;> intro hsb <;> first | rfl | exact absurd rfl hsb
  have hvH : ∀ x, (runCircuitAux x [] c1).getD H false = γ := by
    intro x
    rw [gate_value hwf1 (by omega) x, fix2_getD true false hH]
    show evalGate (C.getD H GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 3 false (fixInputWire 4 true (C.getD H GATE_DEFAULT).lhs)))
      (getWire x _ (fixInputWire 3 false (fixInputWire 4 true (C.getD H GATE_DEFAULT).rhs))) = _
    rw [hfH]
    rcases hbb with ⟨h, hb⟩ | ⟨h, hb⟩
    · rw [h]
      show evalGate _ ((runCircuitAux x [] c1).getD Q false) _ = _
      rw [hvQ x, hb]
      simp [evalGate]
    · rw [h]
      show evalGate _ _ ((runCircuitAux x [] c1).getD Q false) = _
      rw [hvQ x, hb]
      simp [evalGate]
  have hHlast : H + 1 < C.length := fix2_const_not_last hmin true false hH hvH
  obtain ⟨E, k', hHk', hk'E, hE, hEk', ⟨v', hv'⟩, hE3, hE4⟩ :=
    exit_of_const2 hmin true false C.length H (by omega) hH ⟨γ, hvH⟩
  -- Constify `H` and the dead `R`.
  let val : Nat → Bool := fun _ => γ
  have hP : KnuthConstify.Admissible [H, R] val c1 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · rw [hp]
      exact Or.inl hvH
    · refine Or.inr (fun q hq hread => ?_)
      have hqC : q < C.length := by omega
      have hq' : refsGateB (c1.getD q GATE_DEFAULT) p = true := by
        rw [getD_eq_get_of_lt c1 q hq]
        rcases hread with h | h
        · exact KnuthCritical.refsGateB_of_lhs h
        · exact KnuthCritical.refsGateB_of_rhs h
      rw [fix2_refsGateB true false hqC, hp] at hq'
      rw [hcfg.onlyR q hqC hq']
      simp
  have hkeep : KnuthConstify.Keep [H, R] val c1 k' := by
    by_cases hk'H : k' = H
    · right
      intro x
      rw [hk'H]
      exact hvH x
    · left
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hk'H, by omega⟩
  -- Distinct positions.
  have hQ3 : refsInpB (C.getD Q GATE_DEFAULT) 3 = true := refsInpB_of_reads hQr.reads_left
  have hS33 : refsInpB (C.getD S3 GATE_DEFAULT) 3 = true := refsInpB_of_reads hS3r
  have hS44 : refsInpB (C.getD S4 GATE_DEFAULT) 4 = true := refsInpB_of_reads hS4r
  have hHinp : ∀ i, ¬ ((C.getD H GATE_DEFAULT).lhs = .inp i ∨
      (C.getD H GATE_DEFAULT).rhs = .inp i) := by
    intro i hi
    rcases hcfg.ops with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hi with h | h
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
  have hHS3 : H ≠ S3 := fun he => hHinp 3 (by rw [he]; exact hS3r)
  have hHS4 : H ≠ S4 := fun he => hHinp 4 (by rw [he]; exact hS4r)
  have hQE : Q ≠ E := fun he => by rw [he, hE3] at hQ3; cases hQ3
  have hS3E : S3 ≠ E := fun he => by rw [he, hE3] at hS33; cases hS33
  have hS4E : S4 ≠ E := fun he => by rw [he, hE4] at hS44; cases hS44
  have hK : knuthK (3 + 2) r ≤ 2 + 4 + knuthK 3 (r + 2 * bn true + 2 * bn false) := by
    have e1 : bn true = 1 := rfl
    have e0 : bn false = 0 := rfl
    rw [e1, e0]
    unfold knuthK knuthDelta
    split <;> split <;> omega
  refine hno (KnuthPairRestrict.fix2_constify_witness (k := 3) (by omega) hwf hmin.computes
    true false [H, R] val hP (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      omega) (by omega)
    (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
    [Q, S3, S4, E] (by simp; omega) (fun q hq => ?_)
    (by simp only [List.length_cons, List.length_nil]; omega))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  have hnP : ∀ q, q ≠ H → q ≠ R → q ∉ [H, R] := by
    intro q h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h1, h2⟩
  rcases hq with rfl | rfl | rfl | rfl
  · refine ⟨hQ, KnuthConstify.constify_degen_const val hwf1 (by omega)
      (hnP _ (by omega) hQR) ?_⟩
    exact fix2_const_operand true false hQ (Or.inl rfl) hQr.reads_left
  · refine ⟨hS3, KnuthConstify.constify_degen_const val hwf1 (by omega)
      (hnP _ (Ne.symm hHS3) hS3R) ?_⟩
    exact fix2_const_operand true false hS3 (Or.inl rfl) hS3r
  · refine ⟨hS4, KnuthConstify.constify_degen_const val hwf1 (by omega)
      (hnP _ (Ne.symm hHS4) hS4R) ?_⟩
    exact fix2_const_operand true false hS4 (Or.inr rfl) hS4r
  · refine ⟨hE, constify_degen_reads_const hwf1 hP (by omega) hkeep hv' (by omega)
      (hnP _ (by omega) (by omega)) ?_⟩
    have := fix2_refsGateB true false hE k'
    rw [hEk'] at this
    rw [← getD_eq_get_of_lt c1 q (by omega)]
    exact reads_of_refsGateB this

/-- **§5.3.** Two private input XORs on disjoint pairs under one AND are
impossible. Each leaf of `Q` is read twice (`leaf_once_false`), the second
readers differ (`five_pair_readers_false`), and after moving the pair of `Q`
onto inputs `3, 4` `disjoint_fix_last` applies. -/
theorem no_disjoint_pair (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) {Q R H a b c d : Nat}
    (hcfg : XorPairUnderAnd C Q R H)
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b)
    (hRr : KnuthMixedReaders.ReadsPair (C.getD R GATE_DEFAULT) c d)
    (ha : a < 5) (hb : b < 5) (hc : c < 5) (hd : d < 5) (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : False := by
  have hprof := MOD3_profile r 5 (by omega)
  have hRnot : ∀ i, (i = a ∨ i = b) → ¬ ((C.getD R GATE_DEFAULT).lhs = .inp i ∨
      (C.getD R GATE_DEFAULT).rhs = .inp i) := by
    intro i hi hread
    rcases hRr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hread with h | h
    · rw [h1] at h; cases h; omega
    · rw [h2] at h; cases h; omega
    · rw [h1] at h; cases h; omega
    · rw [h2] at h; cases h; omega
  have hRQ : R ≠ Q := by
    intro he
    apply hRnot a (Or.inl rfl)
    rw [he]
    exact hQr.reads_left
  have deg2 : ∀ i e, KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) i e → i < 5 →
      2 ≤ inpOutDeg C i := by
    intro i e hQi hi
    apply Classical.byContradiction
    intro h2
    have := inputs_live_of_lengthMinimal hmin hprof i hi
    exact leaf_once_false r hmin hcfg hQi hRr hi hc hd hcd hRQ (by omega)
  obtain ⟨Sa, hSa, hSaQ, hSar⟩ := KnuthInputAND.other_input_reader (p := Q) (deg2 a b hQr ha)
  obtain ⟨Sb, hSb, hSbQ, hSbr⟩ :=
    KnuthInputAND.other_input_reader (p := Q) (deg2 b a hQr.symm hb)
  rw [← getD_ops hSa] at hSar
  rw [← getD_ops hSb] at hSbr
  have hSab : Sa ≠ Sb := by
    intro he
    rw [← he] at hSbr
    have hpair : KnuthMixedReaders.ReadsPair (C.getD Sa GATE_DEFAULT) a b := by
      rcases hSar with h1 | h1 <;> rcases hSbr with h2 | h2
      · rw [h1] at h2; cases h2; exact absurd rfl hab
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · rw [h1] at h2; cases h2; exact absurd rfl hab
    exact KnuthMixedReaders.five_pair_readers_false r hδ C hmin hlen ha hb hab hcfg.hQ hSa
      (Ne.symm hSaQ) (by rw [← getD_ops hcfg.hQ]; exact hQr) (by rw [← getD_ops hSa]; exact hpair)
  have hSaR : Sa ≠ R := fun he => hRnot a (Or.inl rfl) (by rw [← he]; exact hSar)
  have hSbR : Sb ≠ R := fun he => hRnot b (Or.inr rfl) (by rw [← he]; exact hSbr)
  obtain ⟨σ, D, dmin, dlen, dback, hσa, hσb, dget⟩ :=
    KnuthMixedReaders.exists_pair_last (k := 3) hmin (by omega : a < 3 + 2)
      (by omega : b < 3 + 2) hab
  have hσb4 : σ b = 4 := hσb
  have hgetD : ∀ p, p < C.length →
      D.getD p GATE_DEFAULT = relabelGate σ (C.getD p GATE_DEFAULT) := by
    intro p hp
    rw [getD_eq_get_of_lt D p (by omega), getD_eq_get_of_lt C p hp, dget p hp (by omega)]
  have hQD : KnuthMixedReaders.ReadsPair (D.getD Q GATE_DEFAULT) 3 4 := by
    rw [hgetD Q hcfg.hQ]
    have := hQr.relabel σ
    rwa [hσa, hσb4] at this
  exact disjoint_fix_last r dmin (fun hw => KnuthMixedReaders.five_no_menu r hδ hlen (dback hw))
    (hcfg.toAndOverPair.transport σ dlen hgetD) hQD (Ne.symm hRQ) (by omega)
    (by rw [hgetD Sa hSa]; exact KnuthMixedReaders.relabel_reads_inp hσa hSar) (by omega)
    (by rw [hgetD Sb hSb]; exact KnuthMixedReaders.relabel_reads_inp hσb4 hSbr)
    hSaQ hSbQ hSab hSaR hSbR

theorem farthest_not_last {f : (Nat → Bool) → Bool} {C : Circuit} (hmin : LengthMinimalFor f C)
    (h2 : 2 ≤ C.length) {G : Nat}
    (hmax : ∀ q, q < C.length → KnuthHeight.height C q ≤ KnuthHeight.height C G) :
    G + 1 < C.length := by
  have hwf := hmin.wf
  obtain ⟨t, ht, htr⟩ := exists_reader_of_pos (gates_live_of_lengthMinimal hmin 0 (by omega))
  have h0 := KnuthHeight.height_reader hwf (List.mem_filter.mpr ⟨List.mem_range.mpr ht, htr⟩)
  have hG0 := hmax 0 (by omega)
  apply Classical.byContradiction
  intro hlast
  have hnil : gateReaders C G = [] := by
    cases hl : gateReaders C G with
    | nil => rfl
    | cons u us =>
        have hu : u ∈ gateReaders C G := by rw [hl]; exact List.mem_cons_self
        have := KnuthHeight.gt_of_mem_gateReaders hwf hu
        have := (mem_gateReaders hu).1
        omega
  have := KnuthHeight.height_eq hwf (by omega) G
  rw [hnil] at this
  simp [KnuthHeight.maxOf] at this
  omega

/-- Operands of a gate reading no gate: two distinct inputs below 5. -/
theorem input_operands (r : Nat) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 5) C)
    {g : Nat} (hg : g < C.length)
    (hng : ∀ k, ¬ ((C.get ⟨g, hg⟩).lhs = .gate k ∨ (C.get ⟨g, hg⟩).rhs = .gate k)) :
    ∃ i j, i < 5 ∧ j < 5 ∧ i ≠ j ∧ (C.getD g GATE_DEFAULT).lhs = .inp i ∧
      (C.getD g GATE_DEFAULT).rhs = .inp j := by
  have hprof := MOD3_profile r 5 (by omega)
  have hnc := no_const_operand_of_lengthMinimal hmin hprof hg
  have hops := no_extra_input_operand_of_lengthMinimal hmin hprof hg
  have hnd := no_duplicate_operand_of_lengthMinimal hmin hprof hg
  rw [getD_ops hg]
  obtain ⟨wl, hl⟩ : ∃ w, (C.get ⟨g, hg⟩).lhs = w := ⟨_, rfl⟩
  obtain ⟨wr, hr⟩ : ∃ w, (C.get ⟨g, hg⟩).rhs = w := ⟨_, rfl⟩
  cases wl with
  | const b0 => exact (hnc (Or.inl ⟨b0, hl⟩)).elim
  | gate k => exact (hng k (Or.inl hl)).elim
  | inp i =>
      cases wr with
      | const b0 => exact (hnc (Or.inr ⟨b0, hr⟩)).elim
      | gate k => exact (hng k (Or.inr hr)).elim
      | inp j =>
          exact ⟨i, j, hops.1 i hl, hops.2 j hr, fun h => hnd (by rw [hl, hr, h]), hl, hr⟩

/-- **Lemma §5, reduced.** A nine-gate counterexample without private chains
and private pairs of input XORs forces two private input XORs under one AND,
sharing one input (§5.2) or none (§5.3), provided an input AND gate is neither
the farthest gate (`hAND_far`) nor the second operand of the reader of the
farthest input XOR (`hAND_sib`); both hold vacuously without input AND gates. -/
theorem height_lemma_of (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9)
    (hAND_far : ∀ g, g < C.length → ∀ (a b cc : Bool) (i j : Nat),
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      (C.getD g GATE_DEFAULT).lhs = .inp i → (C.getD g GATE_DEFAULT).rhs = .inp j →
      (∀ q, q < C.length → KnuthHeight.height C q ≤ KnuthHeight.height C g) →
      (∀ q, q < C.length → KnuthHeight.height C q = KnuthHeight.height C g →
        KnuthHeight.IsXorAt C q → KnuthHeight.IsXorAt C g) → False)
    (hAND_sib : ∀ Q R H : Nat, ∀ (s a' b' cc : Bool) (a b i j : Nat),
      Q < C.length → R < C.length → H < C.length →
      (C.getD Q GATE_DEFAULT).fn = .xorLike s →
      KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b → a < 5 → b < 5 → a ≠ b →
      (∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = H) →
      (C.getD R GATE_DEFAULT).fn = .andLike a' b' cc →
      (C.getD R GATE_DEFAULT).lhs = .inp i → (C.getD R GATE_DEFAULT).rhs = .inp j →
      (((C.getD H GATE_DEFAULT).lhs = .gate Q ∧ (C.getD H GATE_DEFAULT).rhs = .gate R) ∨
        ((C.getD H GATE_DEFAULT).lhs = .gate R ∧ (C.getD H GATE_DEFAULT).rhs = .gate Q)) →
      False)
    (hnoChain : ∀ q p a b c, ¬ ChainAt C q p a b c)
    (hnoPair : ∀ p q q' a b c d, PairAt C p q q' →
      KnuthMixedReaders.ReadsPair (C.getD q GATE_DEFAULT) a b →
      KnuthMixedReaders.ReadsPair (C.getD q' GATE_DEFAULT) c d → False)
    (h52 : ∀ Q R H z a b : Nat, XorPairUnderAnd C Q R H →
      KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) z a →
      KnuthMixedReaders.ReadsPair (C.getD R GATE_DEFAULT) z b →
      z < 5 → a < 5 → b < 5 → z ≠ a → z ≠ b → a ≠ b → False)
    (h53 : ∀ Q R H a b c d : Nat, XorPairUnderAnd C Q R H →
      KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b →
      KnuthMixedReaders.ReadsPair (C.getD R GATE_DEFAULT) c d →
      a < 5 → b < 5 → c < 5 → d < 5 → a ≠ b → c ≠ d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d → False) : False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 5 (by omega)
  have hC9 := (KnuthFiveLower.nine_gate_slack r C hmin hlen).1
  have hno := KnuthMixedReaders.five_no_menu r hδ hlen
  -- An input gate that is not AND is an XOR, private.
  have input_xor : ∀ g (hg : g < C.length) (i j : Nat), i < 5 → j < 5 → i ≠ j →
      (C.getD g GATE_DEFAULT).lhs = .inp i → (C.getD g GATE_DEFAULT).rhs = .inp j →
      (∀ a b cc : Bool, (C.getD g GATE_DEFAULT).fn = .andLike a b cc → False) →
      ∃ s, (C.getD g GATE_DEFAULT).fn = .xorLike s ∧ gateOutDeg C g ≤ 1 := by
    intro g hg i j hi hj hij hl hr hnand
    obtain ⟨fg, hfg⟩ : ∃ f, (C.getD g GATE_DEFAULT).fn = f := ⟨_, rfl⟩
    cases fg with
    | andLike a b cc => exact (hnand a b cc hfg).elim
    | xorLike s => exact ⟨s, hfg, inputXor_private r hδ hmin hlen hg hfg hi hj hij hl hr⟩
  -- The farthest gate `Q`.
  obtain ⟨Q, hQ, hmax, hpref⟩ := KnuthHeight.exists_farthest (c := C) (by omega)
  obtain ⟨a, b, ha, hb, hab, hlQ, hrQ⟩ :=
    input_operands r hmin hQ (fun k hk => KnuthHeight.max_height_reads_no_gate hwf hQ hmax k hk)
  obtain ⟨sQ, hfQ, hQdeg⟩ := input_xor Q hQ a b ha hb hab hlQ hrQ
    (fun a' b' cc hf => hAND_far Q hQ a' b' cc a b hf hlQ hrQ hmax hpref)
  have hQint := farthest_not_last hmin (by omega) hmax
  have hQ1 : gateOutDeg C Q = 1 := by
    have := gates_live_of_lengthMinimal hmin Q hQint
    omega
  obtain ⟨H, hH, hHQ⟩ := exists_reader_of_pos (by omega : 0 < gateOutDeg C Q)
  have honlyQ := only_reader (Nat.le_of_eq hQ1) hH hHQ
  have hHmem : H ∈ gateReaders C Q := List.mem_filter.mpr ⟨List.mem_range.mpr hH, hHQ⟩
  have hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b := Or.inl ⟨hlQ, hrQ⟩
  -- The other operand `W` of `H`.
  have hHprof := no_const_operand_of_lengthMinimal hmin hprof hH
  have hHops := no_extra_input_operand_of_lengthMinimal hmin hprof hH
  have hHnd := no_duplicate_operand_of_lengthMinimal hmin hprof hH
  rw [← getD_ops hH] at hHprof hHops hHnd
  obtain ⟨W, hW⟩ : ∃ W, ((C.getD H GATE_DEFAULT).lhs = .gate Q ∧
      (C.getD H GATE_DEFAULT).rhs = W) ∨
      ((C.getD H GATE_DEFAULT).lhs = W ∧ (C.getD H GATE_DEFAULT).rhs = .gate Q) := by
    rcases reads_of_refsGateB hHQ with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨rfl, h⟩⟩
  -- A gate operand `R` of `H` is a private input XOR.
  have gate_W : ∀ R, W = .gate R → ∃ c d sR, R < C.length ∧ c < 5 ∧ d < 5 ∧ c ≠ d ∧
      (C.getD R GATE_DEFAULT).fn = .xorLike sR ∧
      KnuthMixedReaders.ReadsPair (C.getD R GATE_DEFAULT) c d ∧
      ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) R = true → t = H := by
    intro R hR
    have hRH : refsGateB (C.getD H GATE_DEFAULT) R = true := by
      rcases hW with ⟨_, h⟩ | ⟨h, _⟩
      · exact KnuthCritical.refsGateB_of_rhs (h.trans hR)
      · exact KnuthCritical.refsGateB_of_lhs (h.trans hR)
    have hRlt : R < H := gate_operand_lt hwf hH (reads_of_refsGateB hRH)
    have hRl : R < C.length := by omega
    obtain ⟨_, hnog, _⟩ := KnuthHeight.farthest_sibling hwf hmax hpref hQ1 hHmem
      (List.mem_filter.mpr ⟨List.mem_range.mpr hH, hRH⟩) hRl
    obtain ⟨c, d, hc, hd, hcd, hlR, hrR⟩ := input_operands r hmin hRl hnog
    have hops : ((C.getD H GATE_DEFAULT).lhs = .gate Q ∧
        (C.getD H GATE_DEFAULT).rhs = .gate R) ∨
        ((C.getD H GATE_DEFAULT).lhs = .gate R ∧ (C.getD H GATE_DEFAULT).rhs = .gate Q) := by
      rcases hW with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2.trans hR⟩
      · exact Or.inr ⟨h1.trans hR, h2⟩
    obtain ⟨sR, hfR, hRdeg⟩ := input_xor R hRl c d hc hd hcd hlR hrR
      (fun a' b' cc hf => hAND_sib Q R H sQ a' b' cc a b c d hQ hRl hH hfQ hQr ha hb hab
        honlyQ hf hlR hrR hops)
    exact ⟨c, d, sR, hRl, hc, hd, hcd, hfR, Or.inl ⟨hlR, hrR⟩,
      only_reader hRdeg hH hRH⟩
  obtain ⟨fH, hfH⟩ : ∃ f, (C.getD H GATE_DEFAULT).fn = f := ⟨_, rfl⟩
  cases fH with
  | xorLike sH =>
      -- `H` is XOR: a private chain or a private pair.
      cases W with
      | const b0 =>
          rcases hW with ⟨_, h⟩ | ⟨h, _⟩
          · exact hHprof (Or.inr ⟨b0, h⟩)
          · exact hHprof (Or.inl ⟨b0, h⟩)
      | inp z =>
          exact hnoChain Q H a b z ⟨hQ, hH, ⟨sQ, hfQ⟩, hlQ, hrQ, ⟨sH, hfH⟩,
            hW.imp (fun h => h) (fun h => h), honlyQ⟩
      | gate R =>
          obtain ⟨c, d, sR, hRl, _, _, _, hfR, hRr, honlyR⟩ := gate_W R rfl
          rcases hW with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · exact hnoPair H Q R a b c d
              ⟨hH, ⟨sH, hfH⟩, hl, hr, ⟨sQ, hfQ⟩, ⟨sR, hfR⟩, honlyQ, honlyR⟩ hQr hRr
          · exact hnoPair H R Q c d a b
              ⟨hH, ⟨sH, hfH⟩, hl, hr, ⟨sR, hfR⟩, ⟨sQ, hfQ⟩, honlyR, honlyQ⟩ hRr hQr
  | andLike α β γ =>
      cases W with
      | const b0 =>
          rcases hW with ⟨_, h⟩ | ⟨h, _⟩
          · exact hHprof (Or.inr ⟨b0, h⟩)
          · exact hHprof (Or.inl ⟨b0, h⟩)
      | inp z =>
          have hzH : (C.getD H GATE_DEFAULT).lhs = .inp z ∨
              (C.getD H GATE_DEFAULT).rhs = .inp z := by
            rcases hW with ⟨_, h⟩ | ⟨h, _⟩
            · exact Or.inr h
            · exact Or.inl h
          have hz : z < 5 := by
            rcases hzH with h | h
            · exact hHops.1 z h
            · exact hHops.2 z h
          have hQH : Q < H := gate_operand_lt hwf hH (reads_of_refsGateB hHQ)
          -- `z` is a leaf of `Q`: a triangle.
          by_cases hza : z = a
          · subst hza
            exact triangle_impossible hmin hH hQH honlyQ hW (Or.inl ⟨hlQ, hrQ⟩)
          by_cases hzb : z = b
          · subst hzb
            exact triangle_impossible hmin hH hQH honlyQ hW (Or.inr ⟨hlQ, hrQ⟩)
          -- `z` read twice: an AND reader of it has no private operand.
          by_cases hz2 : 2 ≤ inpOutDeg C z
          · exact KnuthDeadOperand.and_reader_operand_shared (m := 4) (by omega) hmin hno z hz hz2
              H hH α β γ (by rw [← getD_ops hH]; exact hfH) (by rw [← getD_ops hH]; exact hzH)
              Q hQ (by rw [← getD_ops hH]; exact reads_of_refsGateB hHQ) hQ1
          -- `z` read once: blocked by the parity `Q`.
          have hz1 : inpOutDeg C z = 1 := by
            have := inputs_live_of_lengthMinimal hmin hprof z hz
            omega
          obtain ⟨bb, hbb⟩ : ∃ bb, ((C.getD H GATE_DEFAULT).lhs = .gate Q ∧ bb = α) ∨
              ((C.getD H GATE_DEFAULT).rhs = .gate Q ∧ bb = β) := by
            rcases hW with ⟨h, _⟩ | ⟨_, h⟩
            · exact ⟨α, Or.inl ⟨h, rfl⟩⟩
            · exact ⟨β, Or.inr ⟨h, rfl⟩⟩
          exact parity_blocker_false r hwf hmin.computes z hz (fun _ => False) H hH α β γ bb hfH Q
            hbb (fun q hq hread => by
              right
              apply Classical.byContradiction
              intro hqH
              have := KnuthInputAND.only_reader_getD hz1 hH hzH q hq hqH
              rw [refsInpB_of_reads hread] at this
              cases this)
            (fun _ _ _ hs _ => hs.elim) id id hQ hfQ ha hb hab hQr
      | gate R =>
          obtain ⟨c, d, sR, hRl, hc, hd, hcd, hfR, hRr, honlyR⟩ := gate_W R rfl
          have hcfg : XorPairUnderAnd C Q R H := ⟨hQ, hRl, hH, ⟨sQ, hfQ⟩, ⟨sR, hfR⟩,
            ⟨α, β, γ, hfH⟩, hW, honlyQ, honlyR⟩
          have hQR : Q ≠ R := fun h => hHnd (by
            rcases hW with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, h])
          have same_pair : KnuthMixedReaders.ReadsPair (C.getD R GATE_DEFAULT) a b → False :=
            fun hR' => KnuthMixedReaders.five_pair_readers_false r hδ C hmin hlen ha hb hab hQ hRl
              hQR (by rw [← getD_ops hQ]; exact hQr) (by rw [← getD_ops hRl]; exact hR')
          by_cases hac : a = c
          · subst hac
            by_cases hbd : b = d
            · subst hbd
              exact same_pair hRr
            · exact h52 Q R H a b d hcfg hQr hRr ha hb hd hab hcd hbd
          by_cases had : a = d
          · subst had
            by_cases hbc : b = c
            · subst hbc
              exact same_pair hRr.symm
            · exact h52 Q R H a b c hcfg hQr hRr.symm ha hb hc hab hac hbc
          by_cases hbc : b = c
          · subst hbc
            exact h52 Q R H b a d hcfg hQr.symm hRr hb ha hd (Ne.symm hab) hcd had
          by_cases hbd : b = d
          · subst hbd
            exact h52 Q R H b a c hcfg hQr.symm hRr.symm hb ha hc (Ne.symm hab) (Ne.symm hcd) hac
          exact h53 Q R H a b c d hcfg hQr hRr ha hb hc hd hab hcd hac had hbc hbd

/-- **Lemma §5.** A nine-gate counterexample has an input AND gate, a private
chain or a private pair of input XORs. -/
theorem height_lemma (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9)
    (hnoAND : ∀ g, g < C.length → ∀ (a b cc : Bool) (i j : Nat),
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      (C.getD g GATE_DEFAULT).lhs = .inp i → (C.getD g GATE_DEFAULT).rhs = .inp j → False)
    (hnoChain : ∀ q p a b c, ¬ ChainAt C q p a b c)
    (hnoPair : ∀ p q q' a b c d, PairAt C p q q' →
      KnuthMixedReaders.ReadsPair (C.getD q GATE_DEFAULT) a b →
      KnuthMixedReaders.ReadsPair (C.getD q' GATE_DEFAULT) c d → False) : False :=
  height_lemma_of r hδ hmin hlen (fun g hg a b cc i j hfg hl hr _ _ => hnoAND g hg a b cc i j hfg hl hr)
    (fun _ R _ _ a' b' cc _ _ i j _ hR _ _ _ _ _ _ _ hfR hlR hrR _ =>
      hnoAND R hR a' b' cc i j hfR hlR hrR) hnoChain hnoPair
    (fun _ _ _ _ _ _ hcfg hQr hRr hz ha hb hza hzb hab =>
      no_intersecting_pair r hδ hmin hlen hcfg hQr hRr hz ha hb hza hzb hab)
    (fun _ _ _ _ _ _ _ hcfg hQr hRr ha hb hc hd hab hcd hac had hbc hbd =>
      no_disjoint_pair r hδ hmin hlen hcfg hQr hRr ha hb hc hd hab hcd hac had hbc hbd)

theorem relabel_inp_of {σ : Nat → Nat} {w : Wire} {i : Nat} (h : relabelWire σ w = .inp i) :
    ∃ j, w = .inp j ∧ σ j = i := by
  cases w with
  | inp j =>
      refine ⟨j, rfl, ?_⟩
      injection h
  | gate k => cases h
  | const b => cases h

theorem constify_getD_not_mem {P : List Nat} (val : Nat → Bool) (c : Circuit) {q : Nat}
    (hq : q < c.length) (hmem : q ∉ P) :
    (KnuthConstify.constify P val c).getD q GATE_DEFAULT = c.getD q GATE_DEFAULT := by
  rw [getD_eq_get_of_lt _ q (by simpa using hq), getD_eq_get_of_lt c q hq,
    KnuthConstify.constify_get_not_mem val c hq hmem]

theorem constify_getD_mem {P : List Nat} (val : Nat → Bool) (c : Circuit) {q : Nat}
    (hq : q < c.length) (hmem : q ∈ P) :
    (KnuthConstify.constify P val c).getD q GATE_DEFAULT = KnuthConstify.constGate (val q) := by
  rw [getD_eq_get_of_lt _ q (by simpa using hq), KnuthConstify.constify_get_mem val c hq hmem]

/-- **Branch (III) at input 4.** Input 4 is read once, by the AND `M`, whose
other operand is the gate `U`, and no AND gate reads two inputs. `U` is
private (`deg_one_and_operand_private`), so the blocking bit is the expensive
one and `M` is private (`blocked_operand_shared`'s two variants); with its
reader `T`, fixing input 4 and constifying `M, U` leaves a critical remainder
without `U, M, T`. A private chain or pair of input XORs avoids `U, M, T` and
input 4: its root is not `U`, since then one of its children dies with `U`
(four deletions). K3 then excludes it, and Lemma §5 applies. -/
theorem branch_III_at4 (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {D : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) D) (hlen : D.length ≤ 9)
    (hnoAND : ∀ g, g < D.length → ∀ (a b cc : Bool) (i j : Nat),
      (D.getD g GATE_DEFAULT).fn = .andLike a b cc →
      (D.getD g GATE_DEFAULT).lhs = .inp i → (D.getD g GATE_DEFAULT).rhs = .inp j → False)
    (hdeg4 : inpOutDeg D 4 = 1) {M U : Nat} (hM : M < D.length) {α β γ bb bU : Bool}
    (hfM : (D.getD M GATE_DEFAULT).fn = .andLike α β γ)
    (hbb : ((D.getD M GATE_DEFAULT).lhs = .inp 4 ∧ bb = α) ∨
      ((D.getD M GATE_DEFAULT).rhs = .inp 4 ∧ bb = β))
    (hMU : ((D.getD M GATE_DEFAULT).lhs = .gate U ∧ bU = α) ∨
      ((D.getD M GATE_DEFAULT).rhs = .gate U ∧ bU = β)) : False := by
  have hwf := hmin.wf
  have hno := KnuthMixedReaders.five_no_menu r hδ hlen
  have hM4 : (D.getD M GATE_DEFAULT).lhs = .inp 4 ∨ (D.getD M GATE_DEFAULT).rhs = .inp 4 := by
    rcases hbb with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hMUr : (D.getD M GATE_DEFAULT).lhs = .gate U ∨ (D.getD M GATE_DEFAULT).rhs = .gate U := by
    rcases hMU with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hUM : U < M := gate_operand_lt hwf hM hMUr
  have hU : U < D.length := by omega
  have refs_of_get : ∀ q (hq : q < D.length) k,
      ((D.get ⟨q, hq⟩).lhs = .gate k ∨ (D.get ⟨q, hq⟩).rhs = .gate k) →
      refsGateB (D.getD q GATE_DEFAULT) k = true := by
    intro q hq k h
    rw [getD_ops hq]
    rcases h with h | h
    · exact KnuthCritical.refsGateB_of_lhs h
    · exact KnuthCritical.refsGateB_of_rhs h
  have hfM' : (D.get ⟨M, hM⟩).fn = .andLike α β γ := by rw [← getD_ops hM]; exact hfM
  have hbb' : ((D.get ⟨M, hM⟩).lhs = .inp 4 ∧ bb = α) ∨
      ((D.get ⟨M, hM⟩).rhs = .inp 4 ∧ bb = β) := by rw [← getD_ops hM]; exact hbb
  have hMU' : (D.get ⟨M, hM⟩).lhs = .gate U ∨ (D.get ⟨M, hM⟩).rhs = .gate U := by
    rw [← getD_ops hM]; exact hMUr
  -- `U` is private; the blocking bit is the expensive one; `M` is private.
  have hUdeg : gateOutDeg D U = 1 := by
    have h1 := KnuthOutputGuard.deg_one_and_operand_private 5 r (by omega) hmin 4 (by omega)
      hdeg4 M hM α β γ hfM U bU hM4 hMU
    have h2 := gates_live_of_lengthMinimal hmin U (by omega)
    omega
  have hthr : fixThr 5 r bb = 4 := by
    have h34 : fixThr 5 r bb = 3 ∨ fixThr 5 r bb = 4 := by
      have hd : knuthDelta 5 r = 0 := by simp [knuthDelta, hδ]
      unfold fixThr
      rw [hd]
      split <;> omega
    rcases h34 with h3 | h4
    · exact (hno (KnuthDeadOperand.cheap_blocked_private_operand_witness (m := 4) (by omega)
        hmin M hM α β γ bb hfM' hbb' (by show fixThr 5 r bb ≤ 3; omega) U hU hMU' hUdeg)).elim
    · exact h4
  obtain ⟨hP, hkeep, _, hMint⟩ := KnuthDeadOperand.blocked_private_setup (m := 4) hmin
    (by omega) M hM α β γ bb hfM' hbb' U hU hMU' hUdeg
  have hMdeg : gateOutDeg D M = 1 := by
    have h1 := gates_live_of_lengthMinimal hmin M hMint
    by_cases h2 : 2 ≤ gateOutDeg D M
    · exact (hno (KnuthDeadOperand.branching_blocked_private_operand_witness (m := 4) (by omega)
        hmin M hM α β γ bb hfM' hbb' h2 U hU hMU' hUdeg)).elim
    · omega
  obtain ⟨T, hT, hTM⟩ := exists_reader_of_pos (by omega : 0 < gateOutDeg D M)
  have hMT : M < T := gate_operand_lt hwf hT (reads_of_refsGateB hTM)
  have honlyU := only_reader (Nat.le_of_eq hUdeg) hM (by
    rcases hMUr with h | h
    · exact KnuthCritical.refsGateB_of_lhs h
    · exact KnuthCritical.refsGateB_of_rhs h)
  have h4only : ∀ q, q < D.length →
      ((D.getD q GATE_DEFAULT).lhs = .inp 4 ∨ (D.getD q GATE_DEFAULT).rhs = .inp 4) → q = M := by
    intro q hq hread
    apply Classical.byContradiction
    intro hqM
    have := KnuthInputAND.only_reader_getD hdeg4 hM hM4 q hq hqM
    rw [refsInpB_of_reads hread] at this
    cases this
  -- Fixing input 4 at `bb` makes `M` constant.
  have hwf1 : WFFrom 0 (fixInput 4 bb D) := WFFrom_fixInput 0 4 bb D hwf
  let val : Nat → Bool := fun q => if q = M then γ else false
  have hP' : KnuthConstify.Admissible [M, U] val (fixInput 4 bb D) := hP
  have hkeep' : KnuthConstify.Keep [M, U] val (fixInput 4 bb D) (D.length - 1) := hkeep
  have cM : ∀ x, (runCircuitAux x [] (fixInput 4 bb D)).getD M false = γ :=
    blocked_const hwf M hM α β γ hfM' (by
      rcases hbb' with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl ⟨h, trivial⟩
      · exact Or.inr h) bb hbb'
  -- A private child of `U` would die with it: four deletions.
  have deadChild : ∀ g, g < D.length →
      ((D.getD U GATE_DEFAULT).lhs = .gate g ∨ (D.getD U GATE_DEFAULT).rhs = .gate g) →
      (∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) g = true → t = U) → False := by
    intro g hg hUg honlyg
    have hgU : g < U := gate_operand_lt hwf hU hUg
    apply hno
    refine KnuthDeadOperand.fix_constify_witness (m := 4) (by omega) hwf hmin.computes bb
      [M, U, g] val ?_ ?_ (by omega) ?_ [T] ?_ ?_ ?_
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp | hp
      · left
        intro x
        rw [hp, cM x]
        simp [val]
      · right
        intro q hq hread
        have hq' : q < D.length := by simpa using hq
        rw [hp] at hread
        rw [honlyU q hq' (refs_of_get q hq' U (KnuthDeadOperand.reads_gate_of_fix bb hq' hread))]
        simp
      · right
        intro q hq hread
        have hq' : q < D.length := by simpa using hq
        rw [hp] at hread
        rw [honlyg q hq' (refs_of_get q hq' g (KnuthDeadOperand.reads_gate_of_fix bb hq' hread))]
        simp
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      omega
    · left
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp
      omega
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [hq]
      exact ⟨hT, KnuthConstify.constify_degen_reader val hwf1 (by simpa using hM) (by simp)
        (by simpa using hT) (by simp; omega)
        (KnuthMixedReaders.fix_reads_gate bb hT (KnuthMixedReaders.reads_gate_of_refs hT hTM))⟩
    · show fixThr 5 r bb ≤ _
      simp only [List.length_cons, List.length_nil]
      omega
  -- The critical remainder without `U, M, T`.
  have hwf0 : WFFrom 0 (KnuthConstify.constify [M, U] val (fixInput 4 bb D)) :=
    KnuthConstify.WFFrom_constify _ _ _ hwf1
  have hcomp0 : ∀ x, circuitOutput (KnuthConstify.constify [M, U] val (fixInput 4 bb D)) x =
      MOD 3 (r + 2 * bn bb) 4 x := by
    intro x
    rw [KnuthConstify.constify_output hwf1 hP' (by rw [fixInput_length]; omega)
      (by rw [fixInput_length]; exact hkeep') x, circuitOutput_fixInput, hmin.computes,
      MOD_fixLast]
  have hTP : T ∉ [M, U] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  obtain ⟨_, d, π, hR⟩ := critRemainder_of_intermediate r hδ hmin hlen bb hthr hwf0 hcomp0
    (by rw [KnuthConstify.constify_length, fixInput_length]) (S := [U, M, T])
    (fun q hq hqS => by
      rw [constify_getD_not_mem val _ (by rw [fixInput_length]; exact hq) (fun h => hqS (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        omega)), fix4_getD bb hq])
    (fun p hp k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      by_cases hpP : p ∈ [M, U]
      · have hpl : p < D.length := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpP
          omega
        rw [constify_getD_mem val _ (by rw [fixInput_length]; exact hpl) hpP] at hk
        simp [KnuthConstify.constGate, refsGateB] at hk
      · have hpl : p < D.length := by omega
        rwa [constify_getD_not_mem val _ (by rw [fixInput_length]; exact hpl) hpP,
          fix4_getD bb hpl, KnuthMenuLemmas.refsGateB_fixInputGate] at hk)
    (by simp; omega) (by simp)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with hq | hq | hq <;> rw [hq]
      · exact ⟨hU, Or.inl ⟨val U, KnuthConstify.constify_value_mem val hwf1 (by simpa using hU)
          (by simp)⟩⟩
      · exact ⟨hM, Or.inl ⟨val M, KnuthConstify.constify_value_mem val hwf1 (by simpa using hM)
          (by simp)⟩⟩
      · refine ⟨hT, localDegen_of_reads_const hwf0 (by simpa using hT) (val M)
          (KnuthConstify.constify_value_mem val hwf1 (by simpa using hM) (by simp)) ?_⟩
        rw [constify_getD_not_mem val _ (by rw [fixInput_length]; exact hT) hTP, fix4_getD bb hT]
        rcases reads_of_refsGateB hTM with h | h
        · left
          show fixInputWire 4 bb _ = _
          rw [h]
          rfl
        · right
          show fixInputWire 4 bb _ = _
          rw [h]
          rfl)
  -- Private chains and pairs of input XORs avoid `U, M, T` and input 4.
  have hSnot : ∀ q, q ≠ U → q ≠ M → q ≠ T → q ∉ [U, M, T] := by
    intro q h1 h2 h3
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h1, h2, h3⟩
  have xor_ne_M : ∀ q s, (D.getD q GATE_DEFAULT).fn = .xorLike s → q ≠ M := by
    intro q s hq he
    rw [he, hfM] at hq
    cases hq
  have ne_T_of_inputs : ∀ q a b, KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) a b →
      q ≠ T := by
    intro q a b hq he
    rw [he] at hq
    rcases reads_of_refsGateB hTM with h | h <;> rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
    · rw [h2] at h; cases h
  have hnoChain : ∀ q p a b c, ¬ ChainAt D q p a b c := by
    intro q p a b c hch
    obtain ⟨hq, hp, ⟨s, hfq⟩, hlq, hrq, ⟨s', hfp⟩, hpq, honly⟩ := id hch
    have hqM := xor_ne_M q s hfq
    have hpM := xor_ne_M p s' hfp
    have ha4 : a ≠ 4 := fun h => hqM (h4only q hq (Or.inl (by rw [hlq, h])))
    have hb4 : b ≠ 4 := fun h => hqM (h4only q hq (Or.inr (by rw [hrq, h])))
    have hc4 : c ≠ 4 := by
      intro h
      apply hpM
      apply h4only p hp
      rcases hpq with ⟨_, hr⟩ | ⟨hl, _⟩
      · exact Or.inr (by rw [hr, h])
      · exact Or.inl (by rw [hl, h])
    have hpq' : (D.getD p GATE_DEFAULT).lhs = .gate q ∨ (D.getD p GATE_DEFAULT).rhs = .gate q := by
      rcases hpq with ⟨hl, _⟩ | ⟨_, hr⟩
      · exact Or.inl hl
      · exact Or.inr hr
    have hqU : q ≠ U := by
      intro he
      apply hpM
      apply honlyU p hp
      rw [← he]
      rcases hpq' with h | h
      · exact KnuthCritical.refsGateB_of_lhs h
      · exact KnuthCritical.refsGateB_of_rhs h
    have hpT : p ≠ T := by
      intro he
      rw [he] at hpq
      rcases reads_of_refsGateB hTM with h | h <;> rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at h
        injection h with h
        exact hqM h
      · rw [h1] at h
        cases h
      · rw [h2] at h
        cases h
      · rw [h2] at h
        injection h with h
        exact hqM h
    have hpU : p ≠ U := fun he =>
      deadChild q hq (by rw [← he]; exact hpq') (fun t ht htq => (honly t ht htq).trans he)
    exact hR.no_chain hch (hSnot q hqU hqM (ne_T_of_inputs q a b (Or.inl ⟨hlq, hrq⟩)))
      (hSnot p hpU hpM hpT) ha4 hb4 hc4
  have hnoPair : ∀ p q q' a b c d, PairAt D p q q' →
      KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) a b →
      KnuthMixedReaders.ReadsPair (D.getD q' GATE_DEFAULT) c d → False := by
    intro p q q' a b c d hpr hqr hq'r
    obtain ⟨hp, ⟨s, hfp⟩, hl, hr, ⟨sq, hfq⟩, ⟨sq', hfq'⟩, honly, _⟩ := id hpr
    have hq : q < D.length := by
      have := gate_operand_lt hwf hp (Or.inl hl)
      omega
    have hpM := xor_ne_M p s hfp
    have hqM := xor_ne_M q sq hfq
    have hq'M := xor_ne_M q' sq' hfq'
    have hpT : p ≠ T := by
      intro he
      rw [he] at hl hr
      rcases reads_of_refsGateB hTM with h | h
      · rw [hl] at h
        injection h with h
        exact hqM h
      · rw [hr] at h
        injection h with h
        exact hq'M h
    have hqU : q ≠ U := fun he =>
      hpM (honlyU p hp (by rw [← he]; exact KnuthCritical.refsGateB_of_lhs hl))
    have hq'U : q' ≠ U := fun he =>
      hpM (honlyU p hp (by rw [← he]; exact KnuthCritical.refsGateB_of_rhs hr))
    have hpU : p ≠ U := fun he =>
      deadChild q hq (by rw [← he]; exact Or.inl hl) (fun t ht htq => (honly t ht htq).trans he)
    exact hR.no_pair hpr (hSnot p hpU hpM hpT) (hSnot q hqU hqM (ne_T_of_inputs q a b hqr))
      (hSnot q' hq'U hq'M (ne_T_of_inputs q' c d hq'r))
  exact height_lemma r hδ hmin hlen hnoAND hnoChain hnoPair

theorem branch_III (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9)
    (hnomix : ∀ v q q', q < C.length → q' < C.length →
      (∃ s, (C.getD q GATE_DEFAULT).fn = .xorLike s) →
      ((C.getD q GATE_DEFAULT).lhs = .inp v ∨ (C.getD q GATE_DEFAULT).rhs = .inp v) →
      (∃ a b cc, (C.getD q' GATE_DEFAULT).fn = .andLike a b cc) →
      ((C.getD q' GATE_DEFAULT).lhs = .inp v ∨ (C.getD q' GATE_DEFAULT).rhs = .inp v) → False)
    {z M : Nat} (hM : M < C.length) {α β γ : Bool}
    (hfM : (C.getD M GATE_DEFAULT).fn = .andLike α β γ)
    (hzM : (C.getD M GATE_DEFAULT).lhs = .inp z ∨ (C.getD M GATE_DEFAULT).rhs = .inp z) :
    False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 5 (by omega)
  have hno := KnuthMixedReaders.five_no_menu r hδ hlen
  have hstr := KnuthFiveLower.counterexample_structure r hδ C hmin hlen
  have once : ∀ i g, i < 5 → g < C.length →
      (∃ a b cc, (C.getD g GATE_DEFAULT).fn = .andLike a b cc) →
      ((C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) →
      inpOutDeg C i = 1 := by
    intro i g hi hg hand hgi
    rcases hstr.2.2.2.2.1 i hi with h | h
    · exact h
    exfalso
    obtain ⟨a, b, cc, hfg⟩ := hand
    obtain ⟨q, hq, hqg, hqr⟩ :=
      KnuthInputAND.other_input_reader (p := g) (by omega : 2 ≤ inpOutDeg C i)
    rw [← getD_ops hq] at hqr
    obtain ⟨fq, hfq⟩ : ∃ f, (C.getD q GATE_DEFAULT).fn = f := ⟨_, rfl⟩
    cases fq with
    | xorLike s => exact hnomix i q g hq hg ⟨s, hfq⟩ hqr ⟨a, b, cc, hfg⟩ hgi
    | andLike a' b' c' =>
        exact hno (KnuthDoubleBlocked.two_and_readers_witness_at (m := 4) (by omega) hmin i hi
          hq hg hqg (by rw [← getD_ops hq]; exact hqr) (by rw [← getD_ops hg]; exact hgi)
          a' b' c' a b cc (by rw [← getD_ops hq]; exact hfq) (by rw [← getD_ops hg]; exact hfg))
  have hnoAND : ∀ g, g < C.length → ∀ (a b cc : Bool) (i j : Nat),
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      (C.getD g GATE_DEFAULT).lhs = .inp i → (C.getD g GATE_DEFAULT).rhs = .inp j → False := by
    intro g hg a b cc i j hfg hl hr
    have hops := no_extra_input_operand_of_lengthMinimal hmin hprof hg
    have hnd := no_duplicate_operand_of_lengthMinimal hmin hprof hg
    rw [← getD_ops hg] at hops hnd
    have hi : i < 5 := hops.1 i hl
    have hj : j < 5 := hops.2 j hr
    have hij : i ≠ j := fun h => hnd (by rw [hl, hr, h])
    have h1 := once i g hi hg ⟨a, b, cc, hfg⟩ (Or.inl hl)
    have h2 := (KnuthInputAND.direct_and_degrees 5 r (by omega) C hmin hg hi hj hij a b cc hfg
      hl hr).1
    omega
  have hMops := no_extra_input_operand_of_lengthMinimal hmin hprof hM
  have hMc := no_const_operand_of_lengthMinimal hmin hprof hM
  rw [← getD_ops hM] at hMops hMc
  have hz : z < 5 := by
    rcases hzM with h | h
    · exact hMops.1 z h
    · exact hMops.2 z h
  have hz1 := once z M hz hM ⟨α, β, γ, hfM⟩ hzM
  obtain ⟨U, bU, hMU⟩ : ∃ U bU, ((C.getD M GATE_DEFAULT).lhs = .gate U ∧ bU = α) ∨
      ((C.getD M GATE_DEFAULT).rhs = .gate U ∧ bU = β) := by
    rcases hzM with hl | hr
    · obtain ⟨w, hw⟩ : ∃ w, (C.getD M GATE_DEFAULT).rhs = w := ⟨_, rfl⟩
      cases w with
      | const b0 => exact (hMc (Or.inr ⟨b0, hw⟩)).elim
      | inp j => exact (hnoAND M hM α β γ z j hfM hl hw).elim
      | gate k => exact ⟨k, β, Or.inr ⟨hw, rfl⟩⟩
    · obtain ⟨w, hw⟩ : ∃ w, (C.getD M GATE_DEFAULT).lhs = w := ⟨_, rfl⟩
      cases w with
      | const b0 => exact (hMc (Or.inl ⟨b0, hw⟩)).elim
      | inp j => exact (hnoAND M hM α β γ j z hfM hw hr).elim
      | gate k => exact ⟨k, α, Or.inl ⟨hw, rfl⟩⟩
  -- Move `z` onto input 4.
  let σ := swapIdx z 4
  have dmin : LengthMinimalFor (MOD 3 r 5) (relabel σ C) :=
    lengthMinimalFor_of_same_length hmin (WFFrom_relabel σ 0 C hwf)
      (computes_swap r 5 z 4 hz (by omega) C hmin.computes) (relabel_length σ C)
  have hDlen : (relabel σ C).length = C.length := relabel_length σ C
  have hσz : σ z = 4 := swapIdx_self z 4
  have hgetM := relabel_getD σ hM
  obtain ⟨bb, hbbD⟩ : ∃ bb, (((relabel σ C).getD M GATE_DEFAULT).lhs = .inp 4 ∧ bb = α) ∨
      (((relabel σ C).getD M GATE_DEFAULT).rhs = .inp 4 ∧ bb = β) := by
    rw [hgetM]
    rcases hzM with h | h
    · exact ⟨α, Or.inl ⟨by show relabelWire σ _ = _; rw [h]; exact congrArg Wire.inp hσz, rfl⟩⟩
    · exact ⟨β, Or.inr ⟨by show relabelWire σ _ = _; rw [h]; exact congrArg Wire.inp hσz, rfl⟩⟩
  have hMUD : (((relabel σ C).getD M GATE_DEFAULT).lhs = .gate U ∧ bU = α) ∨
      (((relabel σ C).getD M GATE_DEFAULT).rhs = .gate U ∧ bU = β) := by
    rw [hgetM]
    rcases hMU with ⟨h, hb⟩ | ⟨h, hb⟩
    · exact Or.inl ⟨by show relabelWire σ _ = _; rw [h]; rfl, hb⟩
    · exact Or.inr ⟨by show relabelWire σ _ = _; rw [h]; rfl, hb⟩
  refine branch_III_at4 r hδ dmin (by omega) ?_ (by rw [inpOutDeg_swap]; exact hz1)
    (by omega) (by rw [hgetM]; exact hfM) hbbD hMUD
  intro g hg a b cc i j hfg hl hr
  have hgC : g < C.length := by omega
  rw [relabel_getD σ hgC] at hfg hl hr
  obtain ⟨i', hi', _⟩ := relabel_inp_of hl
  obtain ⟨j', hj', _⟩ := relabel_inp_of hr
  exact hnoAND g hgC a b cc i' j' hfg hi' hj'

theorem branch_II (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9)
    (hnoinp : ∀ g, g < C.length → ∀ (a b cc : Bool) (i : Nat),
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      ¬ ((C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i)) :
    False := by
  have hwf := hmin.wf
  have hX := (KnuthFiveLower.counterexample_structure r hδ C hmin hlen).2.2.2.1
  have hC9 := (KnuthFiveLower.nine_gate_slack r C hmin hlen).1
  -- Every XOR gate is read by an AND gate.
  have hfeed : ∀ q s, q < C.length → (C.getD q GATE_DEFAULT).fn = .xorLike s → AndRead C q := by
    intro q s hq hfq
    apply Classical.byContradiction
    intro hna
    have h := KnuthShift.ports_rank 5 r (by omega) hδ C hwf (by omega) hmin.computes
      (((L4R9ListCore.xorPositions C).erase q).map Wire.gate) (by
        intro gd hgd a b cc hfn w hw hp
        obtain ⟨t, ht, rfl⟩ := exists_index_of_mem hgd
        rcases hp with ⟨i, rfl⟩ | ⟨k, s', hk, rfl, hfk⟩
        · exact (hnoinp t ht a b cc i hfn hw).elim
        · apply List.mem_map_of_mem
          have hkq : k ≠ q := by
            intro he
            rw [he] at hw
            exact hna ⟨t, ht, a, b, cc, hfn, hw⟩
          exact (List.mem_erase_of_ne hkq).mpr (L4R9ListCore.mem_xorPositions C hk hfk))
    rw [List.length_map, List.length_erase_of_mem (L4R9ListCore.mem_xorPositions C hq hfq),
      L4R9ListCore.xorPositions_length] at h
    omega
  -- A lower XOR read only by an XOR contradicts `hfeed`.
  have lower : ∀ q p s s', q < C.length → (C.getD q GATE_DEFAULT).fn = .xorLike s →
      (C.getD p GATE_DEFAULT).fn = .xorLike s' →
      (∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) q = true → t = p) → False := by
    intro q p s s' hq hfq hfp honly
    obtain ⟨t, ht, a, b, cc, hft, hread⟩ := hfeed q s hq hfq
    have htp := honly t ht (by
      rcases hread with h | h
      · exact KnuthCritical.refsGateB_of_lhs h
      · exact KnuthCritical.refsGateB_of_rhs h)
    rw [htp, hfp] at hft
    cases hft
  refine height_lemma r hδ hmin hlen
    (fun g hg a b cc i _ hfg hl _ => hnoinp g hg a b cc i hfg (Or.inl hl)) ?_ ?_
  · intro q p a b c hch
    obtain ⟨hq, _, ⟨s, hfq⟩, _, _, ⟨s', hfp⟩, _, honly⟩ := hch
    exact lower q p s s' hq hfq hfp honly
  · intro p q q' _ _ _ _ hpr _ _
    obtain ⟨hp, ⟨s, hfp⟩, hl, _, ⟨sq, hfq⟩, _, honly, _⟩ := hpr
    have hq : q < C.length := by
      have := gate_operand_lt hwf hp (Or.inl hl)
      omega
    exact lower q p sq s hq hfq hfp honly

end KnuthHeightLemma
