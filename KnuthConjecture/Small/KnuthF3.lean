import KnuthConjecture.Small.KnuthDeg4

set_option autoImplicit false
namespace KnuthF3
open KnuthMenu KnuthMenuLemmas KnuthShift KnuthCritGeneral KnuthCrit5 KnuthPath5
open KnuthContract KnuthU2 KnuthF1 KnuthDeg4 L4GraphReducedMinimal L4ActualGraphCounts

theorem H_symm (p1 p2 p3 p4 : Bool) : H p1 p2 p3 p4 = H p4 p3 p2 p1 := by
  cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> rfl

theorem H_0_1 (a b : Bool) : H false a true b = xor a b := by
  cases a <;> cases b <;> rfl

/-- Inputs `v₁ … v₄` carrying the edge values `p_i = x_{v_i} ⊕ s_i`. -/
structure Frame where
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  s1 : Bool
  s2 : Bool
  s3 : Bool
  s4 : Bool

namespace Frame
variable (φ : Frame)

/-- The edge function read at `v₁ … v₄`. -/
def G (y : Nat → Bool) : Bool :=
  H (xor (y φ.v1) φ.s1) (xor (y φ.v2) φ.s2) (xor (y φ.v3) φ.s3) (xor (y φ.v4) φ.s4)

structure Nd : Prop where
  h12 : φ.v1 ≠ φ.v2
  h13 : φ.v1 ≠ φ.v3
  h14 : φ.v1 ≠ φ.v4
  h23 : φ.v2 ≠ φ.v3
  h24 : φ.v2 ≠ φ.v4
  h34 : φ.v3 ≠ φ.v4

def Mem (i : Nat) : Prop := i = φ.v1 ∨ i = φ.v2 ∨ i = φ.v3 ∨ i = φ.v4

/-- The reflection `p_i ↔ p₅₋ᵢ`. -/
def rev : Frame := ⟨φ.v4, φ.v3, φ.v2, φ.v1, φ.s4, φ.s3, φ.s2, φ.s1⟩

/-- The point with edge values `p₁ … p₄`. -/
def pt (p1 p2 p3 p4 : Bool) : Nat → Bool := fun i =>
  if i = φ.v1 then xor p1 φ.s1 else if i = φ.v2 then xor p2 φ.s2 else
    if i = φ.v3 then xor p3 φ.s3 else if i = φ.v4 then xor p4 φ.s4 else false

variable {φ}

theorem G_rev (y : Nat → Bool) : φ.rev.G y = φ.G y :=
  (H_symm _ _ _ _).symm

theorem Nd.rev (h : φ.Nd) : φ.rev.Nd :=
  ⟨Ne.symm h.h34, Ne.symm h.h24, Ne.symm h.h14, Ne.symm h.h23, Ne.symm h.h13, Ne.symm h.h12⟩

theorem Mem.rev {i : Nat} (h : φ.Mem i) : φ.rev.Mem i := by
  rcases h with e | e | e | e
  · exact Or.inr (Or.inr (Or.inr e))
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inl e)
  · exact Or.inl e

theorem pt_v1 (p1 p2 p3 p4 : Bool) : φ.pt p1 p2 p3 p4 φ.v1 = xor p1 φ.s1 := by
  simp [pt]

theorem pt_v2 (h : φ.Nd) (p1 p2 p3 p4 : Bool) : φ.pt p1 p2 p3 p4 φ.v2 = xor p2 φ.s2 := by
  simp [pt, Ne.symm h.h12]

theorem pt_v3 (h : φ.Nd) (p1 p2 p3 p4 : Bool) : φ.pt p1 p2 p3 p4 φ.v3 = xor p3 φ.s3 := by
  simp [pt, Ne.symm h.h13, Ne.symm h.h23]

theorem pt_v4 (h : φ.Nd) (p1 p2 p3 p4 : Bool) : φ.pt p1 p2 p3 p4 φ.v4 = xor p4 φ.s4 := by
  simp [pt, Ne.symm h.h14, Ne.symm h.h24, Ne.symm h.h34]

theorem G_pt (h : φ.Nd) (p1 p2 p3 p4 : Bool) : φ.G (φ.pt p1 p2 p3 p4) = H p1 p2 p3 p4 := by
  simp only [G, pt_v1, pt_v2 h, pt_v3 h, pt_v4 h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem xor_xor_cancel (b s : Bool) : xor (xor b s) s = b := by
  cases b <;> cases s <;> rfl

theorem upd_pt1 (p1 p2 p3 p4 b : Bool) :
    upd (φ.pt p1 p2 p3 p4) φ.v1 b = φ.pt (xor b φ.s1) p2 p3 p4 := by
  funext i
  by_cases e1 : i = φ.v1
  · subst e1; simp [upd, pt]
  · simp [upd, pt, e1]

theorem upd_pt2 (h : φ.Nd) (p1 p2 p3 p4 b : Bool) :
    upd (φ.pt p1 p2 p3 p4) φ.v2 b = φ.pt p1 (xor b φ.s2) p3 p4 := by
  funext i
  by_cases e2 : i = φ.v2
  · subst e2; simp [upd, pt, Ne.symm h.h12]
  · simp [upd, pt, e2]

theorem upd_pt3 (h : φ.Nd) (p1 p2 p3 p4 b : Bool) :
    upd (φ.pt p1 p2 p3 p4) φ.v3 b = φ.pt p1 p2 (xor b φ.s3) p4 := by
  funext i
  by_cases e3 : i = φ.v3
  · subst e3; simp [upd, pt, Ne.symm h.h13, Ne.symm h.h23]
  · simp [upd, pt, e3]

theorem upd_pt4 (h : φ.Nd) (p1 p2 p3 p4 b : Bool) :
    upd (φ.pt p1 p2 p3 p4) φ.v4 b = φ.pt p1 p2 p3 (xor b φ.s4) := by
  funext i
  by_cases e4 : i = φ.v4
  · subst e4; simp [upd, pt, Ne.symm h.h14, Ne.symm h.h24, Ne.symm h.h34]
  · simp [upd, pt, e4]

/-- `G` after fixing one input. -/
theorem G_upd1 (h : φ.Nd) (x : Nat → Bool) (b : Bool) :
    φ.G (upd x φ.v1 b) =
      H (xor b φ.s1) (xor (x φ.v2) φ.s2) (xor (x φ.v3) φ.s3) (xor (x φ.v4) φ.s4) := by
  simp [G, upd, Ne.symm h.h12, Ne.symm h.h13, Ne.symm h.h14]

theorem G_upd2 (h : φ.Nd) (x : Nat → Bool) (b : Bool) :
    φ.G (upd x φ.v2 b) =
      H (xor (x φ.v1) φ.s1) (xor b φ.s2) (xor (x φ.v3) φ.s3) (xor (x φ.v4) φ.s4) := by
  simp [G, upd, h.h12, Ne.symm h.h23, Ne.symm h.h24]

theorem G_upd3 (h : φ.Nd) (x : Nat → Bool) (b : Bool) :
    φ.G (upd x φ.v3 b) =
      H (xor (x φ.v1) φ.s1) (xor (x φ.v2) φ.s2) (xor b φ.s3) (xor (x φ.v4) φ.s4) := by
  simp [G, upd, h.h13, h.h23, Ne.symm h.h34]

theorem G_upd4 (h : φ.Nd) (x : Nat → Bool) (b : Bool) :
    φ.G (upd x φ.v4 b) =
      H (xor (x φ.v1) φ.s1) (xor (x φ.v2) φ.s2) (xor (x φ.v3) φ.s3) (xor b φ.s4) := by
  simp [G, upd, h.h14, h.h24, h.h34]

end Frame

theorem upd_comm (z : Nat → Bool) {k i : Nat} (h : k ≠ i) (b t : Bool) :
    upd (upd z k b) i t = upd (upd z i t) k b := by
  funext m
  simp only [upd]
  by_cases hm : m = i
  · subst hm; simp [Ne.symm h]
  · simp [hm]

/-- `F` depends on `k`, and fixing `k` to `b` leaves `x_i ⊕ x_j ⊕ e`. -/
def CofXor (F : (Nat → Bool) → Bool) : Prop :=
  ∃ (k : Nat) (x0 : Nat → Bool) (b : Bool) (i j : Nat) (e : Bool),
    i ≠ j ∧ k ≠ i ∧ F (upd x0 k true) ≠ F (upd x0 k false) ∧
      ∀ x, F (upd x k b) = xor (xor (x i) (x j)) e

theorem CofXor.hnc {F : (Nat → Bool) → Bool} (h : CofXor F) : ∀ bb : Bool, ∃ x, F x ≠ bb := by
  obtain ⟨k, x0, _, _, _, _, _, _, hdep, _⟩ := h
  exact not_const_of_dep x0 hdep

theorem CofXor.hnp {F : (Nat → Bool) → Bool} (h : CofXor F) :
    ∀ (i : Nat) (s : Bool), ∃ x, F x ≠ xor (x i) s := by
  obtain ⟨k, x0, b, i, j, e, hij, hki, hdep, hres⟩ := h
  have h2 : F (upd (upd (fun _ => false) k b) i true) ≠
      F (upd (upd (fun _ => false) k b) i false) := by
    rw [upd_comm _ hki, upd_comm _ hki, hres, hres]
    simp [upd, Ne.symm hij]
  exact not_proj_of_two_deps hki x0 _ hdep h2

/-- **A `U₂` circuit for such an `F` has at least four gates** (`KnuthF1.second_step`). -/
theorem CofXor.le_three_false {F : (Nat → Bool) → Bool} (h : CofXor F) {d : Circuit}
    (hwf : WFFrom 0 d) (hX : Xcount d = 0) (hlen : d.length ≤ 3)
    (hcomp : ∀ x, circuitOutput d x = F x) : False := by
  obtain ⟨k, x0, b, i, j, e, hij, _, hdep, hres⟩ := h
  exact second_step hwf hX hlen hcomp k x0 hdep b hij e hres

/-- Gate `t` reads the wire `w`. -/
def Rd (K : Circuit) (t : Nat) (w : Wire) : Prop :=
  (K.getD t GATE_DEFAULT).lhs = w ∨ (K.getD t GATE_DEFAULT).rhs = w

theorem fix_getD (i : Nat) (b : Bool) (c : Circuit) {q : Nat} (hq : q < c.length) :
    (fixInput i b c).getD q GATE_DEFAULT = fixInputGate i b (c.getD q GATE_DEFAULT) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp [fixInput, List.getElem?_map, List.getElem?_eq_getElem hq]

theorem fix_fn (i : Nat) (b : Bool) (c : Circuit) {q : Nat} (hq : q < c.length) :
    ((fixInput i b c).getD q GATE_DEFAULT).fn = (c.getD q GATE_DEFAULT).fn := by
  rw [fix_getD i b c hq]
  rfl

theorem Rd.fix {c : Circuit} {t k : Nat} (ht : t < c.length) (i : Nat) (b : Bool) (hki : k ≠ i)
    (h : Rd c t (.inp k)) : Rd (fixInput i b c) t (.inp k) := by
  unfold Rd
  rw [fix_getD i b c ht]
  rcases h with e | e
  · left; show fixInputWire i b _ = _; rw [e]; simp [fixInputWire, hki]
  · right; show fixInputWire i b _ = _; rw [e]; simp [fixInputWire, hki]

theorem Rd.fix_gate {c : Circuit} {t k : Nat} (ht : t < c.length) (i : Nat) (b : Bool)
    (h : Rd c t (.gate k)) : Rd (fixInput i b c) t (.gate k) := by
  unfold Rd
  rw [fix_getD i b c ht]
  rcases h with e | e
  · left; show fixInputWire i b _ = _; rw [e]; rfl
  · right; show fixInputWire i b _ = _; rw [e]; rfl

/-- A reader of a fixed input degenerates. -/
theorem degen_fix {c : Circuit} (hwf : WFFrom 0 c) {t i : Nat} (ht : t < c.length) (b : Bool)
    (hrd : Rd c t (.inp i)) : DegenAllX (fixInput i b c) t := by
  apply fixInput_degenAllX i b c hwf t ht
  rw [← getD_eq_get_of_lt c t ht GATE_DEFAULT]
  exact hrd

/-- Degeneracy survives fixing an input. -/
theorem degen_fix_mono {c : Circuit} {p : Nat} (i : Nat) (b : Bool) (h : DegenAllX c p) :
    DegenAllX (fixInput i b c) p := by
  rcases h with ⟨bb, hb⟩ | ⟨z, s, hz1, hz2, hval⟩
  · exact Or.inl ⟨bb, fun x => by rw [runCircuitAux_fixInput]; exact hb _⟩
  · cases z with
    | inp k =>
        by_cases hk : k = i
        · refine Or.inl ⟨xor b s, fun x => ?_⟩
          rw [runCircuitAux_fixInput, hval]
          simp [getWire, upd, hk]
        · refine Or.inr ⟨.inp k, s, hz1, hz2, fun x => ?_⟩
          rw [runCircuitAux_fixInput, hval]
          simp [getWire, upd, hk]
    | gate g =>
        refine Or.inr ⟨.gate g, s, hz1, hz2, fun x => ?_⟩
        rw [runCircuitAux_fixInput, hval]
        rfl
    | const bb =>
        refine Or.inr ⟨.const bb, s, hz1, hz2, fun x => ?_⟩
        rw [runCircuitAux_fixInput, hval]
        rfl

theorem kin_false_pos {c : Circuit} {S : List Nat} {w : Nat} (hw : w ∈ S) {s : Bool}
    (hfw : (c.getD w GATE_DEFAULT).fn = .xorLike s) : 1 ≤ KnuthShortenTrack.kin false c S := by
  rw [KnuthShortenTrack.kin_erase false c hw, KnuthShortenTrack.kin_single]
  have hk : KnuthShortenTrack.kindB false (c.getD w GATE_DEFAULT) = true := by
    unfold KnuthShortenTrack.kindB
    rw [hfw]
    rfl
  rw [ite_eq_left hk]
  omega

/-- **Deleting degenerate gates, one of them the only XOR gate**, leaves a `U₂` circuit. -/
theorem shortenU2 {c : Circuit} (hwf : WFFrom 0 c) {F : (Nat → Bool) → Bool}
    (hcomp : ∀ x, circuitOutput c x = F x)
    (hnc : ∀ b : Bool, ∃ x, F x ≠ b) (hnp : ∀ (i : Nat) (s : Bool), ∃ x, F x ≠ xor (x i) s)
    (hX : Xcount c ≤ 1) {S : List Nat} (hnd : S.Nodup)
    (hS : ∀ q ∈ S, q < c.length ∧ DegenAllX c q) {w : Nat} (hw : w ∈ S) {sw : Bool}
    (hfw : (c.getD w GATE_DEFAULT).fn = .xorLike sw) :
    ∃ d, WFFrom 0 d ∧ Xcount d = 0 ∧ (∀ x, circuitOutput d x = F x) ∧
      d.length + S.length ≤ c.length := by
  obtain ⟨d, hd1, hd2, hd3, _, hd5, _⟩ :=
    KnuthShortenTrack.shorten_tracked_AX hnc hnp hwf hcomp hnd hS
  have := kin_false_pos (c := c) hw hfw
  exact ⟨d, hd1, by omega, hd2, hd3⟩

/-- **Blind below `B`.** If the gates below `B` other than `R` read no input of `P`, points
agreeing off `P` on which `R` agrees give every gate below `B` the same value. -/
theorem blind_upto {c : Circuit} (hwf : WFFrom 0 c) (P : Nat → Prop) (R B : Nat)
    (hread : ∀ t, t < B → t < c.length → t ≠ R → ∀ i, P i → ¬ Rd c t (.inp i))
    {x x' : Nat → Bool} (hxx : ∀ i, ¬ P i → x i = x' i)
    (hR : R < B → R < c.length →
      (runCircuitAux x [] c).getD R false = (runCircuitAux x' [] c).getD R false) :
    ∀ t, t < B → t < c.length →
      (runCircuitAux x [] c).getD t false = (runCircuitAux x' [] c).getD t false := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro htB ht
    by_cases htR : t = R
    · subst htR
      exact hR htB ht
    · rw [val_gate hwf ht x, val_gate hwf ht x']
      have hw : ∀ w : Wire, wireRefOk t w → Rd c t w →
          getWire x (runCircuitAux x [] c) w = getWire x' (runCircuitAux x' [] c) w := by
        intro w hok hrd
        cases w with
        | inp i =>
            show x i = x' i
            by_cases hP : P i
            · exact absurd hrd (hread t htB ht htR i hP)
            · exact hxx i hP
        | const b => rfl
        | gate k =>
            have hk : k < t := hok
            exact ih k hk (by omega) (by omega)
      rw [hw _ (refOk hwf ht).1 (Or.inl rfl), hw _ (refOk hwf ht).2 (Or.inr rfl)]

/-- **Blind outside `Ch`.** Gates outside `Ch` reading no input of `P` and no gate of `Ch`
agree at points agreeing off `P`. -/
theorem blind_out {c : Circuit} (hwf : WFFrom 0 c) (P Ch : Nat → Prop)
    (hread : ∀ t, t < c.length → ¬ Ch t →
      (∀ i, P i → ¬ Rd c t (.inp i)) ∧ ∀ k, Ch k → ¬ Rd c t (.gate k))
    {x x' : Nat → Bool} (hxx : ∀ i, ¬ P i → x i = x' i) :
    ∀ t, t < c.length → ¬ Ch t →
      (runCircuitAux x [] c).getD t false = (runCircuitAux x' [] c).getD t false := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro ht hCh
    rw [val_gate hwf ht x, val_gate hwf ht x']
    have hw : ∀ w : Wire, wireRefOk t w → Rd c t w →
        getWire x (runCircuitAux x [] c) w = getWire x' (runCircuitAux x' [] c) w := by
      intro w hok hrd
      cases w with
      | inp i =>
          show x i = x' i
          by_cases hP : P i
          · exact absurd hrd ((hread t ht hCh).1 i hP)
          · exact hxx i hP
      | const b => rfl
      | gate k =>
          have hk : k < t := hok
          by_cases hk' : Ch k
          · exact absurd hrd ((hread t ht hCh).2 k hk')
          · exact ih k hk (by omega) hk'
    rw [hw _ (refOk hwf ht).1 (Or.inl rfl), hw _ (refOk hwf ht).2 (Or.inr rfl)]

theorem out_eq_last {c : Circuit} (hpos : 0 < c.length) (x : Nat → Bool) :
    circuitOutput c x = (runCircuitAux x [] c).getD (c.length - 1) false :=
  output_eq_getD_last c x hpos

theorem xor4 (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem not_xor_self (s : Bool) : xor (!s) s = true := by
  cases s <;> rfl

namespace Frame
variable {φ : Frame}

/-- `p₁ = 0`: fixing `p₃ = 1` leaves `p₂ ⊕ p₄`. -/
theorem cof1 (h : φ.Nd) : CofXor (fun x => φ.G (upd x φ.v1 φ.s1)) := by
  refine ⟨φ.v3, φ.pt false true false false, !φ.s3, φ.v2, φ.v4, xor φ.s2 φ.s4, h.h24,
    Ne.symm h.h23, ?_, fun x => ?_⟩
  · show φ.G (upd (upd (φ.pt false true false false) φ.v3 true) φ.v1 φ.s1) ≠
      φ.G (upd (upd (φ.pt false true false false) φ.v3 false) φ.v1 φ.s1)
    rw [upd_pt3 h, upd_pt3 h, upd_pt1, upd_pt1, G_pt h, G_pt h, Bool.xor_self]
    generalize φ.s3 = t
    cases t <;> decide
  · show φ.G (upd (upd x φ.v3 (!φ.s3)) φ.v1 φ.s1) = _
    rw [G_upd1 h]
    simp only [upd, ite_eq_right h.h23, ite_eq_right (Ne.symm h.h34), ↓reduceIte]
    rw [Bool.xor_self, not_xor_self, H_0_1, xor4]

/-- `p₂ = 0`: fixing `p₃ = 0` leaves `p₁ ⊕ p₄`. -/
theorem cof2_0 (h : φ.Nd) : CofXor (fun x => φ.G (upd x φ.v2 φ.s2)) := by
  refine ⟨φ.v3, φ.pt true false false false, φ.s3, φ.v1, φ.v4, xor φ.s1 φ.s4, h.h14,
    Ne.symm h.h13, ?_, fun x => ?_⟩
  · show φ.G (upd (upd (φ.pt true false false false) φ.v3 true) φ.v2 φ.s2) ≠
      φ.G (upd (upd (φ.pt true false false false) φ.v3 false) φ.v2 φ.s2)
    rw [upd_pt3 h, upd_pt3 h, upd_pt2 h, upd_pt2 h, G_pt h, G_pt h, Bool.xor_self]
    generalize φ.s3 = t
    cases t <;> decide
  · show φ.G (upd (upd x φ.v3 φ.s3) φ.v2 φ.s2) = _
    rw [G_upd2 h]
    simp only [upd, ite_eq_right h.h13, ite_eq_right (Ne.symm h.h34), ↓reduceIte]
    rw [Bool.xor_self, Bool.xor_self, H_00, xor4]

/-- `p₂ = 1`: fixing `p₄ = 0` leaves `p₁ ⊕ p₃`. -/
theorem cof2_1 (h : φ.Nd) : CofXor (fun x => φ.G (upd x φ.v2 (!φ.s2))) := by
  refine ⟨φ.v4, φ.pt true true false false, φ.s4, φ.v1, φ.v3, xor φ.s1 φ.s3, h.h13,
    Ne.symm h.h14, ?_, fun x => ?_⟩
  · show φ.G (upd (upd (φ.pt true true false false) φ.v4 true) φ.v2 (!φ.s2)) ≠
      φ.G (upd (upd (φ.pt true true false false) φ.v4 false) φ.v2 (!φ.s2))
    rw [upd_pt4 h, upd_pt4 h, upd_pt2 h, upd_pt2 h, G_pt h, G_pt h, not_xor_self]
    generalize φ.s4 = t
    cases t <;> decide
  · show φ.G (upd (upd x φ.v4 φ.s4) φ.v2 (!φ.s2)) = _
    rw [G_upd2 h]
    simp only [upd, ite_eq_right h.h14, ite_eq_right h.h34, ↓reduceIte]
    rw [not_xor_self, Bool.xor_self, H_1_0, xor4]

/-- `p₃ = 0`: fixing `p₂ = 0` leaves `p₁ ⊕ p₄`. -/
theorem cof3_0 (h : φ.Nd) : CofXor (fun x => φ.G (upd x φ.v3 φ.s3)) := by
  refine ⟨φ.v2, φ.pt false false false true, φ.s2, φ.v1, φ.v4, xor φ.s1 φ.s4, h.h14,
    Ne.symm h.h12, ?_, fun x => ?_⟩
  · show φ.G (upd (upd (φ.pt false false false true) φ.v2 true) φ.v3 φ.s3) ≠
      φ.G (upd (upd (φ.pt false false false true) φ.v2 false) φ.v3 φ.s3)
    rw [upd_pt2 h, upd_pt2 h, upd_pt3 h, upd_pt3 h, G_pt h, G_pt h, Bool.xor_self]
    generalize φ.s2 = t
    cases t <;> decide
  · show φ.G (upd (upd x φ.v2 φ.s2) φ.v3 φ.s3) = _
    rw [G_upd3 h]
    simp only [upd, ite_eq_right h.h12, ite_eq_right (Ne.symm h.h24), ↓reduceIte]
    rw [Bool.xor_self, Bool.xor_self, H_00, xor4]

/-- `p₃ = 1`: fixing `p₁ = 0` leaves `p₂ ⊕ p₄`. -/
theorem cof3_1 (h : φ.Nd) : CofXor (fun x => φ.G (upd x φ.v3 (!φ.s3))) := by
  refine ⟨φ.v1, φ.pt false true false false, φ.s1, φ.v2, φ.v4, xor φ.s2 φ.s4, h.h24,
    h.h12, ?_, fun x => ?_⟩
  · show φ.G (upd (upd (φ.pt false true false false) φ.v1 true) φ.v3 (!φ.s3)) ≠
      φ.G (upd (upd (φ.pt false true false false) φ.v1 false) φ.v3 (!φ.s3))
    rw [upd_pt1, upd_pt1, upd_pt3 h, upd_pt3 h, G_pt h, G_pt h, not_xor_self]
    generalize φ.s1 = t
    cases t <;> decide
  · show φ.G (upd (upd x φ.v1 φ.s1) φ.v3 (!φ.s3)) = _
    rw [G_upd3 h]
    simp only [upd, ite_eq_right (Ne.symm h.h12), ite_eq_right (Ne.symm h.h14), ↓reduceIte]
    rw [Bool.xor_self, not_xor_self, H_0_1, xor4]

/-- `p₄ = 0`: fixing `p₂ = 1` leaves `p₁ ⊕ p₃`. -/
theorem cof4_0 (h : φ.Nd) : CofXor (fun x => φ.G (upd x φ.v4 φ.s4)) := by
  refine ⟨φ.v2, φ.pt false false true false, !φ.s2, φ.v1, φ.v3, xor φ.s1 φ.s3, h.h13,
    Ne.symm h.h12, ?_, fun x => ?_⟩
  · show φ.G (upd (upd (φ.pt false false true false) φ.v2 true) φ.v4 φ.s4) ≠
      φ.G (upd (upd (φ.pt false false true false) φ.v2 false) φ.v4 φ.s4)
    rw [upd_pt2 h, upd_pt2 h, upd_pt4 h, upd_pt4 h, G_pt h, G_pt h, Bool.xor_self]
    generalize φ.s2 = t
    cases t <;> decide
  · show φ.G (upd (upd x φ.v2 (!φ.s2)) φ.v4 φ.s4) = _
    rw [G_upd4 h]
    simp only [upd, ite_eq_right h.h12, ite_eq_right (Ne.symm h.h23), ↓reduceIte]
    rw [not_xor_self, Bool.xor_self, H_1_0, xor4]

theorem cof2 (h : φ.Nd) (a : Bool) : CofXor (fun x => φ.G (upd x φ.v2 a)) := by
  by_cases ha : a = φ.s2
  · rw [ha]; exact cof2_0 h
  · have : a = !φ.s2 := by cases a <;> cases hs : φ.s2 <;> simp_all
    rw [this]; exact cof2_1 h

theorem cof3 (h : φ.Nd) (a : Bool) : CofXor (fun x => φ.G (upd x φ.v3 a)) := by
  by_cases ha : a = φ.s3
  · rw [ha]; exact cof3_0 h
  · have : a = !φ.s3 := by cases a <;> cases hs : φ.s3 <;> simp_all
    rw [this]; exact cof3_1 h

/-- Every input has a cofactor needing four `U₂` gates. -/
theorem cof_mem (h : φ.Nd) {a : Nat} (ha : φ.Mem a) : ∃ c, CofXor (fun x => φ.G (upd x a c)) := by
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨_, cof1 h⟩
  · exact ⟨_, cof2_0 h⟩
  · exact ⟨_, cof3_0 h⟩
  · exact ⟨_, cof4_0 h⟩

/-- `G` depends on every input. -/
theorem dep_mem (h : φ.Nd) {a : Nat} (ha : φ.Mem a) :
    ∃ x0, φ.G (upd x0 a true) ≠ φ.G (upd x0 a false) := by
  rcases ha with rfl | rfl | rfl | rfl
  · refine ⟨φ.pt false false false false, ?_⟩
    rw [upd_pt1, upd_pt1, G_pt h, G_pt h]
    generalize φ.s1 = t
    cases t <;> decide
  · refine ⟨φ.pt false false true false, ?_⟩
    rw [upd_pt2 h, upd_pt2 h, G_pt h, G_pt h]
    generalize φ.s2 = t
    cases t <;> decide
  · refine ⟨φ.pt false true false false, ?_⟩
    rw [upd_pt3 h, upd_pt3 h, G_pt h, G_pt h]
    generalize φ.s3 = t
    cases t <;> decide
  · refine ⟨φ.pt false false false false, ?_⟩
    rw [upd_pt4 h, upd_pt4 h, G_pt h, G_pt h]
    generalize φ.s4 = t
    cases t <;> decide

/-- `G` is constant on no half-space `x_a = bb`. -/
theorem half_nonconst (h : φ.Nd) {a : Nat} (ha : φ.Mem a) (bb γ : Bool)
    (hc : ∀ x, x a = bb → φ.G x = γ) : False := by
  rcases ha with rfl | rfl | rfl | rfl
  · have e1 := hc (φ.pt (xor bb φ.s1) false false true) (by rw [pt_v1, xor_xor_cancel])
    have e2 := hc (φ.pt (xor bb φ.s1) false false false) (by rw [pt_v1, xor_xor_cancel])
    rw [G_pt h] at e1 e2
    generalize xor bb φ.s1 = t at e1 e2
    cases t <;> cases γ <;> revert e1 e2 <;> decide
  · have e1 := hc (φ.pt true (xor bb φ.s2) false false) (by rw [pt_v2 h, xor_xor_cancel])
    have e2 := hc (φ.pt false (xor bb φ.s2) false true) (by rw [pt_v2 h, xor_xor_cancel])
    have e3 := hc (φ.pt false (xor bb φ.s2) false false) (by rw [pt_v2 h, xor_xor_cancel])
    rw [G_pt h] at e1 e2 e3
    generalize xor bb φ.s2 = t at e1 e2 e3
    cases t <;> cases γ <;> revert e1 e2 e3 <;> decide
  · have e1 := hc (φ.pt false true (xor bb φ.s3) false) (by rw [pt_v3 h, xor_xor_cancel])
    have e2 := hc (φ.pt false false (xor bb φ.s3) true) (by rw [pt_v3 h, xor_xor_cancel])
    have e3 := hc (φ.pt false false (xor bb φ.s3) false) (by rw [pt_v3 h, xor_xor_cancel])
    rw [G_pt h] at e1 e2 e3
    generalize xor bb φ.s3 = t at e1 e2 e3
    cases t <;> cases γ <;> revert e1 e2 e3 <;> decide
  · have e1 := hc (φ.pt true false false (xor bb φ.s4)) (by rw [pt_v4 h, xor_xor_cancel])
    have e2 := hc (φ.pt false false false (xor bb φ.s4)) (by rw [pt_v4 h, xor_xor_cancel])
    have e3 := hc (φ.pt true false false (xor bb φ.s4)) (by rw [pt_v4 h, xor_xor_cancel])
    have e4 := hc (φ.pt false false false (xor bb φ.s4)) (by rw [pt_v4 h, xor_xor_cancel])
    rw [G_pt h] at e1 e2 e3 e4
    generalize xor bb φ.s4 = t at e1 e2 e3 e4
    cases t <;> cases γ <;> revert e1 e2 e3 e4 <;> decide

end Frame

/-- A five-gate circuit over `φ` computing `G` whose only XOR gate `w` is not the output. -/
structure Core (φ : Frame) (K : Circuit) (w : Nat) : Prop where
  nd : φ.Nd
  wf : WFFrom 0 K
  len : K.length = 5
  comp : ∀ y, circuitOutput K y = φ.G y
  inputs : ∀ t, t < K.length → ∀ i, Rd K t (.inp i) → φ.Mem i
  xuniq : ∀ t, t < K.length → ∀ s, (K.getD t GATE_DEFAULT).fn = .xorLike s → t = w
  hw : w < 4
  fw : ∃ s, (K.getD w GATE_DEFAULT).fn = .xorLike s

namespace Core
variable {φ : Frame} {K : Circuit} {w : Nat}

theorem wK (hC : Core φ K w) : w < K.length := by have := hC.hw; have := hC.len; omega

theorem pos (hC : Core φ K w) : 0 < K.length := by have := hC.len; omega

theorem rev (hC : Core φ K w) : Core φ.rev K w :=
  ⟨hC.nd.rev, hC.wf, hC.len, fun y => by rw [Frame.G_rev]; exact hC.comp y,
    fun t ht i hi => (hC.inputs t ht i hi).rev, hC.xuniq, hC.hw, hC.fw⟩

theorem xor_eq (hC : Core φ K w) {t : Nat} (ht : t < K.length) {s : Bool}
    (hf : (K.getD t GATE_DEFAULT).fn = .xorLike s) : t = w :=
  hC.xuniq t ht s hf

theorem X_le_one (hC : Core φ K w) : Xcount K ≤ 1 := by
  have := L4R9ListCore.nodup_subset_length_le (L4R9ListCore.xorPositions K) [w]
    (L4R9ListCore.xorPositions_nodup K) (fun t ht => by
      unfold L4R9ListCore.xorPositions at ht
      obtain ⟨htr, htx⟩ := List.mem_filter.mp ht
      have htK := List.mem_range.mp htr
      cases hf : (K.getD t GATE_DEFAULT).fn with
      | xorLike s => rw [hC.xor_eq htK hf]; exact List.mem_singleton_self w
      | andLike a b c => simp [L4Parity.isXorGateB, List.getD_eq_getElem?_getD] at htx hf; simp_all)
  rw [L4R9ListCore.xorPositions_length] at this
  simpa using this

theorem and_of_ne (hC : Core φ K w) {t : Nat} (ht : t < K.length) (hne : t ≠ w) :
    ∃ α β γ, (K.getD t GATE_DEFAULT).fn = .andLike α β γ := by
  cases hf : (K.getD t GATE_DEFAULT).fn with
  | andLike α β γ => exact ⟨α, β, γ, rfl⟩
  | xorLike s => exact absurd (hC.xor_eq ht hf) hne

theorem fix_comp (hC : Core φ K w) (i : Nat) (b : Bool) :
    ∀ x, circuitOutput (fixInput i b K) x = φ.G (upd x i b) := by
  intro x
  rw [circuitOutput_fixInput, hC.comp]

theorem fix2_comp (hC : Core φ K w) (i1 i2 : Nat) (b1 b2 : Bool) :
    ∀ x, circuitOutput (fixInput i2 b2 (fixInput i1 b1 K)) x = φ.G (upd (upd x i2 b2) i1 b1) := by
  intro x
  rw [circuitOutput_fixInput, circuitOutput_fixInput, hC.comp]

/-- **Two degenerate gates after one fixation**, one of them `w`, are too many for a
`CofXor` cofactor. -/
theorem count1_false (hC : Core φ K w) {i : Nat} {b : Bool}
    (hcof : CofXor (fun x => φ.G (upd x i b))) {t : Nat} (ht : t < K.length) (htw : t ≠ w)
    (hdw : DegenAllX (fixInput i b K) w) (hdt : DegenAllX (fixInput i b K) t) : False := by
  obtain ⟨sw, hsw⟩ := hC.fw
  obtain ⟨d, hdwf, hdX, hdcomp, hdlen⟩ := shortenU2 (WFFrom_fixInput 0 i b K hC.wf)
    (hC.fix_comp i b) hcof.hnc hcof.hnp (by rw [KnuthU2.Xcount_fixInput]; exact hC.X_le_one)
    (S := [w, t])
    (by simp [Ne.symm htw]) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by rw [fixInput_length]; exact hC.wK, hdw⟩
      · exact ⟨by rw [fixInput_length]; exact ht, hdt⟩)
    (w := w) (by simp) (sw := sw) (by rw [fix_fn i b K hC.wK]; exact hsw)
  rw [fixInput_length, hC.len] at hdlen
  exact hcof.le_three_false hdwf hdX (by simp at hdlen; omega) hdcomp

/-- **Three degenerate gates after two fixations**, one of them `w`, are too many when two
inputs remain in an XOR. -/
theorem count2_false (hC : Core φ K w) {i1 i2 : Nat} {b1 b2 : Bool} {a c : Nat} {e : Bool}
    (hac : a ≠ c) (hF : ∀ x, φ.G (upd (upd x i2 b2) i1 b1) = xor (xor (x a) (x c)) e)
    {t1 t2 : Nat} (ht1 : t1 < K.length) (ht2 : t2 < K.length) (hnd : [w, t1, t2].Nodup)
    (hdw : DegenAllX (fixInput i2 b2 (fixInput i1 b1 K)) w)
    (hd1 : DegenAllX (fixInput i2 b2 (fixInput i1 b1 K)) t1)
    (hd2 : DegenAllX (fixInput i2 b2 (fixInput i1 b1 K)) t2) : False := by
  obtain ⟨sw, hsw⟩ := hC.fw
  have hlen2 : (fixInput i2 b2 (fixInput i1 b1 K)).length = K.length := by simp
  obtain ⟨d, hdwf, hdX, hdcomp, hdlen⟩ := shortenU2
    (WFFrom_fixInput 0 i2 b2 _ (WFFrom_fixInput 0 i1 b1 K hC.wf))
    (F := fun x => xor (xor (x a) (x c)) e)
    (fun x => by rw [hC.fix2_comp i1 i2 b1 b2 x, hF]) (xor_not_const hac e)
    (fun i s => xor_not_proj hac e i s)
    (by rw [KnuthU2.Xcount_fixInput, KnuthU2.Xcount_fixInput]; exact hC.X_le_one) hnd
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by rw [hlen2]; exact hC.wK, hdw⟩
      · exact ⟨by rw [hlen2]; exact ht1, hd1⟩
      · exact ⟨by rw [hlen2]; exact ht2, hd2⟩)
    (w := w) (by simp) (sw := sw)
    (by rw [fix_fn i2 b2 _ (by rw [fixInput_length]; exact hC.wK), fix_fn i1 b1 K hC.wK]; exact hsw)
  have h3 := xor_ge_three hdwf hdX hac e hdcomp
  rw [hlen2, hC.len] at hdlen
  simp at hdlen
  omega

/-- A reader of an input the output depends on exists. -/
theorem reader (hC : Core φ K w) {a : Nat} (ha : φ.Mem a) : ∃ t, t < K.length ∧ Rd K t (.inp a) := by
  obtain ⟨x0, hdep⟩ := Frame.dep_mem hC.nd ha
  exact reader_of_dep hC.comp x0 hdep

/-- The output reads no input: an input operand would block it on a half-space. -/
theorem out_no_inp (hC : Core φ K w) (i : Nat) : ¬ Rd K (K.length - 1) (.inp i) := by
  intro hrd
  have hl : K.length - 1 < K.length := by have := hC.len; omega
  have hne : K.length - 1 ≠ w := by have := hC.hw; have := hC.len; omega
  obtain ⟨α, β, γ, hf⟩ := hC.and_of_ne hl hne
  have hmem := hC.inputs _ hl i hrd
  have hval : ∀ x, φ.G x = xor ((xor (getWire x (runCircuitAux x [] K) (K.getD (K.length - 1)
      GATE_DEFAULT).lhs) α) && (xor (getWire x (runCircuitAux x [] K) (K.getD (K.length - 1)
        GATE_DEFAULT).rhs) β)) γ := by
    intro x
    rw [← hC.comp x, out_eq_last hC.pos, val_gate hC.wf hl x, hf]
    rfl
  rcases hrd with e | e
  · apply Frame.half_nonconst hC.nd hmem α γ
    intro x hx
    rw [hval x, e]
    simp [getWire, hx]
  · apply Frame.half_nonconst hC.nd hmem β γ
    intro x hx
    rw [hval x, e]
    simp [getWire, hx]

end Core

/-- `y` with input `k` negated. -/
def flip (y : Nat → Bool) (k : Nat) : Nat → Bool := upd y k (!y k)

namespace Frame
variable {φ : Frame}

theorem neg_xor_cancel (p s : Bool) : xor (!(xor p s)) s = !p := by
  cases p <;> cases s <;> rfl

theorem flip_pt1 (p1 p2 p3 p4 : Bool) : flip (φ.pt p1 p2 p3 p4) φ.v1 = φ.pt (!p1) p2 p3 p4 := by
  unfold flip
  rw [pt_v1, upd_pt1, neg_xor_cancel]

theorem flip_pt2 (h : φ.Nd) (p1 p2 p3 p4 : Bool) :
    flip (φ.pt p1 p2 p3 p4) φ.v2 = φ.pt p1 (!p2) p3 p4 := by
  unfold flip
  rw [pt_v2 h, upd_pt2 h, neg_xor_cancel]

theorem flip_pt3 (h : φ.Nd) (p1 p2 p3 p4 : Bool) :
    flip (φ.pt p1 p2 p3 p4) φ.v3 = φ.pt p1 p2 (!p3) p4 := by
  unfold flip
  rw [pt_v3 h, upd_pt3 h, neg_xor_cancel]

theorem flip_pt4 (h : φ.Nd) (p1 p2 p3 p4 : Bool) :
    flip (φ.pt p1 p2 p3 p4) φ.v4 = φ.pt p1 p2 p3 (!p4) := by
  unfold flip
  rw [pt_v4 h, upd_pt4 h, neg_xor_cancel]

/-- `p₁ = 0, p₃ = 1`: the edge function is `p₂ ⊕ p₄`. -/
theorem res13 (h : φ.Nd) (x : Nat → Bool) :
    φ.G (upd (upd x φ.v3 (!φ.s3)) φ.v1 φ.s1) = xor (xor (x φ.v2) (x φ.v4)) (xor φ.s2 φ.s4) := by
  rw [G_upd1 h]
  simp only [upd, ite_eq_right h.h23, ite_eq_right (Ne.symm h.h34), ↓reduceIte]
  rw [Bool.xor_self, not_xor_self, H_0_1, xor4]

/-- `p₂ = 0, p₃ = 0`: the edge function is `p₁ ⊕ p₄`. -/
theorem res23 (h : φ.Nd) (x : Nat → Bool) :
    φ.G (upd (upd x φ.v3 φ.s3) φ.v2 φ.s2) = xor (xor (x φ.v1) (x φ.v4)) (xor φ.s1 φ.s4) := by
  rw [G_upd2 h]
  simp only [upd, ite_eq_right h.h13, ite_eq_right (Ne.symm h.h34), ↓reduceIte]
  rw [Bool.xor_self, Bool.xor_self, H_00, xor4]

/-- `p₂ = 1, p₄ = 0`: the edge function is `p₁ ⊕ p₃`. -/
theorem res24 (h : φ.Nd) (x : Nat → Bool) :
    φ.G (upd (upd x φ.v4 φ.s4) φ.v2 (!φ.s2)) = xor (xor (x φ.v1) (x φ.v3)) (xor φ.s1 φ.s3) := by
  rw [G_upd2 h]
  simp only [upd, ite_eq_right h.h14, ite_eq_right h.h34, ↓reduceIte]
  rw [not_xor_self, Bool.xor_self, H_1_0, xor4]

/-- Flipping a remaining input of an XOR restriction changes the value. -/
theorem xor_flip_ne {F : (Nat → Bool) → Bool} {a c : Nat} {e : Bool} (hac : a ≠ c)
    (hF : ∀ x, F x = xor (xor (x a) (x c)) e) (y : Nat → Bool) {k : Nat} (hk : k = a ∨ k = c) :
    F (flip y k) ≠ F y := by
  rw [hF, hF]
  unfold flip
  rcases hk with rfl | rfl
  · simp only [upd, ↓reduceIte, ite_eq_right (Ne.symm hac)]
    cases y k <;> cases y c <;> cases e <;> decide
  · simp only [upd, ↓reduceIte, ite_eq_right hac]
    cases y a <;> cases y k <;> cases e <;> decide

theorem flip_upd_comm (z : Nat → Bool) {k i : Nat} (hki : k ≠ i) (b : Bool) :
    flip (upd z i b) k = upd (flip z k) i b := by
  funext m
  simp only [flip, upd, ite_eq_right hki]
  by_cases hm : m = k
  · subst hm; simp [hki]
  · simp [hm]

/-- Flipping a remaining input of a double XOR restriction changes the value. -/
theorem flip_res {i1 i2 : Nat} {b1 b2 : Bool} {a c : Nat} {e : Bool}
    (hres : ∀ x, φ.G (upd (upd x i2 b2) i1 b1) = xor (xor (x a) (x c)) e) (hac : a ≠ c)
    {k : Nat} (hk : k = a ∨ k = c) (hk1 : k ≠ i1) (hk2 : k ≠ i2) (x : Nat → Bool) :
    φ.G (flip (upd (upd x i2 b2) i1 b1) k) ≠ φ.G (upd (upd x i2 b2) i1 b1) := by
  rw [flip_upd_comm _ hk1, flip_upd_comm _ hk2]
  exact xor_flip_ne (F := fun z => φ.G (upd (upd z i2 b2) i1 b1)) hac hres x hk

set_option linter.unusedSimpArgs false in

/-- Two inputs flipped together: `H` has no period supported on two edges. -/
theorem pair_witness (h : φ.Nd) {a b : Nat} (ha : φ.Mem a) (hb : φ.Mem b) (hab : a ≠ b) :
    ∃ y, φ.G (flip (flip y a) b) ≠ φ.G y := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hab
    | (refine ⟨φ.pt true false false false, ?_⟩
       simp only [flip_pt1, flip_pt2 h, flip_pt3 h, flip_pt4 h, G_pt h]
       decide)
    | (refine ⟨φ.pt true true false false, ?_⟩
       simp only [flip_pt1, flip_pt2 h, flip_pt3 h, flip_pt4 h, G_pt h]
       decide)

end Frame
namespace Core
variable {φ : Frame} {K : Circuit} {w : Nat}

/-- An AND gate reading input `v`: its other operand `u` and the polarities in order. -/
theorem and_slot (hC : Core φ K w) {t : Nat} (ht : t < K.length) {α β γ : Bool}
    (hf : (K.getD t GATE_DEFAULT).fn = .andLike α β γ) {v : Nat} (hrd : Rd K t (.inp v)) :
    ∃ (u : Wire) (a b : Bool), Rd K t u ∧ wireRefOk t u ∧
      ∀ x, (runCircuitAux x [] K).getD t false =
        xor ((xor (x v) a) && (xor (getWire x (runCircuitAux x [] K) u) b)) γ := by
  have hok := refOk hC.wf ht
  rcases hrd with e | e
  · refine ⟨(K.getD t GATE_DEFAULT).rhs, α, β, Or.inr rfl, hok.2, fun x => ?_⟩
    rw [val_gate hC.wf ht x, hf, e]
    rfl
  · refine ⟨(K.getD t GATE_DEFAULT).lhs, β, α, Or.inl rfl, hok.1, fun x => ?_⟩
    rw [val_gate hC.wf ht x, hf, e]
    show xor ((xor _ α) && (xor (x v) β)) γ = _
    rw [Bool.and_comm]

/-- The output agrees at two points on which all gates agree. -/
theorem out_of_blind (hC : Core φ K w) {y y' : Nat → Bool}
    (hall : (runCircuitAux y [] K).getD (K.length - 1) false =
      (runCircuitAux y' [] K).getD (K.length - 1) false) : φ.G y = φ.G y' := by
  rw [← hC.comp, ← hC.comp, out_eq_last hC.pos, out_eq_last hC.pos]
  exact hall

/-- **A unique reader carries its input through.** If the AND gate `t` is the only reader of
`v` and flipping `v` at `y` changes the output, `t`'s other operand does not block `t` at `y`. -/
theorem u_nonblock (hC : Core φ K w) {t : Nat} {v : Nat} {u : Wire} {a b γ : Bool}
    (hu : wireRefOk t u) (huv : u ≠ .inp v)
    (hval : ∀ x, (runCircuitAux x [] K).getD t false =
      xor ((xor (x v) a) && (xor (getWire x (runCircuitAux x [] K) u) b)) γ)
    (honly : ∀ t', t' < K.length → Rd K t' (.inp v) → t' = t)
    {y : Nat → Bool} (hy : φ.G (flip y v) ≠ φ.G y) :
    xor (getWire y (runCircuitAux y [] K) u) b = true := by
  apply Classical.byContradiction
  intro hblock
  have hb : xor (getWire y (runCircuitAux y [] K) u) b = false := by
    cases hq : xor (getWire y (runCircuitAux y [] K) u) b
    · rfl
    · exact absurd hq hblock
  have hxx : ∀ i, ¬ (i = v) → y i = flip y v i := fun i hi => by simp [flip, upd, hi]
  have hread : ∀ B, ∀ t', t' < B → t' < K.length → t' ≠ t → ∀ i, i = v → ¬ Rd K t' (.inp i) :=
    fun _ t' _ ht'K ht'ne i hi hr => ht'ne (honly t' ht'K (hi ▸ hr))
  have huy : getWire (flip y v) (runCircuitAux (flip y v) [] K) u =
      getWire y (runCircuitAux y [] K) u := by
    cases u with
    | inp j =>
        have hjv : j ≠ v := fun e => huv (by rw [e])
        exact (hxx j hjv).symm
    | const c => rfl
    | gate k =>
        have hk : k < t := hu
        by_cases hkK : k < K.length
        · exact (blind_upto hC.wf (· = v) t t (hread t) hxx
            (fun h _ => absurd h (Nat.lt_irrefl t)) k hk hkK).symm
        · simp only [getWire]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [runCircuitAux_length]; omega),
            List.getElem?_eq_none (by rw [runCircuitAux_length]; omega)]
  have hty : (runCircuitAux y [] K).getD t false = (runCircuitAux (flip y v) [] K).getD t false := by
    rw [hval y, hval (flip y v), huy, hb]
    simp
  have hall := blind_upto hC.wf (· = v) t K.length (hread K.length) hxx (fun _ _ => hty)
  exact hy (hC.out_of_blind (hall _ (by have := hC.len; omega) (by have := hC.len; omega))).symm

/-- A gate carrying `v` unblocked on a restriction degenerates there. -/
theorem degen_carry {t : Nat} {v : Nat} {u : Wire} {a b γ : Bool}
    (hval : ∀ x, (runCircuitAux x [] K).getD t false =
      xor ((xor (x v) a) && (xor (getWire x (runCircuitAux x [] K) u) b)) γ)
    {i1 i2 : Nat} {b1 b2 : Bool} (hv1 : v ≠ i1) (hv2 : v ≠ i2)
    (hnb : ∀ x, xor (getWire (upd (upd x i2 b2) i1 b1)
      (runCircuitAux (upd (upd x i2 b2) i1 b1) [] K) u) b = true) :
    DegenAllX (fixInput i2 b2 (fixInput i1 b1 K)) t := by
  refine Or.inr ⟨.inp v, xor a γ, fun _ hk => (by cases hk), fun hh => (by cases hh), fun x => ?_⟩
  rw [runCircuitAux_fixInput, runCircuitAux_fixInput, hval, hnb x]
  simp only [getWire, upd, ite_eq_right hv1, ite_eq_right hv2, Bool.and_true]
  cases x v <;> cases a <;> cases γ <;> rfl

/-- An AND gate reading `v` on both sides degenerates. -/
theorem degen_dup {t : Nat} {v : Nat} {a b γ : Bool}
    (hval : ∀ x, (runCircuitAux x [] K).getD t false = xor ((xor (x v) a) && (xor (x v) b)) γ) :
    DegenAllX K t := by
  by_cases hab : a = b
  · subst hab
    refine Or.inr ⟨.inp v, xor a γ, fun _ hk => (by cases hk), fun hh => (by cases hh), fun x => ?_⟩
    rw [hval x]
    show _ = xor (x v) (xor a γ)
    cases x v <;> cases a <;> cases γ <;> rfl
  · refine Or.inl ⟨γ, fun x => ?_⟩
    rw [hval x]
    cases hx : x v <;> cases a <;> cases b <;> simp_all

/-- The readers of an input fixed by a `CofXor` restriction and read by `w` are `w` alone. -/
theorem only_reader (hC : Core φ K w) {a : Nat} {c : Bool}
    (hcof : CofXor (fun x => φ.G (upd x a c))) (hwa : Rd K w (.inp a)) :
    ∀ t, t < K.length → Rd K t (.inp a) → t = w := by
  intro t ht hrd
  apply Classical.byContradiction
  intro htw
  exact hC.count1_false hcof ht htw (degen_fix hC.wf hC.wK c hwa) (degen_fix hC.wf ht c hrd)

/-- A second reader of the outer fixed input of an XOR restriction is one too many. -/
theorem unique_reader (hC : Core φ K w) {i1 i2 : Nat} {b1 b2 : Bool} {a c : Nat} {e : Bool}
    (hac : a ≠ c) (hF : ∀ x, φ.G (upd (upd x i2 b2) i1 b1) = xor (xor (x a) (x c)) e)
    (hi12 : i2 ≠ i1) (hdw : DegenAllX (fixInput i2 b2 (fixInput i1 b1 K)) w)
    (hwv : ¬ Rd K w (.inp i2)) {t1 t2 : Nat} (ht1 : t1 < K.length) (ht2 : t2 < K.length)
    (h12 : t1 ≠ t2) (hr1 : Rd K t1 (.inp i2)) (hr2 : Rd K t2 (.inp i2)) : False := by
  have hw1 : w ≠ t1 := fun e => hwv (e ▸ hr1)
  have hw2 : w ≠ t2 := fun e => hwv (e ▸ hr2)
  have hd : ∀ t, t < K.length → Rd K t (.inp i2) →
      DegenAllX (fixInput i2 b2 (fixInput i1 b1 K)) t := fun t ht hr =>
    degen_fix (WFFrom_fixInput 0 i1 b1 K hC.wf) (by rw [fixInput_length]; exact ht) b2
      (hr.fix ht i1 b1 hi12)
  exact hC.count2_false hac hF ht1 ht2 (by simp [hw1, hw2, h12]) hdw (hd t1 ht1 hr1)
    (hd t2 ht2 hr2)

/-- The input `v` has exactly one reader, given two XOR restrictions fixing `v`. -/
theorem exists_unique_reader (hC : Core φ K w) {v : Nat} (hv : φ.Mem v) {i1 : Nat} {b1 b2 : Bool}
    {a c : Nat} {e : Bool} (hac : a ≠ c)
    (hF : ∀ x, φ.G (upd (upd x v b2) i1 b1) = xor (xor (x a) (x c)) e)
    (hi12 : v ≠ i1) (hdw : DegenAllX (fixInput v b2 (fixInput i1 b1 K)) w)
    (hwv : ¬ Rd K w (.inp v)) :
    ∃ R, R < K.length ∧ Rd K R (.inp v) ∧ ∀ t, t < K.length → Rd K t (.inp v) → t = R := by
  obtain ⟨R, hR, hRr⟩ := hC.reader hv
  refine ⟨R, hR, hRr, fun t ht hr => ?_⟩
  apply Classical.byContradiction
  intro htR
  exact hC.unique_reader hac hF hi12 hdw hwv hR ht (Ne.symm htR) hRr hr

/-- **A degenerate `w` is refuted**: fixing an input `w` does not read deletes `w` and a
reader of that input. -/
theorem w_degen_false (hC : Core φ K w) (hdeg : DegenAllX K w) {a : Nat}
    (hwonly : ∀ i, Rd K w (.inp i) → i = a) : False := by
  have hN := hC.nd
  obtain ⟨i, hi, hia⟩ : ∃ i, φ.Mem i ∧ i ≠ a := by
    by_cases ha : a = φ.v1
    · exact ⟨φ.v2, Or.inr (Or.inl rfl), by rw [ha]; exact Ne.symm hN.h12⟩
    · exact ⟨φ.v1, Or.inl rfl, Ne.symm ha⟩
  obtain ⟨c, hcof⟩ := Frame.cof_mem hN hi
  obtain ⟨t, ht, hrd⟩ := hC.reader hi
  have htw : t ≠ w := fun e => hia (hwonly i (e ▸ hrd))
  exact hC.count1_false hcof ht htw (degen_fix_mono i c hdeg) (degen_fix hC.wf ht c hrd)

theorem core_alpha (hC : Core φ K w) {a b : Nat} (hab : a ≠ b)
    (hs : ((K.getD w GATE_DEFAULT).lhs = .inp a ∧ (K.getD w GATE_DEFAULT).rhs = .inp b) ∨
      ((K.getD w GATE_DEFAULT).lhs = .inp b ∧ (K.getD w GATE_DEFAULT).rhs = .inp a)) : False := by
  have hN := hC.nd
  have hwa : Rd K w (.inp a) := by
    rcases hs with ⟨e, _⟩ | ⟨_, e⟩
    · exact Or.inl e
    · exact Or.inr e
  have hwb : Rd K w (.inp b) := by
    rcases hs with ⟨_, e⟩ | ⟨e, _⟩
    · exact Or.inr e
    · exact Or.inl e
  have ha := hC.inputs w hC.wK a hwa
  have hb := hC.inputs w hC.wK b hwb
  obtain ⟨ca, hca⟩ := Frame.cof_mem hN ha
  obtain ⟨cb, hcb⟩ := Frame.cof_mem hN hb
  have onlya := hC.only_reader hca hwa
  have onlyb := hC.only_reader hcb hwb
  obtain ⟨sw, hsw⟩ := hC.fw
  have hW : ∀ x, (runCircuitAux x [] K).getD w false = xor (xor (x a) (x b)) sw := by
    intro x
    rw [val_gate hC.wf hC.wK x, hsw]
    rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; rfl
    · rw [e1, e2]
      show xor (xor (x b) (x a)) sw = _
      cases x a <;> cases x b <;> cases sw <;> rfl
  obtain ⟨y, hy⟩ := Frame.pair_witness hN ha hb hab
  apply hy
  have hxx : ∀ i, ¬ (i = a ∨ i = b) → flip (flip y a) b i = y i := by
    intro i hi
    simp only [flip, upd]
    rw [ite_eq_right (fun e => hi (Or.inr e)), ite_eq_right (fun e => hi (Or.inl e))]
  have hall := blind_upto hC.wf (fun i => i = a ∨ i = b) w K.length
    (fun t _ htK htw i hi hr => by
      rcases hi with rfl | rfl
      · exact htw (onlya t htK hr)
      · exact htw (onlyb t htK hr)) hxx
    (fun _ _ => by
      rw [hW, hW]
      simp only [flip, upd, ite_eq_right hab, ite_eq_right (Ne.symm hab)]
      cases y a <;> cases y b <;> rfl)
  exact hC.out_of_blind (hall _ (by have := hC.len; omega) (by have := hC.len; omega))

theorem core_beta2 (hC : Core φ K w) {g : Nat}
    (hs : ((K.getD w GATE_DEFAULT).lhs = .inp φ.v2 ∧ (K.getD w GATE_DEFAULT).rhs = .gate g) ∨
      ((K.getD w GATE_DEFAULT).lhs = .gate g ∧ (K.getD w GATE_DEFAULT).rhs = .inp φ.v2)) :
    False := by
  have hN := hC.nd
  have hw2 : Rd K w (.inp φ.v2) := by
    rcases hs with ⟨e, _⟩ | ⟨_, e⟩
    · exact Or.inl e
    · exact Or.inr e
  have hwonly : ∀ i, Rd K w (.inp i) → i = φ.v2 := by
    intro i hr
    rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rcases hr with e | e
      · rw [e1] at e; injection e with e'; exact e'.symm
      · rw [e2] at e; cases e
    · rcases hr with e | e
      · rw [e1] at e; cases e
      · rw [e2] at e; injection e with e'; exact e'.symm
  have hw3 : ¬ Rd K w (.inp φ.v3) := fun hr => hN.h23 (hwonly _ hr).symm
  have hw4 : ¬ Rd K w (.inp φ.v4) := fun hr => hN.h24 (hwonly _ hr).symm
  have hdw23 : DegenAllX (fixInput φ.v3 φ.s3 (fixInput φ.v2 φ.s2 K)) w :=
    degen_fix_mono _ _ (degen_fix hC.wf hC.wK φ.s2 hw2)
  -- unique readers of `v₃` (at `p₂ = p₃ = 0`) and `v₄` (at `p₂ = 1, p₄ = 0`)
  obtain ⟨R3, hR3, hR3r, only3⟩ := hC.exists_unique_reader (Or.inr (Or.inr (Or.inl rfl)))
    hN.h14 (Frame.res23 hN) (Ne.symm hN.h23) hdw23 hw3
  obtain ⟨R4, hR4, hR4r, only4⟩ := hC.exists_unique_reader (Or.inr (Or.inr (Or.inr rfl)))
    hN.h13 (Frame.res24 hN) (Ne.symm hN.h24)
    (degen_fix_mono _ _ (degen_fix hC.wf hC.wK (!φ.s2) hw2)) hw4
  have hR3w : R3 ≠ w := fun e => hw3 (e ▸ hR3r)
  have hR4w : R4 ≠ w := fun e => hw4 (e ▸ hR4r)
  by_cases h34 : R3 = R4
  · -- `R` reads `p₃, p₄`; at `p₃`'s blocking value it hides `p₄`
    obtain ⟨α, β, γ, hf⟩ := hC.and_of_ne hR3 hR3w
    obtain ⟨u, a3, b3, _, _, hval⟩ := hC.and_slot hR3 hf hR3r
    have honly4 : ∀ t, t < K.length → Rd K t (.inp φ.v4) → t = R3 := by
      intro t ht hr; rw [h34]; exact only4 t ht hr
    obtain ⟨y, hydef⟩ : ∃ y, y = φ.pt false false (xor a3 φ.s3) false := ⟨_, rfl⟩
    have hy3 : y φ.v3 = a3 := by
      rw [hydef, Frame.pt_v3 hN, Frame.xor_xor_cancel]
    have hxx : ∀ i, ¬ (i = φ.v4) → y i = flip y φ.v4 i := fun i hi => by simp [flip, upd, hi]
    have hRy : (runCircuitAux y [] K).getD R3 false =
        (runCircuitAux (flip y φ.v4) [] K).getD R3 false := by
      have hy3' : flip y φ.v4 φ.v3 = a3 := by
        rw [← hxx φ.v3 hN.h34]
        exact hy3
      rw [hval y, hval (flip y φ.v4), hy3, hy3']
      simp
    have hall := blind_upto hC.wf (· = φ.v4) R3 K.length
      (fun t _ htK htR i hi hr => htR (honly4 t htK (hi ▸ hr))) hxx (fun _ _ => hRy)
    have hG := hC.out_of_blind (hall _ (by have := hC.len; omega) (by have := hC.len; omega))
    rw [hydef, Frame.flip_pt4 hN, Frame.G_pt hN, Frame.G_pt hN] at hG
    revert hG
    generalize xor a3 φ.s3 = c
    cases c <;> decide
  · -- `R₄` is carried through `p₂ = p₃ = 0` and degenerates there
    obtain ⟨α, β, γ, hf⟩ := hC.and_of_ne hR4 hR4w
    obtain ⟨u, a4, b4, _, hu, hval⟩ := hC.and_slot hR4 hf hR4r
    have hd4 : DegenAllX (fixInput φ.v3 φ.s3 (fixInput φ.v2 φ.s2 K)) R4 := by
      by_cases hdup : u = .inp φ.v4
      · subst hdup
        exact degen_fix_mono _ _ (degen_fix_mono _ _ (degen_dup hval))
      · apply degen_carry hval (Ne.symm hN.h24) (Ne.symm hN.h34)
        intro x
        exact hC.u_nonblock hu hdup hval only4
          (Frame.flip_res (Frame.res23 hN) hN.h14 (Or.inr rfl) (Ne.symm hN.h24)
            (Ne.symm hN.h34) x)
    exact hC.count2_false hN.h14 (Frame.res23 hN) hR3 hR4
      (by simp [Ne.symm hR3w, Ne.symm hR4w, h34]) hdw23
      (degen_fix (WFFrom_fixInput 0 _ _ K hC.wf) (by rw [fixInput_length]; exact hR3) φ.s3
        (hR3r.fix hR3 φ.v2 φ.s2 (Ne.symm hN.h23))) hd4

end Core

theorem six_false {a b c d e f : Nat} (ha : a < 5) (hb : b < 5) (hc : c < 5) (hd : d < 5)
    (he : e < 5) (hf : f < 5) (hnd : [a, b, c, d, e, f].Nodup) : False := by
  have := L4R9ListCore.nodup_subset_length_le [a, b, c, d, e, f] (List.range 5) hnd
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [List.mem_range]
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  simp at this

theorem five_mem {a b c d e : Nat} (ha : a < 5) (hb : b < 5) (hc : c < 5) (hd : d < 5)
    (he : e < 5) (hnd : [a, b, c, d, e].Nodup) {t : Nat} (ht : t < 5) :
    t = a ∨ t = b ∨ t = c ∨ t = d ∨ t = e := by
  apply Classical.byContradiction
  intro hno
  apply six_false ht ha hb hc hd he
  rw [List.nodup_cons]
  exact ⟨fun hm => hno (by simpa using hm), hnd⟩

/-- A gate reading two different inputs reads nothing else. -/
theorem slots_two {K : Circuit} {t a b : Nat} (hab : a ≠ b) (ha : Rd K t (.inp a))
    (hb : Rd K t (.inp b)) : ∀ z, Rd K t z → z = .inp a ∨ z = .inp b := by
  intro z hz
  rcases ha with ea | ea <;> rcases hb with eb | eb
  · rw [ea] at eb; injection eb with e; exact absurd e hab
  · rcases hz with ez | ez
    · exact Or.inl (ez.symm.trans ea)
    · exact Or.inr (ez.symm.trans eb)
  · rcases hz with ez | ez
    · exact Or.inr (ez.symm.trans eb)
    · exact Or.inl (ez.symm.trans ea)
  · rw [ea] at eb; injection eb with e; exact absurd e hab

/-- A gate reading only inputs other than `k` does not see a flip of `k`. -/
theorem val_flip_inputs {K : Circuit} (hwf : WFFrom 0 K) {t : Nat} (ht : t < K.length) {k : Nat}
    (hslots : ∀ z, Rd K t z → ∃ i, z = .inp i ∧ i ≠ k) (y : Nat → Bool) :
    (runCircuitAux (flip y k) [] K).getD t false = (runCircuitAux y [] K).getD t false := by
  rw [val_gate hwf ht, val_gate hwf ht]
  have hw : ∀ z, Rd K t z →
      getWire (flip y k) (runCircuitAux (flip y k) [] K) z = getWire y (runCircuitAux y [] K) z := by
    intro z hz
    obtain ⟨i, rfl, hik⟩ := hslots z hz
    show upd y k (!y k) i = y i
    simp [upd, hik]
  rw [hw _ (Or.inl rfl), hw _ (Or.inr rfl)]

namespace Frame
variable {φ : Frame}

/-- At `p₁ = 0`, `p₄ = 1`, flipping `p₂` or `p₄` changes `H` for either value of `p₃`. -/
theorem beta1_dep (h : φ.Nd) (c : Bool) :
    φ.G (flip (φ.pt false false c true) φ.v2) ≠ φ.G (φ.pt false false c true) ∧
      φ.G (flip (φ.pt false false c true) φ.v4) ≠ φ.G (φ.pt false false c true) := by
  rw [flip_pt2 h, flip_pt4 h, G_pt h, G_pt h, G_pt h]
  cases c <;> decide

/-- `∂H/∂p₁` at two points. -/
theorem d1_two (h : φ.Nd) :
    xor (φ.G (flip (φ.pt false false false false) φ.v1)) (φ.G (φ.pt false false false false)) =
        true ∧
      xor (φ.G (flip (φ.pt false false true false) φ.v1)) (φ.G (φ.pt false false true false)) =
        false := by
  rw [flip_pt1, flip_pt1, G_pt h, G_pt h, G_pt h, G_pt h]
  decide

/-- `∂H/∂p₁` is not constant on either half-space of `p₂`. -/
theorem d1_half2 (h : φ.Nd) (c : Bool) :
    ∃ y1 y2 : Nat → Bool, y1 φ.v2 = xor c φ.s2 ∧ y2 φ.v2 = xor c φ.s2 ∧
      xor (φ.G (flip y1 φ.v1)) (φ.G y1) = true ∧ xor (φ.G (flip y2 φ.v1)) (φ.G y2) = false := by
  cases c
  · refine ⟨φ.pt false false false false, φ.pt false false true false, pt_v2 h _ _ _ _,
      pt_v2 h _ _ _ _, ?_⟩
    rw [flip_pt1, flip_pt1, G_pt h, G_pt h, G_pt h, G_pt h]
    decide
  · refine ⟨φ.pt false true false false, φ.pt false true false true, pt_v2 h _ _ _ _,
      pt_v2 h _ _ _ _, ?_⟩
    rw [flip_pt1, flip_pt1, G_pt h, G_pt h, G_pt h, G_pt h]
    decide

end Frame
namespace Core
variable {φ : Frame} {K : Circuit} {w : Nat}

/-- An AND gate reading gate `k`: its other operand and the polarities in order. -/
theorem and_slot_gate (hC : Core φ K w) {t : Nat} (ht : t < K.length) {α β γ : Bool}
    (hf : (K.getD t GATE_DEFAULT).fn = .andLike α β γ) {k : Nat} (hrd : Rd K t (.gate k)) :
    ∃ (u : Wire) (a b : Bool), Rd K t u ∧ wireRefOk t u ∧
      ∀ x, (runCircuitAux x [] K).getD t false =
        xor ((xor ((runCircuitAux x [] K).getD k false) a) &&
          (xor (getWire x (runCircuitAux x [] K) u) b)) γ := by
  have hok := refOk hC.wf ht
  rcases hrd with e | e
  · refine ⟨(K.getD t GATE_DEFAULT).rhs, α, β, Or.inr rfl, hok.2, fun x => ?_⟩
    rw [val_gate hC.wf ht x, hf, e]
    rfl
  · refine ⟨(K.getD t GATE_DEFAULT).lhs, β, α, Or.inl rfl, hok.1, fun x => ?_⟩
    rw [val_gate hC.wf ht x, hf, e]
    show xor ((xor _ α) && (xor ((runCircuitAux x [] K).getD k false) β)) γ = _
    rw [Bool.and_comm]

theorem core_beta1 (hC : Core φ K w) {g : Nat}
    (hs : ((K.getD w GATE_DEFAULT).lhs = .inp φ.v1 ∧ (K.getD w GATE_DEFAULT).rhs = .gate g) ∨
      ((K.getD w GATE_DEFAULT).lhs = .gate g ∧ (K.getD w GATE_DEFAULT).rhs = .inp φ.v1)) :
    False := by
  have hN := hC.nd
  have hlen := hC.len
  have hw4 := hC.hw
  have hw1 : Rd K w (.inp φ.v1) := by
    rcases hs with ⟨e, _⟩ | ⟨_, e⟩
    · exact Or.inl e
    · exact Or.inr e
  have hwgr : Rd K w (.gate g) := by
    rcases hs with ⟨_, e⟩ | ⟨e, _⟩
    · exact Or.inr e
    · exact Or.inl e
  have hwonly : ∀ i, Rd K w (.inp i) → i = φ.v1 := by
    intro i hr
    rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rcases hr with e | e
      · rw [e1] at e; injection e with e'; exact e'.symm
      · rw [e2] at e; cases e
    · rcases hr with e | e
      · rw [e1] at e; cases e
      · rw [e2] at e; injection e with e'; exact e'.symm
  have hgw : g < w := by
    have hok := refOk hC.wf hC.wK
    rcases hs with ⟨_, e⟩ | ⟨e, _⟩
    · have := hok.2; rw [e] at this; exact this
    · have := hok.1; rw [e] at this; exact this
  have hgK : g < K.length := by omega
  have hgw' : g ≠ w := by omega
  obtain ⟨sw, hsw⟩ := hC.fw
  have hW : ∀ x, (runCircuitAux x [] K).getD w false =
      xor (xor (x φ.v1) ((runCircuitAux x [] K).getD g false)) sw := by
    intro x
    rw [val_gate hC.wf hC.wK x, hsw]
    rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; rfl
    · rw [e1, e2]
      show xor (xor ((runCircuitAux x [] K).getD g false) (x φ.v1)) sw = _
      cases x φ.v1 <;> cases (runCircuitAux x [] K).getD g false <;> rfl
  -- only `w` reads `p₁`; the unique reader `R₃` of `p₃` (at `p₁ = 0, p₃ = 1`)
  have only1 := hC.only_reader (Frame.cof1 hN) hw1
  have hwv2 : ¬ Rd K w (.inp φ.v2) := fun hr => hN.h12 (hwonly _ hr).symm
  have hwv3 : ¬ Rd K w (.inp φ.v3) := fun hr => hN.h13 (hwonly _ hr).symm
  have hwv4 : ¬ Rd K w (.inp φ.v4) := fun hr => hN.h14 (hwonly _ hr).symm
  have hdw13 : DegenAllX (fixInput φ.v3 (!φ.s3) (fixInput φ.v1 φ.s1 K)) w :=
    degen_fix_mono _ _ (degen_fix hC.wf hC.wK φ.s1 hw1)
  obtain ⟨R3, hR3, hR3r, only3⟩ := hC.exists_unique_reader (Or.inr (Or.inr (Or.inl rfl)))
    hN.h24 (Frame.res13 hN) (Ne.symm hN.h13) hdw13 hwv3
  have hR3w : R3 ≠ w := fun e => hwv3 (e ▸ hR3r)
  have hO : K.length - 1 < K.length := by omega
  have hOw : K.length - 1 ≠ w := by omega
  have hno := hC.out_no_inp
  have hR3O : R3 ≠ K.length - 1 := fun e => hno φ.v3 (e ▸ hR3r)
  have hgO : g ≠ K.length - 1 := by omega
  have hwO : w ≠ K.length - 1 := by omega
  -- `g` reads neither `p₂` nor `p₃`: fixing its blocking value would delete `g` and `w`
  obtain ⟨αg, βg, γg, hfg⟩ := hC.and_of_ne hgK hgw'
  have g_no : ∀ v, (∀ c, CofXor (fun x => φ.G (upd x v c))) → ¬ Rd K g (.inp v) := by
    intro v hcof hr
    obtain ⟨u, a, b, _, _, hval⟩ := hC.and_slot hgK hfg hr
    have hconst : ∀ x, (runCircuitAux x [] (fixInput v a K)).getD g false = γg := by
      intro x
      rw [runCircuitAux_fixInput, hval]
      simp [upd]
    have hwK' : w < (fixInput v a K).length := by rw [fixInput_length]; exact hC.wK
    have hdw : DegenAllX (fixInput v a K) w := by
      apply cascade_degenAllX _ (WFFrom_fixInput 0 v a K hC.wf) g γg hconst w hwK'
      rw [← getD_eq_get_of_lt _ w hwK' GATE_DEFAULT]
      exact hwgr.fix_gate hC.wK v a
    exact hC.count1_false (hcof a) hgK hgw' hdw (degen_fix hC.wf hgK a hr)
  have hg2 : ¬ Rd K g (.inp φ.v2) := g_no _ (Frame.cof2 hN)
  have hg3 : ¬ Rd K g (.inp φ.v3) := g_no _ (Frame.cof3 hN)
  have hgR3 : g ≠ R3 := fun e => hg3 (e ▸ hR3r)
  -- `p₂` and `p₄` have two readers each
  have two : ∀ v, (v = φ.v2 ∨ v = φ.v4) → ∃ A B, A < K.length ∧ B < K.length ∧ A ≠ B ∧
      Rd K A (.inp v) ∧ Rd K B (.inp v) := by
    intro v hv
    have hvm : φ.Mem v := by
      rcases hv with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hv1 : v ≠ φ.v1 := by
      rcases hv with rfl | rfl
      · exact Ne.symm hN.h12
      · exact Ne.symm hN.h14
    have hv3 : v ≠ φ.v3 := by
      rcases hv with rfl | rfl
      · exact hN.h23
      · exact Ne.symm hN.h34
    obtain ⟨R, hR, hRr⟩ := hC.reader hvm
    by_cases hex : ∃ B, B < K.length ∧ B ≠ R ∧ Rd K B (.inp v)
    · obtain ⟨B, hB, hBR, hBr⟩ := hex
      exact ⟨R, B, hR, hB, Ne.symm hBR, hRr, hBr⟩
    · exfalso
      have onlyv : ∀ t, t < K.length → Rd K t (.inp v) → t = R := fun t ht hr =>
        Classical.byContradiction (fun htR => hex ⟨t, ht, htR, hr⟩)
      have hRw : R ≠ w := fun e => hv1 (hwonly v (e ▸ hRr))
      obtain ⟨α, β, γ, hf⟩ := hC.and_of_ne hR hRw
      by_cases hRR3 : R = R3
      · -- `R₃` reads `p₃` and `v`; at `p₃`'s blocking value it hides `v`
        rw [← hRR3] at hR3r
        obtain ⟨u, a3, b3, _, _, hval⟩ := hC.and_slot hR hf hR3r
        obtain ⟨y, hydef⟩ : ∃ y, y = φ.pt false false (xor a3 φ.s3) true := ⟨_, rfl⟩
        have hy3 : y φ.v3 = a3 := by rw [hydef, Frame.pt_v3 hN, Frame.xor_xor_cancel]
        have hxx : ∀ i, ¬ (i = v) → y i = flip y v i := fun i hi => by simp [flip, upd, hi]
        have hRy : (runCircuitAux y [] K).getD R false =
            (runCircuitAux (flip y v) [] K).getD R false := by
          have hy3' : flip y v φ.v3 = a3 := by
            rw [← hxx φ.v3 (Ne.symm hv3)]
            exact hy3
          rw [hval y, hval (flip y v), hy3, hy3']
          simp
        have hall := blind_upto hC.wf (· = v) R K.length
          (fun t _ htK htR i hi hr => htR (onlyv t htK (hi ▸ hr))) hxx (fun _ _ => hRy)
        have hG := hC.out_of_blind (hall _ hO hO)
        have hd := Frame.beta1_dep hN (xor a3 φ.s3)
        rw [← hydef] at hd
        rcases hv with rfl | rfl
        · exact hd.1 hG.symm
        · exact hd.2 hG.symm
      · -- `R ≠ R₃` carries `v` through `p₁ = 0, p₃ = 1` and degenerates there
        obtain ⟨u, a, b, _, hu, hval⟩ := hC.and_slot hR hf hRr
        have hdR : DegenAllX (fixInput φ.v3 (!φ.s3) (fixInput φ.v1 φ.s1 K)) R := by
          by_cases hdup : u = .inp v
          · subst hdup
            exact degen_fix_mono _ _ (degen_fix_mono _ _ (degen_dup hval))
          · apply degen_carry hval hv1 hv3
            intro x
            exact hC.u_nonblock hu hdup hval onlyv
              (Frame.flip_res (Frame.res13 hN) hN.h24 hv hv1 hv3 x)
        exact hC.count2_false hN.h24 (Frame.res13 hN) hR3 hR
          (by simp [Ne.symm hR3w, Ne.symm hRw, Ne.symm hRR3]) hdw13
          (degen_fix (WFFrom_fixInput 0 _ _ K hC.wf) (by rw [fixInput_length]; exact hR3) (!φ.s3)
            (hR3r.fix hR3 φ.v1 φ.s1 (Ne.symm hN.h13))) hdR
  -- the wiring: `R₃ = φ(p₃, p₂)`, `Z = φ(p₂, p₄)`
  have nw : ∀ t v, Rd K t (.inp v) → v ≠ φ.v1 → t ≠ w := fun t v hr hv e => hv (hwonly v (e ▸ hr))
  have nO : ∀ t v, Rd K t (.inp v) → t ≠ K.length - 1 := fun t v hr e => hno v (e ▸ hr)
  obtain ⟨A2, B2, hA2, hB2, hAB2, hA2r, hB2r⟩ := two φ.v2 (Or.inl rfl)
  have hR3v2 : Rd K R3 (.inp φ.v2) := by
    by_cases hA : A2 = R3
    · exact hA ▸ hA2r
    · by_cases hB : B2 = R3
      · exact hB ▸ hB2r
      · exfalso
        have hA2g : A2 ≠ g := fun e => hg2 (e ▸ hA2r)
        have hB2g : B2 ≠ g := fun e => hg2 (e ▸ hB2r)
        have hA2w := nw A2 φ.v2 hA2r (Ne.symm hN.h12)
        have hB2w := nw B2 φ.v2 hB2r (Ne.symm hN.h12)
        have hA2O := nO A2 φ.v2 hA2r
        have hB2O := nO B2 φ.v2 hB2r
        exact six_false (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (a := A2) (b := B2) (c := R3) (d := g) (e := w) (f := K.length - 1)
          (by simp [hAB2, hA, hA2g, hA2w, hA2O, hB, hB2g, hB2w, hB2O, Ne.symm hgR3, hR3w, hR3O,
            hgw', hgO, hwO])
  obtain ⟨Z, hZ, hZr2, hZR3⟩ : ∃ Z, Z < K.length ∧ Rd K Z (.inp φ.v2) ∧ Z ≠ R3 := by
    by_cases hA : A2 = R3
    · exact ⟨B2, hB2, hB2r, fun e => hAB2 (hA.trans e.symm)⟩
    · exact ⟨A2, hA2, hA2r, hA⟩
  have hR3slots := slots_two hN.h23 hR3v2 hR3r
  have hR3v4 : ¬ Rd K R3 (.inp φ.v4) := by
    intro hr
    rcases hR3slots _ hr with e | e <;> injection e with e'
    · exact hN.h24 e'.symm
    · exact hN.h34 e'.symm
  have hZg : Z ≠ g := fun e => hg2 (e ▸ hZr2)
  have hZw := nw Z φ.v2 hZr2 (Ne.symm hN.h12)
  have hZO := nO Z φ.v2 hZr2
  obtain ⟨C4, D4, hC4, hD4, hCD4, hC4r, hD4r⟩ := two φ.v4 (Or.inr rfl)
  have hZv4 : Rd K Z (.inp φ.v4) := by
    obtain ⟨Z', hZ', hZ'r, hZ'g⟩ : ∃ Z', Z' < K.length ∧ Rd K Z' (.inp φ.v4) ∧ Z' ≠ g := by
      by_cases hC' : C4 = g
      · exact ⟨D4, hD4, hD4r, fun e => hCD4 (hC'.trans e.symm)⟩
      · exact ⟨C4, hC4, hC4r, hC'⟩
    by_cases hZZ : Z = Z'
    · exact hZZ ▸ hZ'r
    · exfalso
      have hZ'R3 : Z' ≠ R3 := fun e => hR3v4 (e ▸ hZ'r)
      have hZ'w := nw Z' φ.v4 hZ'r (Ne.symm hN.h14)
      have hZ'O := nO Z' φ.v4 hZ'r
      exact six_false (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (a := Z) (b := Z') (c := g) (d := R3) (e := w) (f := K.length - 1)
        (by simp [hZZ, hZg, hZR3, hZw, hZO, hZ'g, hZ'R3, hZ'w, hZ'O, hgR3, hgw', hgO, hR3w, hR3O,
          hwO])
  have hZslots := slots_two hN.h24 hZr2 hZv4
  have hfive : ∀ t, t < K.length → t = g ∨ t = R3 ∨ t = Z ∨ t = w ∨ t = K.length - 1 := by
    intro t ht
    exact five_mem (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [hgR3, Ne.symm hZg, hgw', hgO, Ne.symm hZR3, hR3w, hR3O, hZw, hZO, hwO])
      (by omega : t < 5)
  -- the output reads `w`
  have hWread : ∃ T, T < K.length ∧ Rd K T (.gate w) := by
    apply Classical.byContradiction
    intro hnoT
    obtain ⟨x0, hdep⟩ := Frame.dep_mem hN (Or.inl rfl)
    apply hdep
    have hxx : ∀ i, ¬ (i = φ.v1) → upd x0 φ.v1 true i = upd x0 φ.v1 false i :=
      fun i hi => by simp [upd, hi]
    have hall := blind_out hC.wf (· = φ.v1) (· = w)
      (fun t ht htw => ⟨fun i hi hr => htw (only1 t ht (hi ▸ hr)),
        fun k hk hr => hnoT ⟨t, ht, hk ▸ hr⟩⟩) hxx
    exact hC.out_of_blind (hall _ hO hOw)
  obtain ⟨T, hT, hTr⟩ := hWread
  have hwT : w < T := by
    have hok := refOk hC.wf hT
    rcases hTr with e | e
    · have := hok.1; rw [e] at this; exact this
    · have := hok.2; rw [e] at this; exact this
  have hTO : T = K.length - 1 := by
    rcases hfive T hT with e | e | e | e | e
    · omega
    · exfalso
      rw [e] at hTr
      rcases hR3slots _ hTr with e' | e' <;> cases e'
    · exfalso
      rw [e] at hTr
      rcases hZslots _ hTr with e' | e' <;> cases e'
    · omega
    · exact e
  rw [hTO] at hTr
  -- `O = φ(W, h)` and `∂H/∂p₁ = h ⊕ b`
  obtain ⟨αO, βO, γO, hfO⟩ := hC.and_of_ne hO hOw
  obtain ⟨hw', a, b, hhr, hhok, hval⟩ := hC.and_slot_gate hO hfO hTr
  have hG : ∀ x, φ.G x = xor ((xor ((runCircuitAux x [] K).getD w false) a) &&
      (xor (getWire x (runCircuitAux x [] K) hw') b)) γO := by
    intro x
    rw [← hC.comp, out_eq_last hC.pos, hval]
  have hxx1 : ∀ y, ∀ i, ¬ (i = φ.v1) → y i = flip y φ.v1 i := fun y i hi => by simp [flip, upd, hi]
  have hginv : ∀ y, (runCircuitAux (flip y φ.v1) [] K).getD g false =
      (runCircuitAux y [] K).getD g false := fun y =>
    (blind_upto hC.wf (· = φ.v1) w w
      (fun t _ htK htw i hi hr => htw (only1 t htK (hi ▸ hr))) (hxx1 y)
      (fun hh _ => absurd hh (Nat.lt_irrefl w)) g hgw hgK).symm
  have hWflip : ∀ y, (runCircuitAux (flip y φ.v1) [] K).getD w false =
      !((runCircuitAux y [] K).getD w false) := by
    intro y
    rw [hW, hW, hginv]
    simp only [flip, upd, ↓reduceIte]
    cases y φ.v1 <;> cases (runCircuitAux y [] K).getD g false <;> cases sw <;> rfl
  have hder : ∀ y, getWire (flip y φ.v1) (runCircuitAux (flip y φ.v1) [] K) hw' =
      getWire y (runCircuitAux y [] K) hw' →
      xor (φ.G (flip y φ.v1)) (φ.G y) = xor (getWire y (runCircuitAux y [] K) hw') b := by
    intro y hinv
    rw [hG, hG, hWflip, hinv]
    cases (runCircuitAux y [] K).getD w false <;> cases a <;>
      cases getWire y (runCircuitAux y [] K) hw' <;> cases b <;> cases γO <;> rfl
  -- a constant `∂H/∂p₁` is refuted by two points
  have dconst : ∀ d : Bool, (∀ y, xor (φ.G (flip y φ.v1)) (φ.G y) = d) → False := by
    intro d hd
    have h1 := hd (φ.pt false false false false)
    have h2 := hd (φ.pt false false true false)
    rw [(Frame.d1_two hN).1] at h1
    rw [(Frame.d1_two hN).2] at h2
    rw [← h1] at h2
    cases h2
  cases hw' with
  | inp i => exact hno i hhr
  | const c =>
      exact dconst (xor c b) (fun y => hder y rfl)
  | gate k =>
      have hkO : k < K.length - 1 := hhok
      by_cases hkw : k = w
      · -- `O` reads `w` twice: `∂H/∂p₁` is constant
        subst hkw
        apply dconst (!(xor a b))
        intro y
        rw [hG, hG]
        show xor (xor ((xor ((runCircuitAux (flip y φ.v1) [] K).getD k false) a) &&
            (xor ((runCircuitAux (flip y φ.v1) [] K).getD k false) b)) γO)
          (xor ((xor ((runCircuitAux y [] K).getD k false) a) &&
            (xor ((runCircuitAux y [] K).getD k false) b)) γO) = !(xor a b)
        rw [hWflip]
        cases (runCircuitAux y [] K).getD k false <;> cases a <;> cases b <;> cases γO <;> rfl
      · rcases hfive k (by omega) with e | e | e | e | e
        · -- `h = g`: `H` would be a function of `p₁` and `g`
          subst e
          have hF : ∀ x, φ.G x = xor ((xor (xor (xor (x φ.v1) ((runCircuitAux x [] K).getD k false))
              sw) a) && (xor ((runCircuitAux x [] K).getD k false) b)) γO := by
            intro x
            rw [hG, hW]
            rfl
          have e1 := hF (φ.pt false true true false)
          have e2 := hF (φ.pt false false false false)
          have e3 := hF (φ.pt false false true false)
          have e4 := hF (φ.pt true false false false)
          have e5 := hF (φ.pt true false true false)
          have i4 := hginv (φ.pt false false false false)
          have i5 := hginv (φ.pt false false true false)
          rw [Frame.flip_pt1, Bool.not_false] at i4 i5
          rw [Frame.G_pt hN, Frame.pt_v1] at e1 e2 e3 e4 e5
          rw [i4] at e4
          rw [i5] at e5
          revert e1 e2 e3 e4 e5
          generalize (runCircuitAux (φ.pt false true true false) [] K).getD k false = gA
          generalize (runCircuitAux (φ.pt false false false false) [] K).getD k false = gB
          generalize (runCircuitAux (φ.pt false false true false) [] K).getD k false = gC
          cases gA <;> cases gB <;> cases gC <;> cases φ.s1 <;> cases sw <;> cases a <;>
            cases b <;> cases γO <;> decide
        · -- `h = R₃`: blocked on a half-space of `p₂`
          subst e
          obtain ⟨αR, βR, γR, hfR⟩ := hC.and_of_ne hR3 hR3w
          obtain ⟨u, a2, b2, _, _, hvalR⟩ := hC.and_slot hR3 hfR hR3v2
          obtain ⟨y1, y2, hy1, hy2, hd1, hd2⟩ := Frame.d1_half2 hN (xor a2 φ.s2)
          rw [Frame.xor_xor_cancel] at hy1 hy2
          have hinv : ∀ y, getWire (flip y φ.v1) (runCircuitAux (flip y φ.v1) [] K) (.gate k) =
              getWire y (runCircuitAux y [] K) (.gate k) := fun y =>
            val_flip_inputs hC.wf hR3 (fun z hz => by
              rcases hR3slots z hz with rfl | rfl
              · exact ⟨_, rfl, Ne.symm hN.h12⟩
              · exact ⟨_, rfl, Ne.symm hN.h13⟩) y
          have k1 : (runCircuitAux y1 [] K).getD k false = γR := by rw [hvalR y1, hy1]; simp
          have k2 : (runCircuitAux y2 [] K).getD k false = γR := by rw [hvalR y2, hy2]; simp
          have c1 := hder y1 (hinv y1)
          have c2 := hder y2 (hinv y2)
          rw [hd1] at c1
          rw [hd2] at c2
          simp only [getWire] at c1 c2
          rw [k1] at c1
          rw [k2, ← c1] at c2
          cases c2
        · -- `h = Z`: blocked on a half-space of `p₂`
          subst e
          obtain ⟨αZ, βZ, γZ, hfZ⟩ := hC.and_of_ne hZ hZw
          obtain ⟨u, a2, b2, _, _, hvalZ⟩ := hC.and_slot hZ hfZ hZr2
          obtain ⟨y1, y2, hy1, hy2, hd1, hd2⟩ := Frame.d1_half2 hN (xor a2 φ.s2)
          rw [Frame.xor_xor_cancel] at hy1 hy2
          have hinv : ∀ y, getWire (flip y φ.v1) (runCircuitAux (flip y φ.v1) [] K) (.gate k) =
              getWire y (runCircuitAux y [] K) (.gate k) := fun y =>
            val_flip_inputs hC.wf hZ (fun z hz => by
              rcases hZslots z hz with rfl | rfl
              · exact ⟨_, rfl, Ne.symm hN.h12⟩
              · exact ⟨_, rfl, Ne.symm hN.h14⟩) y
          have k1 : (runCircuitAux y1 [] K).getD k false = γZ := by rw [hvalZ y1, hy1]; simp
          have k2 : (runCircuitAux y2 [] K).getD k false = γZ := by rw [hvalZ y2, hy2]; simp
          have c1 := hder y1 (hinv y1)
          have c2 := hder y2 (hinv y2)
          rw [hd1] at c1
          rw [hd2] at c2
          simp only [getWire] at c1 c2
          rw [k1] at c1
          rw [k2, ← c1] at c2
          cases c2
        · exact absurd e hkw
        · omega

/-- **F3′, core.** A five-gate circuit over `φ` computing `G` whose only XOR gate `w` reads one
of the four inputs has `w` as its output. -/
theorem core_false (hC : Core φ K w) {a : Nat} (hwa : Rd K w (.inp a)) : False := by
  have ha := hC.inputs w hC.wK a hwa
  obtain ⟨sw, hsw⟩ := hC.fw
  obtain ⟨Y, hs⟩ : ∃ Y : Wire, ((K.getD w GATE_DEFAULT).lhs = .inp a ∧
      (K.getD w GATE_DEFAULT).rhs = Y) ∨
      ((K.getD w GATE_DEFAULT).lhs = Y ∧ (K.getD w GATE_DEFAULT).rhs = .inp a) := by
    rcases hwa with e | e
    · exact ⟨_, Or.inl ⟨e, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨rfl, e⟩⟩
  have hval : ∀ x, (runCircuitAux x [] K).getD w false =
      xor (xor (x a) (getWire x (runCircuitAux x [] K) Y)) sw := by
    intro x
    rw [val_gate hC.wf hC.wK x, hsw]
    rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; rfl
    · rw [e1, e2]
      show xor (xor (getWire x (runCircuitAux x [] K) Y) (x a)) sw = _
      cases x a <;> cases getWire x (runCircuitAux x [] K) Y <;> rfl
  have honly : (∀ i, Y = .inp i → i = a) → ∀ i, Rd K w (.inp i) → i = a := by
    intro hY i hr
    rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hr with e | e
    · rw [e1] at e; injection e with e'; exact e'.symm
    · rw [e2] at e; exact hY i e
    · rw [e1] at e; exact hY i e
    · rw [e2] at e; injection e with e'; exact e'.symm
  cases Y with
  | inp b =>
      by_cases hab : a = b
      · subst hab
        apply hC.w_degen_false (Or.inl ⟨sw, fun x => ?_⟩) (honly (fun i e => by
          injection e with e'; exact e'.symm))
        rw [hval x]
        show xor (xor (x a) (x a)) sw = sw
        rw [Bool.xor_self, Bool.false_xor]
      · apply hC.core_alpha hab
        rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inl ⟨e1, e2⟩
        · exact Or.inr ⟨e1, e2⟩
  | const c =>
      apply hC.w_degen_false (Or.inr ⟨.inp a, xor c sw, fun _ hk => (by cases hk),
        fun hh => (by cases hh), fun x => ?_⟩) (honly (fun i e => by cases e))
      rw [hval x]
      show xor (xor (x a) c) sw = xor (x a) (xor c sw)
      rw [Bool.xor_assoc]
  | gate g =>
      rcases ha with rfl | rfl | rfl | rfl
      · exact hC.core_beta1 hs
      · exact hC.core_beta2 hs
      · exact hC.rev.core_beta2 hs
      · exact hC.rev.core_beta1 hs

end Core

theorem keep_getD_mem {E : List Nat} {L t : Nat} (ht : t < (keep E L).length) :
    (keep E L).getD t 0 < L ∧ E.contains ((keep E L).getD t 0) = false := by
  have hmem : (keep E L).getD t 0 ∈ keep E L := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    exact List.getElem_mem ht
  generalize (keep E L).getD t 0 = g at hmem ⊢
  unfold keep at hmem
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hmem
  exact ⟨List.mem_range.mp h1, by simpa using h2⟩

theorem idx_keep_getD (E : List Nat) :
    ∀ (L t : Nat), t < (keep E L).length → idx E ((keep E L).getD t 0) = t
  | 0, t, h => by simp [keep] at h
  | L + 1, t, h => by
      rw [keep_succ] at h ⊢
      by_cases ht : t < (keep E L).length
      · rw [getD_app_left _ _ _ ht]
        exact idx_keep_getD E L t ht
      · cases hc : E.contains L
        · simp only [hc, Bool.false_eq_true, ite_false, List.length_append,
            List.length_singleton] at h
          have hteq : t = (keep E L).length := by omega
          subst hteq
          rw [getD_app_right _ _ _ (Nat.le_refl _), Nat.sub_self]
          rfl
        · simp only [hc, ite_true, List.length_append, List.length_nil] at h
          omega

theorem contract_getD' (N : Nat) (E : List Nat) (D : Circuit) {t : Nat}
    (ht : t < (contract N E D).length) :
    (contract N E D).getD t GATE_DEFAULT =
      cgate N E (D.getD ((keep E D.length).getD t 0) GATE_DEFAULT) := by
  have ht' : t < (keep E D.length).length := by
    unfold contract at ht; rw [contractUpTo_length] at ht; exact ht
  have hk : (keep E D.length).getD t 0 = (keep E D.length)[t] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some]
  rw [hk]
  unfold contract contractUpTo
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht',
    Option.map_some, Option.getD_some]

/-- **The core from a contraction.** Contracting `E` out of a circuit whose kept gates read only
inputs of `φ` and contracted gates with new inputs in `φ`, and whose only kept XOR gate `W` is not
the output, gives the core situation. -/
theorem core_of_contract {D : Circuit} (hwf : WFFrom 0 D) (N : Nat) (E : List Nat) (hnd : E.Nodup)
    (hE : ∀ g ∈ E, g < D.length) (hlen : D.length = E.length + 5)
    (hlast : E.contains (D.length - 1) = false) {φ : Frame} (hNd : φ.Nd)
    (hcomp : ∀ y, circuitOutput (contract N E D) y = φ.G y)
    (hread : ∀ g, g < D.length → E.contains g = false → ∀ z, Rd D g z →
      (∀ i, z = .inp i → φ.Mem i) ∧ (∀ q, z = .gate q → E.contains q = true → φ.Mem (N + E.idxOf q)))
    {W : Nat} (hW : W < D.length - 1) (hWk : E.contains W = false) {sW : Bool}
    (hfW : (D.getD W GATE_DEFAULT).fn = .xorLike sW)
    (hxor : ∀ g, g < D.length → E.contains g = false → ∀ s,
      (D.getD g GATE_DEFAULT).fn = .xorLike s → g = W) :
    Core φ (contract N E D) (idx E W) := by
  have hKlen : (contract N E D).length = 5 := by
    have := contract_length N E D hnd hE
    omega
  have hpos : 0 < D.length := by omega
  have hKl := contract_last N E hpos hlast
  refine ⟨hNd, contract_wf N E hwf, hKlen, hcomp, ?_, ?_, ?_, ?_⟩
  · intro t ht i hr
    obtain ⟨hgL, hgk⟩ := keep_getD_mem (E := E) (L := D.length) (t := t)
      (by unfold contract at ht; rw [contractUpTo_length] at ht; exact ht)
    have hget := contract_getD' N E D ht
    have hcw : ∀ z, cwire N E z = .inp i → Rd D ((keep E D.length).getD t 0) z → φ.Mem i := by
      intro z hz hrz
      cases z with
      | inp i' =>
          simp only [cwire] at hz
          injection hz with e
          exact (hread _ hgL hgk _ hrz).1 i' rfl |> (e ▸ ·)
      | gate q =>
          simp only [cwire] at hz
          cases hq : E.contains q
          · rw [hq] at hz; simp at hz
          · rw [hq] at hz
            simp only [ite_true] at hz
            injection hz with e
            rw [← e]
            exact (hread _ hgL hgk _ hrz).2 q rfl hq
      | const b => simp [cwire] at hz
    unfold Rd at hr
    rw [hget] at hr
    rcases hr with e | e
    · exact hcw _ e (Or.inl rfl)
    · exact hcw _ e (Or.inr rfl)
  · intro t ht s hf
    have ht' : t < (keep E D.length).length := by
      unfold contract at ht; rw [contractUpTo_length] at ht; exact ht
    obtain ⟨hgL, hgk⟩ := keep_getD_mem ht'
    rw [contract_getD' N E D ht] at hf
    have hgW := hxor _ hgL hgk s hf
    rw [← idx_keep_getD E D.length t ht', hgW]
  · have h4 : idx E (D.length - 1) = 4 := by omega
    have := idx_lt_idx (E := E) hW hWk
    omega
  · exact ⟨sW, by rw [contract_getD N E D (by omega) hWk]; exact hfW⟩

/-- An XOR gate of two inputs is not the output of a `CritAt 4 1` circuit. -/
theorem reads_not_last {D : Circuit} (h : CritAt 4 1 D) {q a b : Nat} (hR : Reads D q a b)
    {s : Bool} (hf : (D.getD q GATE_DEFAULT).fn = .xorLike s) : q ≠ D.length - 1 := by
  intro hq
  have hwf := h.minimal.wf
  have hpos : 0 < D.length := h.pos
  obtain ⟨cc, hcc, hccn⟩ := exists_outside [a, b] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hccn
  have hval := reads_value hwf hR hf
  have o0 : circuitOutput D (fun _ => false) = false := by
    rw [computes5 h]
    simp [MOD, popcountBelow_false]
  have o1 : circuitOutput D (upd (fun _ => false) cc true) = true := by
    have hp := popcountBelow_upd_lt 5 cc hcc true (fun _ => false)
    rw [popcountBelow_false] at hp
    have h1 : popcountBelow 5 (upd (fun _ => false) cc true) = 1 := by simpa using hp
    rw [computes5 h]
    simp [MOD, h1]
  have heq : (runCircuitAux (fun _ => false) [] D).getD q false =
      (runCircuitAux (upd (fun _ => false) cc true) [] D).getD q false := by
    rw [hval, hval, upd_ne _ (fun e => hccn.1 e.symm), upd_ne _ (fun e => hccn.2 e.symm)]
  rw [hq, ← output_eq_getD_last D _ hpos, ← output_eq_getD_last D _ hpos, o0, o1] at heq
  cases heq

theorem f3prime {D : Circuit} (h : CritAt 4 1 D) (hX : Xcount D = 5)
    {v0 v1 v2 v3 v4 q0 q1 q2 q3 : Nat} (hvnd : [v0, v1, v2, v3, v4].Nodup)
    (hv0 : v0 < 5) (hv1 : v1 < 5) (hv2 : v2 < 5) (hv3 : v3 < 5) (hv4 : v4 < 5)
    (hqnd : [q0, q1, q2, q3].Nodup)
    (hR0 : Reads D q0 v0 v1) (hR1 : Reads D q1 v1 v2) (hR2 : Reads D q2 v2 v3)
    (hR3 : Reads D q3 v3 v4)
    {W : Nat} (hW : W < D.length) {sW : Bool} (hfW : (D.getD W GATE_DEFAULT).fn = .xorLike sW)
    {q : Nat} (hq : q = q0 ∨ q = q1 ∨ q = q2 ∨ q = q3) (hWq : Rd D W (.gate q))
    (hWinp : ∀ i, ¬ Rd D W (.inp i)) : W = D.length - 1 := by
  apply Classical.byContradiction
  intro hWl
  have hWl' : W < D.length - 1 := by omega
  have hwf := h.minimal.wf
  have hD9 : D.length = 9 := by have := h.length_eq; omega
  obtain ⟨s0, hs0⟩ := hR0.2.1
  obtain ⟨s1, hs1⟩ := hR1.2.1
  obtain ⟨s2, hs2⟩ := hR2.2.1
  obtain ⟨s3, hs3⟩ := hR3.2.1
  obtain ⟨g01, g02, g03, g12, g13, g23⟩ := ne_of_nodup4 hqnd
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := ne_of_nodup5 hvnd
  let E : List Nat := [q0, q1, q2, q3]
  have hmemE : ∀ g, g ∈ E ↔ g = q0 ∨ g = q1 ∨ g = q2 ∨ g = q3 := by
    intro g
    simp [E]
  have hElt : ∀ g ∈ E, g < D.length := by
    intro g hg
    rcases (hmemE g).mp hg with e | e | e | e <;> rw [e]
    · exact hR0.1
    · exact hR1.1
    · exact hR2.1
    · exact hR3.1
  have hreadsE : ∀ g ∈ E, ∃ a b, Reads D g a b := by
    intro g hg
    rcases (hmemE g).mp hg with e | e | e | e <;> rw [e]
    · exact ⟨v0, v1, hR0⟩
    · exact ⟨v1, v2, hR1⟩
    · exact ⟨v2, v3, hR2⟩
    · exact ⟨v3, v4, hR3⟩
  have hWE : W ∉ E := by
    intro hm
    obtain ⟨a, b, _, _, hr⟩ := hreadsE W hm
    rcases hr with ⟨hl, _⟩ | ⟨hl, _⟩
    · exact hWinp a (Or.inl hl)
    · exact hWinp b (Or.inl hl)
  have hWk : E.contains W = false := by
    cases hc : E.contains W
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) hWE
  -- every XOR gate is an edge or `W`
  have hxorEW : ∀ g, g < D.length → ∀ s, (D.getD g GATE_DEFAULT).fn = .xorLike s →
      g ∈ E ∨ g = W := by
    intro g hg s hfg
    apply Classical.byContradiction
    intro hno
    have hgE : g ∉ E := fun hm => hno (Or.inl hm)
    have hgW : g ≠ W := fun e => hno (Or.inr e)
    have hnd6 : ([g, W, q0, q1, q2, q3] : List Nat).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hWE, hqnd⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hgW, fun e => hgE ((hmemE g).mpr (Or.inl e)),
        fun e => hgE ((hmemE g).mpr (Or.inr (Or.inl e))),
        fun e => hgE ((hmemE g).mpr (Or.inr (Or.inr (Or.inl e)))),
        fun e => hgE ((hmemE g).mpr (Or.inr (Or.inr (Or.inr e))))⟩
    have hsub : ∀ a, a ∈ ([g, W, q0, q1, q2, q3] : List Nat) →
        a ∈ L4R9ListCore.xorPositions D := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · exact L4R9ListCore.mem_xorPositions D hg hfg
      · exact L4R9ListCore.mem_xorPositions D hW hfW
      · exact L4R9ListCore.mem_xorPositions D hR0.1 hs0
      · exact L4R9ListCore.mem_xorPositions D hR1.1 hs1
      · exact L4R9ListCore.mem_xorPositions D hR2.1 hs2
      · exact L4R9ListCore.mem_xorPositions D hR3.1 hs3
    have := L4R9ListCore.nodup_subset_length_le _ _ hnd6 hsub
    rw [L4R9ListCore.xorPositions_length] at this
    simp at this
    omega
  -- kept gates read no input
  have hnoinp : ∀ g, g < D.length → E.contains g = false → ∀ i, ¬ Rd D g (.inp i) := by
    intro g hg hk i hr
    by_cases hgW : g = W
    · exact hWinp i (hgW ▸ hr)
    · cases hfn : (D.getD g GATE_DEFAULT).fn with
      | andLike α β γ => exact h.K1 g hg α β γ hfn i hr
      | xorLike s =>
          rcases hxorEW g hg s hfn with hm | e
          · rw [List.contains_iff_mem.mpr hm] at hk; cases hk
          · exact hgW e
  have hlast : E.contains (D.length - 1) = false := by
    cases hc : E.contains (D.length - 1)
    · rfl
    · exfalso
      rcases (hmemE _).mp (List.contains_iff_mem.mp hc) with e | e | e | e
      · exact reads_not_last h hR0 hs0 e.symm
      · exact reads_not_last h hR1 hs1 e.symm
      · exact reads_not_last h hR2 hs2 e.symm
      · exact reads_not_last h hR3 hs3 e.symm
  have hi0 : E.idxOf q0 = 0 := List.idxOf_cons_self
  have hi1 : E.idxOf q1 = 1 := by
    simp [E, List.idxOf, List.findIdx_cons, beq_iff_eq, g01]
  have hi2 : E.idxOf q2 = 2 := by
    simp [E, List.idxOf, List.findIdx_cons, beq_iff_eq, g02, g12]
  have hi3 : E.idxOf q3 = 3 := by
    simp [E, List.idxOf, List.findIdx_cons, beq_iff_eq, g03, g13, g23]
  -- the contracted circuit computes the edge function
  let φ : Frame := ⟨5, 6, 7, 8, s0, s1, s2, s3⟩
  have hKcomp : ∀ y, circuitOutput (contract 5 E D) y = φ.G y := by
    intro y
    show _ = G s0 s1 s2 s3 y
    let P1 := xor (y 5) s0
    let P2 := xor P1 (xor (y 6) s1)
    let P3 := xor P2 (xor (y 7) s2)
    let P4 := xor P3 (xor (y 8) s3)
    let x : Nat → Bool := fun i => if i = v1 then P1 else if i = v2 then P2 else
      if i = v3 then P3 else if i = v4 then P4 else false
    have x0 : x v0 = false := by simp [x, h01, h02, h03, h04]
    have x1 : x v1 = P1 := by simp [x]
    have x2 : x v2 = P2 := by simp [x, Ne.symm h12]
    have x3 : x v3 = P3 := by simp [x, Ne.symm h13, Ne.symm h23]
    have x4 : x v4 = P4 := by simp [x, Ne.symm h14, Ne.symm h24, Ne.symm h34]
    have e0 : (runCircuitAux x [] D).getD q0 false = y 5 := by
      rw [reads_value hwf hR0 hs0 x, x0, x1]
      exact xor_path0 (y 5) s0
    have e1 : (runCircuitAux x [] D).getD q1 false = y 6 := by
      rw [reads_value hwf hR1 hs1 x, x1, x2]
      exact xor_path P1 (y 6) s1
    have e2 : (runCircuitAux x [] D).getD q2 false = y 7 := by
      rw [reads_value hwf hR2 hs2 x, x2, x3]
      exact xor_path P2 (y 7) s2
    have e3 : (runCircuitAux x [] D).getD q3 false = y 8 := by
      rw [reads_value hwf hR3 hs3 x, x3, x4]
      exact xor_path P3 (y 8) s3
    rw [contract_output 5 E hwf (by omega) hlast x y
      (fun g hg hk i hi => absurd hi (hnoinp g hg hk i)) (fun g _ hc => by
        rcases (hmemE g).mp (List.contains_iff_mem.mp hc) with e | e | e | e <;> rw [e]
        · rw [hi0, e0]
        · rw [hi1, e1]
        · rw [hi2, e2]
        · rw [hi3, e3])]
    rw [computes5 h x]
    unfold MOD
    rw [popcount_path hvnd hv0 hv1 hv2 hv3 hv4 x, x0, x1, x2, x3, x4]
    show decide ((0 + bn P1 + bn P2 + bn P3 + bn P4) % 3 = 1 % 3) = _
    rw [Nat.zero_add]
    rfl
  have hqE : E.contains q = true := by
    apply List.contains_iff_mem.mpr
    rcases hq with e | e | e | e <;> rw [e] <;> simp [E]
  have hNd : φ.Nd := ⟨by show (5 : Nat) ≠ 6; omega, by show (5 : Nat) ≠ 7; omega,
    by show (5 : Nat) ≠ 8; omega, by show (6 : Nat) ≠ 7; omega, by show (6 : Nat) ≠ 8; omega,
    by show (7 : Nat) ≠ 8; omega⟩
  have hElen : D.length = E.length + 5 := by
    show D.length = 4 + 5
    omega
  have hread : ∀ g, g < D.length → E.contains g = false → ∀ z, Rd D g z →
      (∀ i, z = .inp i → φ.Mem i) ∧
        (∀ q', z = .gate q' → E.contains q' = true → φ.Mem (5 + E.idxOf q')) := by
    intro g hg hk z hz
    refine ⟨fun i e => ?_, fun q' _ hq' => ?_⟩
    · subst e
      exact absurd hz (hnoinp g hg hk i)
    · have hlt : E.idxOf q' < E.length :=
        List.idxOf_lt_length_of_mem (List.contains_iff_mem.mp hq')
      have hE4 : E.length = 4 := rfl
      show 5 + E.idxOf q' = 5 ∨ 5 + E.idxOf q' = 6 ∨ 5 + E.idxOf q' = 7 ∨ 5 + E.idxOf q' = 8
      omega
  have hxor : ∀ g, g < D.length → E.contains g = false → ∀ s,
      (D.getD g GATE_DEFAULT).fn = .xorLike s → g = W := by
    intro g hg hk s hfg
    rcases hxorEW g hg s hfg with hm | e
    · rw [List.contains_iff_mem.mpr hm] at hk; cases hk
    · exact e
  have hC := core_of_contract hwf 5 E hqnd hElt hElen hlast hNd hKcomp hread hWl' hWk hfW hxor
  exact hC.core_false (contract_reads_edge (N := 5) hW hWk hqE hWq)

end KnuthF3
