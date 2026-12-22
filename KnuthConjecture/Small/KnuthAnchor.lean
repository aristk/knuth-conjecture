import KnuthConjecture.Small.KnuthRawRank

set_option autoImplicit false
namespace KnuthAnchor
open KnuthMenu KnuthMenuLemmas KnuthShift KnuthCofactorParity KnuthCritGeneral KnuthCrit5
open KnuthPath5 KnuthContract KnuthU2 KnuthF1 KnuthDeg4 KnuthF3 L4GraphReducedMinimal
open L4ActualGraphCounts

theorem popcount_compl : ∀ (n : Nat) (x : Nat → Bool),
    popcountBelow n (fun i => !x i) + popcountBelow n x = n
  | 0, x => by simp [popcountBelow]
  | n + 1, x => by
      rw [popcountBelow_succ_bn, popcountBelow_succ_bn, bn_not]
      have := popcount_compl n x
      have := bn_le (x n)
      omega

theorem MOD_compl (x : Nat → Bool) : MOD 3 1 5 (fun i => !x i) = MOD 3 1 5 x := by
  unfold MOD
  have h := popcount_compl 5 x
  rw [decide_eq_decide]
  omega

/-- The flip of the first five inputs. -/
def sig (x : Nat → Bool) : Nat → Bool := fun i => xor (x i) (decide (i < 5))

theorem MOD_sig (x : Nat → Bool) : MOD 3 1 5 (sig x) = MOD 3 1 5 x := by
  rw [← MOD_compl x]
  unfold MOD
  rw [popcountBelow_congr 5 (sig x) (fun i => !x i) (fun t ht => by simp [sig, ht])]

/-- **Invariance under `sig`.** Gates below `B` reading two gates, two constants, or two inputs
below `5` through an XOR have the same value at `x` and `sig x`. -/
theorem inv_sig {c : Circuit} (hwf : WFFrom 0 c) (B : Nat)
    (hg : ∀ t, t < B → t < c.length →
      ((∃ k, (c.getD t GATE_DEFAULT).lhs = .gate k) ∧ (∃ k, (c.getD t GATE_DEFAULT).rhs = .gate k)) ∨
      ((∃ b, (c.getD t GATE_DEFAULT).lhs = .const b) ∧
        (∃ b, (c.getD t GATE_DEFAULT).rhs = .const b)) ∨
      ((∃ s, (c.getD t GATE_DEFAULT).fn = .xorLike s) ∧
        (∃ i, i < 5 ∧ (c.getD t GATE_DEFAULT).lhs = .inp i) ∧
        (∃ j, j < 5 ∧ (c.getD t GATE_DEFAULT).rhs = .inp j)))
    (x : Nat → Bool) :
    ∀ t, t < B → t < c.length →
      (runCircuitAux (sig x) [] c).getD t false = (runCircuitAux x [] c).getD t false :=
  shift_inv hwf (fun i => decide (i < 5)) B (fun t htB ht => by
    rcases hg t htB ht with ⟨⟨k1, e1⟩, ⟨k2, e2⟩⟩ | ⟨⟨b1, e1⟩, ⟨b2, e2⟩⟩ |
        ⟨hs, ⟨i, hi, e1⟩, ⟨j, hj, e2⟩⟩
    · left
      rw [e1, e2]
      exact ⟨rfl, rfl⟩
    · left
      rw [e1, e2]
      exact ⟨rfl, rfl⟩
    · right
      refine ⟨hs, ?_⟩
      rw [e1, e2]
      simp [inpVal, hi, hj]) x

def IsInp (w : Wire) : Prop := ∃ i, w = .inp i

/-- An anchor: an XOR gate with exactly one input operand. -/
def Anchor (D : Circuit) (k : Nat) : Prop :=
  k < D.length ∧ (∃ s, (D.getD k GATE_DEFAULT).fn = .xorLike s) ∧
    (IsInp (D.getD k GATE_DEFAULT).lhs ↔ ¬ IsInp (D.getD k GATE_DEFAULT).rhs)

theorem Anchor.lt {D : Circuit} {k : Nat} (h : Anchor D k) : k < D.length := by
  obtain ⟨h1, _, _⟩ := h
  exact h1

theorem dot_inpAt {w : Wire} (hw : ∀ i, w = .inp i → i < 5) (v : Nat → Bool) :
    dot 5 (inpAt w) v = inpVal w v := by
  cases w with
  | inp i => exact dot_single_lt i v 5 (hw i rfl)
  | gate k => exact dot_zero_coeff _ v 5 (fun _ _ => rfl)
  | const b => exact dot_zero_coeff _ v 5 (fun _ _ => rfl)

theorem dot_row {gd : GateDef} (hl : ∀ i, gd.lhs = .inp i → i < 5)
    (hr : ∀ i, gd.rhs = .inp i → i < 5) (v : Nat → Bool) :
    dot 5 (row gd) v = xor (inpVal gd.lhs v) (inpVal gd.rhs v) := by
  show dot 5 (fun k => xor (inpAt gd.lhs k) (inpAt gd.rhs k)) v = _
  rw [dot_xor, dot_inpAt hl, dot_inpAt hr]

/-- Input operands of a `CritAt 4 1` circuit lie below `5`. -/
theorem inp_lt {D : Circuit} (h : CritAt 4 1 D) {t : Nat} (ht : t < D.length) :
    (∀ i, (D.getD t GATE_DEFAULT).lhs = .inp i → i < 5) ∧
      (∀ i, (D.getD t GATE_DEFAULT).rhs = .inp i → i < 5) := by
  have := no_extra_input_operand_of_lengthMinimal h.minimal h.profile ht
  rw [← getD_eq_get_of_lt D t ht GATE_DEFAULT] at this
  exact this

/-- A shift orthogonal to the rows of the XOR gates below `B` changes no gate below `B`
(K1: AND gates read only gates). -/
theorem rows_inv {D : Circuit} (h : CritAt 4 1 D) (v : Nat → Bool) (B : Nat)
    (horth : ∀ t, t < B → t < D.length → ∀ s, (D.getD t GATE_DEFAULT).fn = .xorLike s →
      dot 5 (row (D.getD t GATE_DEFAULT)) v = false) (x : Nat → Bool) :
    ∀ t, t < B → t < D.length →
      (runCircuitAux (shiftIn v x) [] D).getD t false = (runCircuitAux x [] D).getD t false := by
  apply shift_inv h.minimal.wf v B _ x
  intro t htB ht
  cases hf : (D.getD t GATE_DEFAULT).fn with
  | andLike a b cc =>
      left
      obtain ⟨k1, e1, _⟩ := h.and_operand ht hf (Or.inl rfl)
      obtain ⟨k2, e2, _⟩ := h.and_operand ht hf (Or.inr rfl)
      rw [e1, e2]
      exact ⟨rfl, rfl⟩
  | xorLike s =>
      right
      refine ⟨⟨s, rfl⟩, ?_⟩
      have hlt := inp_lt h ht
      rw [← dot_row hlt.1 hlt.2]
      exact horth t htB ht s hf

/-- **A null shift** of the XOR rows is `00000` or `11111`. -/
theorem rows_null {D : Circuit} (h : CritAt 4 1 D) (v : Nat → Bool)
    (hsupp : ∀ i, 5 ≤ i → v i = false)
    (horth : ∀ t, t < D.length → ∀ s, (D.getD t GATE_DEFAULT).fn = .xorLike s →
      dot 5 (row (D.getD t GATE_DEFAULT)) v = false) :
    (∀ i, i < 5 → v i = false) ∨ (∀ i, i < 5 → v i = true) := by
  exact h.raw_rows_null v hsupp horth

/-- The parts of an anchor: its input `u`, its earlier gate operand `g` and its bias. -/
theorem anchor_parts {D : Circuit} (h : CritAt 4 1 D) {W : Nat} (hW : Anchor D W) :
    ∃ u g sW, u < 5 ∧ g < W ∧ (D.getD W GATE_DEFAULT).fn = .xorLike sW ∧
      Rd D W (.inp u) ∧ Rd D W (.gate g) ∧ (∀ i, Rd D W (.inp i) → i = u) ∧
      (∀ v : Nat → Bool, dot 5 (row (D.getD W GATE_DEFAULT)) v = v u) ∧
      ∀ x, (runCircuitAux x [] D).getD W false =
        xor (xor (x u) ((runCircuitAux x [] D).getD g false)) sW := by
  have hwf := h.minimal.wf
  obtain ⟨hWl, ⟨sW, hsW⟩, hWio⟩ := hW
  have hlt := inp_lt h hWl
  have hncW := no_const_operand_of_lengthMinimal h.minimal h.profile hWl
  rw [← getD_eq_get_of_lt D W hWl GATE_DEFAULT] at hncW
  have hokW := refOk hwf hWl
  have hnon : ∀ w : Wire, ¬ IsInp w → wireRefOk W w → ¬ (∃ b, w = .const b) →
      ∃ g, w = .gate g ∧ g < W := by
    intro w hi hok hc
    cases w with
    | inp i => exact absurd ⟨i, rfl⟩ hi
    | gate k => exact ⟨k, rfl, hok⟩
    | const b => exact absurd ⟨b, rfl⟩ hc
  by_cases hli : IsInp (D.getD W GATE_DEFAULT).lhs
  · obtain ⟨i, ei⟩ := hli
    obtain ⟨g, eg, hg⟩ := hnon _ (hWio.mp ⟨i, ei⟩) hokW.2 (fun hb => hncW (Or.inr hb))
    refine ⟨i, g, sW, hlt.1 i ei, hg, hsW, Or.inl ei, Or.inr eg, fun j hj => ?_, fun v => ?_,
      fun x => ?_⟩
    · rcases hj with e | e
      · rw [ei] at e
        injection e with e
        exact e.symm
      · rw [eg] at e
        cases e
    · rw [dot_row hlt.1 hlt.2, ei, eg]
      exact Bool.xor_false _
    · rw [val_gate hwf hWl x, hsW, ei, eg]
      rfl
  · have hri : IsInp (D.getD W GATE_DEFAULT).rhs := by
      apply Classical.byContradiction
      intro hri
      exact hli (hWio.mpr hri)
    obtain ⟨i, ei⟩ := hri
    obtain ⟨g, eg, hg⟩ := hnon _ hli hokW.1 (fun hb => hncW (Or.inl hb))
    refine ⟨i, g, sW, hlt.2 i ei, hg, hsW, Or.inr ei, Or.inl eg, fun j hj => ?_, fun v => ?_,
      fun x => ?_⟩
    · rcases hj with e | e
      · rw [eg] at e
        cases e
      · rw [ei] at e
        injection e with e
        exact e.symm
    · rw [dot_row hlt.1 hlt.2, ei, eg]
      exact Bool.false_xor _
    · rw [val_gate hwf hWl x, hsW, ei, eg]
      show xor (xor ((runCircuitAux x [] D).getD g false) (x i)) sW = _
      cases x i <;> cases (runCircuitAux x [] D).getD g false <;> rfl

/-- **Rank with an anchor.** At most four forms cannot control every XOR row when some XOR gate
is an anchor: their common zero would be `11111`, which the anchor's row sees. -/
theorem rows_rank {D : Circuit} (h : CritAt 4 1 D) {W : Nat} (hW : Anchor D W)
    (Ls : List (Nat → Bool)) (hlen : Ls.length ≤ 4)
    (hcov : ∀ v : Nat → Bool, (∀ L ∈ Ls, dot 5 L v = false) →
      ∀ t, t < D.length → ∀ s, (D.getD t GATE_DEFAULT).fn = .xorLike s →
        dot 5 (row (D.getD t GATE_DEFAULT)) v = false) : False := by
  obtain ⟨u, _, sW, hu, _, hsW, _, _, _, hrow, _⟩ := anchor_parts h hW
  have hr := KnuthRawRank.forms_length_of_odd_row 5 1 (by omega) (by omega)
    D h.minimal.wf h.pos (computes5 h) h.noInputAND Ls
    (fun v _ horth => hcov v horth) W hW.lt sW hsW
    (by rw [hrow]; exact decide_eq_true hu)
  omega

/-- The rows of the XOR gates other than `W`. -/
def others (D : Circuit) (W : Nat) : List (Nat → Bool) :=
  ((L4R9ListCore.xorPositions D).erase W).map (fun k => row (D.getD k GATE_DEFAULT))

theorem others_length {D : Circuit} (hX : Xcount D = 5) {W : Nat} (hW : W < D.length)
    {sW : Bool} (hfW : (D.getD W GATE_DEFAULT).fn = .xorLike sW) : (others D W).length = 4 := by
  unfold others
  rw [List.length_map, List.length_erase_of_mem (L4R9ListCore.mem_xorPositions D hW hfW),
    L4R9ListCore.xorPositions_length, hX]

theorem mem_others {D : Circuit} {W k : Nat} (hk : k < D.length) {s : Bool}
    (hf : (D.getD k GATE_DEFAULT).fn = .xorLike s) (hkW : k ≠ W) :
    row (D.getD k GATE_DEFAULT) ∈ others D W :=
  List.mem_map_of_mem ((List.mem_erase_of_ne hkW).mpr (L4R9ListCore.mem_xorPositions D hk hf))

/-- A gate computing the constant `b`. -/
def cgt (b : Bool) : GateDef := { fn := .xorLike b, lhs := .const false, rhs := .const false }

/-- `D` with gate `W` forced to the constant `b`. -/
def forceGate (W : Nat) (D : Circuit) (b : Bool) : Circuit :=
  L4R3ReplaceGateAt.replaceGateAt W (cgt b) D

theorem replace_getD : ∀ (c : Circuit) (k : Nat) (gd' : GateDef) (q : Nat),
    q < c.length →
      (L4R3ReplaceGateAt.replaceGateAt k gd' c).getD q GATE_DEFAULT =
        if q = k then gd' else c.getD q GATE_DEFAULT
  | [], _, _, _, hq => absurd hq (Nat.not_lt_zero _)
  | _ :: _, 0, _, 0, _ => rfl
  | _ :: _, 0, _, _ + 1, _ => rfl
  | _ :: _, _ + 1, _, 0, _ => rfl
  | _ :: rest, k + 1, gd', q + 1, hq => by
      show (L4R3ReplaceGateAt.replaceGateAt k gd' rest).getD q GATE_DEFAULT = _
      rw [replace_getD rest k gd' q (by simpa using hq)]
      by_cases hqk : q = k
      · rw [ite_eq_left hqk, ite_eq_left (by omega)]
      · rw [ite_eq_right hqk, ite_eq_right (by omega)]
        rfl

theorem one_anchor_false {D : Circuit} (h : CritAt 4 1 D) {W : Nat} (hW : Anchor D W)
    (honly : ∀ k, Anchor D k → k = W) : False := by
  have hwf := h.minimal.wf
  obtain ⟨hWl, ⟨sW, hsW⟩, hWio⟩ := hW
  -- the gates of `D` other than `W`
  have hshape : ∀ t, t < D.length → t ≠ W →
      ((∃ k, (D.getD t GATE_DEFAULT).lhs = .gate k) ∧ (∃ k, (D.getD t GATE_DEFAULT).rhs = .gate k)) ∨
      ((∃ b, (D.getD t GATE_DEFAULT).lhs = .const b) ∧
        (∃ b, (D.getD t GATE_DEFAULT).rhs = .const b)) ∨
      ((∃ s, (D.getD t GATE_DEFAULT).fn = .xorLike s) ∧
        (∃ i, i < 5 ∧ (D.getD t GATE_DEFAULT).lhs = .inp i) ∧
        (∃ j, j < 5 ∧ (D.getD t GATE_DEFAULT).rhs = .inp j)) := by
    intro t ht htW
    have hin := no_extra_input_operand_of_lengthMinimal h.minimal h.profile ht
    have hnc := no_const_operand_of_lengthMinimal h.minimal h.profile ht
    rw [← getD_eq_get_of_lt D t ht GATE_DEFAULT] at hin hnc
    have hgate : ∀ w : Wire, ¬ IsInp w → ¬ (∃ b, w = .const b) → ∃ k, w = .gate k := by
      intro w hi hc
      cases w with
      | inp i => exact absurd ⟨i, rfl⟩ hi
      | gate k => exact ⟨k, rfl⟩
      | const b => exact absurd ⟨b, rfl⟩ hc
    have hl_nc : ¬ ∃ b, (D.getD t GATE_DEFAULT).lhs = .const b := fun hb => hnc (Or.inl hb)
    have hr_nc : ¬ ∃ b, (D.getD t GATE_DEFAULT).rhs = .const b := fun hb => hnc (Or.inr hb)
    cases hf : (D.getD t GATE_DEFAULT).fn with
    | andLike α β γ =>
        left
        obtain ⟨k1, e1, _⟩ := h.and_operand ht hf (Or.inl rfl)
        obtain ⟨k2, e2, _⟩ := h.and_operand ht hf (Or.inr rfl)
        exact ⟨⟨k1, e1⟩, ⟨k2, e2⟩⟩
    | xorLike s =>
        have hnotA : ¬ Anchor D t := fun hA => htW (honly t hA)
        by_cases hli : IsInp (D.getD t GATE_DEFAULT).lhs
        · have hri : IsInp (D.getD t GATE_DEFAULT).rhs := by
            apply Classical.byContradiction
            intro hri
            exact hnotA ⟨ht, ⟨s, hf⟩, ⟨fun _ => hri, fun _ => hli⟩⟩
          obtain ⟨i, ei⟩ := hli
          obtain ⟨j, ej⟩ := hri
          right; right
          exact ⟨⟨s, rfl⟩, ⟨i, hin.1 i ei, ei⟩, ⟨j, hin.2 j ej, ej⟩⟩
        · have hri : ¬ IsInp (D.getD t GATE_DEFAULT).rhs := by
            intro hri
            exact hnotA ⟨ht, ⟨s, hf⟩, ⟨fun hl => absurd hl hli, fun hnr => absurd hri hnr⟩⟩
          left
          exact ⟨hgate _ hli hl_nc, hgate _ hri hr_nc⟩
  -- `W` reads an input below `5` and an earlier gate
  have hinW := no_extra_input_operand_of_lengthMinimal h.minimal h.profile hWl
  have hncW := no_const_operand_of_lengthMinimal h.minimal h.profile hWl
  rw [← getD_eq_get_of_lt D W hWl GATE_DEFAULT] at hinW hncW
  have hokW := refOk hwf hWl
  obtain ⟨u, g, hu, hgW, hval⟩ : ∃ u g, u < 5 ∧ g < W ∧ ∀ x,
      (runCircuitAux x [] D).getD W false =
        xor (xor (x u) ((runCircuitAux x [] D).getD g false)) sW := by
    have hnon : ∀ w : Wire, ¬ IsInp w → wireRefOk W w → ¬ (∃ b, w = .const b) →
        ∃ g, w = .gate g ∧ g < W := by
      intro w hi hok hc
      cases w with
      | inp i => exact absurd ⟨i, rfl⟩ hi
      | gate k => exact ⟨k, rfl, hok⟩
      | const b => exact absurd ⟨b, rfl⟩ hc
    by_cases hli : IsInp (D.getD W GATE_DEFAULT).lhs
    · obtain ⟨i, ei⟩ := hli
      obtain ⟨g, eg, hg⟩ := hnon _ (hWio.mp ⟨i, ei⟩) hokW.2 (fun hb => hncW (Or.inr hb))
      refine ⟨i, g, hinW.1 i ei, hg, fun x => ?_⟩
      rw [val_gate hwf hWl x, hsW, ei, eg]
      rfl
    · have hri : IsInp (D.getD W GATE_DEFAULT).rhs := by
        apply Classical.byContradiction
        intro hri
        exact hli (hWio.mpr hri)
      obtain ⟨i, ei⟩ := hri
      obtain ⟨g, eg, hg⟩ := hnon _ hli hokW.1 (fun hb => hncW (Or.inl hb))
      refine ⟨i, g, hinW.2 i ei, hg, fun x => ?_⟩
      rw [val_gate hwf hWl x, hsW, ei, eg]
      show xor (xor ((runCircuitAux x [] D).getD g false) (x i)) sW = _
      cases x i <;> cases (runCircuitAux x [] D).getD g false <;> rfl
  -- gates below `W` are invariant; `W` flips
  have hbelow := inv_sig hwf W (fun t htW ht => hshape t ht (by omega))
  have hWflip : ∀ x, (runCircuitAux (sig x) [] D).getD W false =
      !((runCircuitAux x [] D).getD W false) := by
    intro x
    rw [hval, hval, hbelow x g hgW (by omega)]
    simp only [sig, hu, decide_true]
    cases x u <;> cases (runCircuitAux x [] D).getD g false <;> cases sW <;> rfl
  -- `W` forced to a constant
  have hClen : ∀ b, (forceGate W D b).length = D.length := fun b =>
    L4R3ReplaceGateAt.replaceGateAt_length D W (cgt b)
  have hCwf : ∀ b, WFFrom 0 (forceGate W D b) := fun b =>
    L4R3ReplaceGateAt.WF_replaceGateAt D hwf W (cgt b) trivial trivial
  have hCget : ∀ b t, t < D.length → (forceGate W D b).getD t GATE_DEFAULT =
      if t = W then cgt b else D.getD t GATE_DEFAULT := fun b t ht => replace_getD D W (cgt b) t ht
  have hCinv : ∀ b x, ∀ t, t < (forceGate W D b).length →
      (runCircuitAux (sig x) [] (forceGate W D b)).getD t false =
        (runCircuitAux x [] (forceGate W D b)).getD t false := by
    intro b x t ht
    apply inv_sig (hCwf b) (forceGate W D b).length _ x t ht ht
    intro t' _ ht'
    rw [hClen] at ht'
    rw [hCget b t' ht']
    by_cases htW : t' = W
    · rw [ite_eq_left htW]
      right; left
      exact ⟨⟨false, rfl⟩, ⟨false, rfl⟩⟩
    · rw [ite_eq_right htW]
      exact hshape t' ht' htW
  -- `D` agrees with `C (W x)` at `x`
  have hagree : ∀ x, circuitOutput (forceGate W D ((runCircuitAux x [] D).getD W false)) x =
      circuitOutput D x := by
    intro x
    unfold circuitOutput forceGate
    rw [L4R3ReplaceGateAt.runCircuitAux_replaceGateAt x [] D W _
      (L4R3ReplaceGateAt.replacementCorrectFrom_of_computed x [] D hwf W hWl
        (cgt ((runCircuitAux x [] D).getD W false)) trivial trivial
        (by
          simp only [cgt, L4R3ReplaceGateAt.computedWireFrom, List.nil_append]
          rw [← val_gate hwf hWl x]
          show xor (xor false false) _ = _
          cases (runCircuitAux x [] D).getD W false <;> rfl))]
  -- so `forceGate W D false` computes `MOD₃^{5,1}`
  have hpos : 0 < D.length := h.pos
  have hCfalse : ∀ x, circuitOutput (forceGate W D false) x = MOD 3 1 5 x := by
    intro x
    cases hb : (runCircuitAux x [] D).getD W false
    · rw [← hb, hagree, computes5 h]
    · have hb' : (runCircuitAux (sig x) [] D).getD W false = false := by
        rw [hWflip, hb]; rfl
      have e1 := hagree (sig x)
      rw [hb', computes5 h, MOD_sig] at e1
      rw [← e1, output_eq_getD_last _ _ (by rw [hClen]; exact hpos),
        output_eq_getD_last _ _ (by rw [hClen]; exact hpos)]
      exact (hCinv false x _ (by rw [hClen]; omega)).symm
  have hmin : LengthMinimalFor (MOD 3 1 5) (forceGate W D false) :=
    lengthMinimalFor_of_same_length h.minimal (hCwf false) hCfalse (hClen false)
  have hWC : W < (forceGate W D false).length := by rw [hClen]; exact hWl
  apply no_const_operand_of_lengthMinimal hmin h.profile hWC
  left
  refine ⟨false, ?_⟩
  rw [← getD_eq_get_of_lt (forceGate W D false) W hWC GATE_DEFAULT, hCget false W hWl, ite_eq_left rfl]
  rfl

/-- **Edges.** With five XOR gates and exactly two anchors, every other XOR gate reads two
distinct inputs: without input operands the other four rows would control all five. -/
theorem two_edges {D : Circuit} (h : CritAt 4 1 D) (hX : Xcount D = 5) {wa wb : Nat}
    (ha : Anchor D wa) (honly : ∀ k, Anchor D k → k = wa ∨ k = wb)
    {t : Nat} (ht : t < D.length) {s : Bool} (hf : (D.getD t GATE_DEFAULT).fn = .xorLike s)
    (hta : t ≠ wa) (htb : t ≠ wb) :
    ∃ a b, a < 5 ∧ b < 5 ∧ a ≠ b ∧ (D.getD t GATE_DEFAULT).lhs = .inp a ∧
      (D.getD t GATE_DEFAULT).rhs = .inp b := by
  have hnA : ¬ Anchor D t := fun hA => by
    rcases honly t hA with e | e
    · exact hta e
    · exact htb e
  have hlt := inp_lt h ht
  have hnc := no_const_operand_of_lengthMinimal h.minimal h.profile ht
  have hnd := no_duplicate_operand_of_lengthMinimal h.minimal h.profile ht
  rw [← getD_eq_get_of_lt D t ht GATE_DEFAULT] at hnc hnd
  cases hl : (D.getD t GATE_DEFAULT).lhs with
  | const c0 => exact (hnc (Or.inl ⟨c0, hl⟩)).elim
  | inp a =>
      cases hr : (D.getD t GATE_DEFAULT).rhs with
      | const c0 => exact (hnc (Or.inr ⟨c0, hr⟩)).elim
      | inp b => exact ⟨a, b, hlt.1 a hl, hlt.2 b hr, fun e => hnd (by rw [hl, hr, e]), rfl, rfl⟩
      | gate k =>
          refine (hnA ⟨ht, ⟨s, hf⟩, ?_⟩).elim
          rw [hl, hr]
          exact ⟨fun _ ⟨_, e⟩ => (by cases e), fun _ => ⟨a, rfl⟩⟩
  | gate k =>
      cases hr : (D.getD t GATE_DEFAULT).rhs with
      | const c0 => exact (hnc (Or.inr ⟨c0, hr⟩)).elim
      | inp b =>
          refine (hnA ⟨ht, ⟨s, hf⟩, ?_⟩).elim
          rw [hl, hr]
          exact ⟨fun ⟨_, e⟩ => (by cases e), fun hn => (hn ⟨b, rfl⟩).elim⟩
      | gate k' =>
          exfalso
          apply rows_rank h ha (others D t) (Nat.le_of_eq (others_length hX ht hf))
          intro v horth q hq sq hfq
          by_cases hqt : q = t
          · rw [hqt, dot_row hlt.1 hlt.2, hl, hr]
            rfl
          · exact horth _ (mem_others hq hfq hqt)

/-- Two anchors of a circuit with five XOR gates read different inputs. -/
theorem anchor_inputs_ne {D : Circuit} (h : CritAt 4 1 D) (hX : Xcount D = 5) {wa wb : Nat}
    (hab : wa ≠ wb) (ha : Anchor D wa) (hb : Anchor D wb) {u u2 : Nat}
    (hua : ∀ v : Nat → Bool, dot 5 (row (D.getD wa GATE_DEFAULT)) v = v u)
    (hub : ∀ v : Nat → Bool, dot 5 (row (D.getD wb GATE_DEFAULT)) v = v u2) : u ≠ u2 := by
  intro e
  obtain ⟨_, ⟨sa, hsa⟩, _⟩ := id ha
  obtain ⟨_, ⟨sb, hsb⟩, _⟩ := id hb
  apply rows_rank h ha (others D wb) (Nat.le_of_eq (others_length hX hb.lt hsb))
  intro v horth q hq s hfq
  by_cases hqb : q = wb
  · have := horth _ (mem_others ha.lt hsa hab)
    rw [hua] at this
    rw [hqb, hub, ← e]
    exact this
  · exact horth _ (mem_others hq hfq hqb)

/-- **No anchor is the output** when there are five XOR gates and a second anchor: the shift
orthogonal to the other four rows would be an antiperiod of `MOD₃^{5,1}`. -/
theorem anchor_not_last {D : Circuit} (h : CritAt 4 1 D) (hX : Xcount D = 5) {W W' : Nat}
    (hW : Anchor D W) (hW' : Anchor D W') (hne : W' ≠ W) : W ≠ D.length - 1 := by
  intro hlast
  have hWl := hW.lt
  obtain ⟨u, g, sW, hu, hg, hsW, _, _, _, hrow, hval⟩ := anchor_parts h hW
  obtain ⟨u', _, sW', hu', _, hsW', _, _, _, hrow', _⟩ := anchor_parts h hW'
  obtain ⟨v, hsupp, ⟨i, hi, hvi⟩, horth⟩ :=
    exists_orth 5 (others D W) (by rw [others_length hX hWl hsW]; omega)
  have hoth : ∀ k, k < D.length → ∀ s, (D.getD k GATE_DEFAULT).fn = .xorLike s → k ≠ W →
      dot 5 (row (D.getD k GATE_DEFAULT)) v = false :=
    fun k hk _ hf hkW => horth _ (mem_others hk hf hkW)
  have hones : ∀ j, j < 5 → v j = true := by
    cases hvu : v u
    · rcases rows_null h v hsupp (fun k hk s hf => by
          by_cases hkW : k = W
          · rw [hkW, hrow, hvu]
          · exact hoth k hk s hf hkW) with h0 | h1
      · rw [h0 i hi] at hvi
        cases hvi
      · exact h1
    · have hanti : ∀ x, MOD 3 1 5 (flipBelow 5 v x) = xor (MOD 3 1 5 x) true := by
        intro x
        rw [← shiftIn_eq_flipBelow 5 v x hsupp, ← computes5 h, ← computes5 h,
          output_eq_getD_last D _ h.pos, output_eq_getD_last D x h.pos, ← hlast, hval, hval,
          rows_inv h v W (fun k hkW hk s hf => hoth k hk s hf (by omega)) x g hg (by omega)]
        show xor (xor (xor (x u) (v u)) ((runCircuitAux x [] D).getD g false)) sW =
          xor (xor (xor (x u) ((runCircuitAux x [] D).getD g false)) sW) true
        rw [hvu]
        cases x u <;> cases (runCircuitAux x [] D).getD g false <;> cases sW <;> rfl
      rcases shift_class v true hanti with h0 | h1
      · rw [h0 u hu] at hvu
        cases hvu
      · exact h1
  have := hoth W' hW'.lt sW' hsW' hne
  rw [hrow', hones u' hu'] at this
  cases this

theorem count_one (a : Nat) : ∀ n, ((List.range n).filter (fun i => decide (i = a))).length =
    if a < n then 1 else 0
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.filter_append, List.length_append, count_one a n]
      by_cases hna : n = a
      · subst hna
        simp
      · simp [hna]
        split <;> split <;> omega

/-- **Degree sum** when every XOR gate other than `w` reads two inputs below `5` and `w` and the
AND gates read none: the five input degrees add up to `2 (X − 1)`. -/
theorem deg_sum_but {c : Circuit} {w : Nat} (hw : w < c.length)
    (hterm : ∀ q, q < c.length →
      ((List.range 5).filter (fun i => refsInpB (c.getD q GATE_DEFAULT) i)).length +
        2 * bitNat (decide (q = w)) = 2 * bitNat (isSumFn (c.getD q GATE_DEFAULT).fn)) :
    ((List.range 5).map (fun i => inpOutDeg c i)).sum + 2 = 2 * Xcount c := by
  have hswap := sum_filter_count_swap (List.range 5) (List.range c.length)
    (fun i q => refsInpB (c.getD q GATE_DEFAULT) i)
  have hleft : ((List.range 5).map (fun i => inpOutDeg c i)).sum =
      ((List.range 5).map (fun i => ((List.range c.length).filter
        (fun q => refsInpB (c.getD q GATE_DEFAULT) i)).length)).sum := rfl
  have hsum := congrArg List.sum (List.map_congr_left (l := List.range c.length)
    (fun q hq => hterm q (List.mem_range.mp hq)))
  rw [sum_map_add_nat, sum_map_two_mul, sum_map_two_mul, ← filter_length_eq_sum_bitNat,
    ← filter_length_eq_sum_bitNat, count_one w c.length, ite_eq_left hw] at hsum
  have hr := KnuthShift.range_filter_getD_length (fun gd : GateDef => isSumFn gd.fn)
    GATE_DEFAULT c
  rw [hr] at hsum
  have hXc : (c.filter (fun gd => isSumFn gd.fn)).length = Xcount c := by
    unfold Xcount
    congr 1
  rw [hleft, hswap]
  omega

theorem refsInpB_false {gd : GateDef} {i : Nat} (hl : gd.lhs ≠ .inp i) (hr : gd.rhs ≠ .inp i) :
    refsInpB gd i = false := by
  unfold refsInpB
  simp [hl, hr]

theorem rewire_getD (p : Nat) (z : Wire) (s : Bool) (c : Circuit) {t : Nat} (ht : t < c.length) :
    (rewireCircuit p z s c).getD t GATE_DEFAULT =
      rewireGate p z s (c.getD t GATE_DEFAULT) := by
  unfold rewireCircuit
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem ht]
  rfl

theorem isSum_rewire (p : Nat) (z : Wire) (s : Bool) (gd : GateDef) :
    isSumFn (rewireGate p z s gd).fn = isSumFn gd.fn := by
  unfold rewireGate
  by_cases hl : gd.lhs = Wire.gate p <;> by_cases hr : gd.rhs = Wire.gate p <;>
    simp only [hl, hr, ite_true, ite_false, id] <;>
    cases gd.fn <;> rfl

theorem isXor_rewire (p : Nat) (z : Wire) (s : Bool) (gd : GateDef) :
    L4Parity.isXorGateB (rewireGate p z s gd) = L4Parity.isXorGateB gd := by
  unfold L4Parity.isXorGateB rewireGate
  by_cases hl : gd.lhs = Wire.gate p <;> by_cases hr : gd.rhs = Wire.gate p <;>
    simp only [hl, hr, ite_true, ite_false, id] <;>
    cases gd.fn <;> rfl

theorem isXor_of_fn {gd : GateDef} {s : Bool} (h : gd.fn = .xorLike s) :
    L4Parity.isXorGateB gd = true := by
  simp only [L4Parity.isXorGateB, h]

theorem rewireWire_ne_gate {p : Nat} {z : Wire} (hz : z ≠ .gate p) (w : Wire) :
    rewireWire p z w ≠ .gate p := by
  cases w with
  | inp j => intro h; cases h
  | const b => intro h; cases h
  | gate q =>
      simp only [rewireWire]
      split
      · exact hz
      · rename_i hq; intro h; injection h with e; exact hq e

/-- A gate operand stays a gate operand after rewiring to a gate. -/
theorem rewire_gate_ne_inp {p q k : Nat} {w : Wire} (h : w = .gate k) (i : Nat) :
    rewireWire p (.gate q) w ≠ .inp i := by
  rw [h]
  simp only [rewireWire]
  split <;> intro e <;> cases e

theorem inpVal_rewire {p q k : Nat} {w : Wire} (h : w = .gate k) (v : Nat → Bool) :
    inpVal (rewireWire p (.gate q) w) v = false := by
  rw [h]
  simp only [rewireWire]
  split <;> rfl

/-- The new edge `u ⊕ u₂`. -/
def edgeGate (u u2 : Nat) : GateDef := { fn := .xorLike false, lhs := .inp u, rhs := .inp u2 }

/-- The second anchor reading the new edge at `wa` instead of its input. -/
def anchorGate (s : Bool) (wa V : Nat) : GateDef :=
  { fn := .xorLike s, lhs := .gate wa, rhs := .gate V }

theorem edgeGate_fn (u u2 : Nat) : (edgeGate u u2).fn = .xorLike false := rfl
theorem edgeGate_lhs (u u2 : Nat) : (edgeGate u u2).lhs = .inp u := rfl
theorem edgeGate_rhs (u u2 : Nat) : (edgeGate u u2).rhs = .inp u2 := rfl
theorem anchorGate_fn (s : Bool) (a b : Nat) : (anchorGate s a b).fn = .xorLike s := rfl
theorem anchorGate_lhs (s : Bool) (a b : Nat) : (anchorGate s a b).lhs = .gate a := rfl
theorem anchorGate_rhs (s : Bool) (a b : Nat) : (anchorGate s a b).rhs = .gate b := rfl

/-- **The surgery** on anchors `wa < wb`: `wa` becomes the edge `u ⊕ u₂`, its readers read its
operand `V₁`, and `wb` reads the edge and `V₂`. -/
def surgery (wa wb V1 V2 u u2 : Nat) (sa sb : Bool) (D : Circuit) : Circuit :=
  L4R3ReplaceGateAt.replaceGateAt wb (anchorGate sb wa V2)
    (L4R3ReplaceGateAt.replaceGateAt wa (edgeGate u u2) (rewireCircuit wa (.gate V1) sa D))

theorem surgery_length (wa wb V1 V2 u u2 : Nat) (sa sb : Bool) (D : Circuit) :
    (surgery wa wb V1 V2 u u2 sa sb D).length = D.length := by
  simp only [surgery, L4R3ReplaceGateAt.replaceGateAt_length, rewireCircuit_length]

theorem surgery_getD (wa wb V1 V2 u u2 : Nat) (sa sb : Bool) (D : Circuit) {q : Nat}
    (hq : q < D.length) :
    (surgery wa wb V1 V2 u u2 sa sb D).getD q GATE_DEFAULT =
      if q = wb then anchorGate sb wa V2 else if q = wa then edgeGate u u2 else
        rewireGate wa (.gate V1) sa (D.getD q GATE_DEFAULT) := by
  unfold surgery
  rw [replace_getD _ wb _ q (by
      simp only [L4R3ReplaceGateAt.replaceGateAt_length, rewireCircuit_length]; exact hq),
    replace_getD _ wa _ q (by simp only [rewireCircuit_length]; exact hq),
    rewire_getD _ _ _ _ hq]

theorem surgery_wf {D : Circuit} (hwf : WFFrom 0 D) {wa wb V1 V2 u u2 : Nat} {sa sb : Bool}
    (hV1 : V1 < wa) (hab : wa < wb) (hV2 : V2 < wb) :
    WFFrom 0 (surgery wa wb V1 V2 u u2 sa sb D) := by
  unfold surgery
  apply L4R3ReplaceGateAt.WF_replaceGateAt _ _ wb (anchorGate sb wa V2) (show wa < wb from hab)
    (show V2 < wb from hV2)
  exact L4R3ReplaceGateAt.WF_replaceGateAt _ (WFFrom_rewireCircuit 0 wa (.gate V1) sa
    (fun k hk => by injection hk with e; omega) D hwf) wa _ trivial trivial

theorem two_anchors_lt {D : Circuit} (h : CritAt 4 1 D) (hX : Xcount D = 5) {wa wb : Nat}
    (hlt : wa < wb) (ha : Anchor D wa) (hb : Anchor D wb)
    (honly : ∀ k, Anchor D k → k = wa ∨ k = wb) : False := by
  have hwf := h.minimal.wf
  have hD9 : D.length = 9 := by have := h.length_eq; omega
  have hbl := hb.lt
  obtain ⟨u, V1, sa, hu, hV1, hsa, _, _, _, hrowa, hvala⟩ := anchor_parts h ha
  obtain ⟨u2, V2, sb, hu2, hV2, hsb, _, _, _, hrowb, hvalb⟩ := anchor_parts h hb
  have huu : u ≠ u2 := anchor_inputs_ne h hX (by omega) ha hb hrowa hrowb
  -- `W₂` on `x_u = 0`, through `V₁` if it reads `W₁`
  obtain ⟨V2', sb', hV2'lt, hV2'ne, hvalb'⟩ : ∃ V2' sb', V2' < wb ∧ V2' ≠ wa ∧ ∀ x, x u = false →
      (runCircuitAux x [] D).getD wb false =
        xor (xor (x u2) ((runCircuitAux x [] D).getD V2' false)) sb' := by
    by_cases hV2a : V2 = wa
    · refine ⟨V1, xor sb sa, by omega, by omega, fun x hx => ?_⟩
      rw [hvalb, hV2a, hvala, hx]
      cases x u2 <;> cases (runCircuitAux x [] D).getD V1 false <;> cases sa <;> cases sb <;> rfl
    · exact ⟨V2, sb, hV2, hV2a, fun x _ => hvalb x⟩
  obtain ⟨D2, hD2⟩ : ∃ D2, D2 = surgery wa wb V1 V2' u u2 sa sb' D := ⟨_, rfl⟩
  have hlen2 : D2.length = 9 := by rw [hD2, surgery_length, hD9]
  have hwf2 : WFFrom 0 D2 := by rw [hD2]; exact surgery_wf hwf hV1 hlt hV2'lt
  have hpos2 : 0 < D2.length := by rw [hlen2]; omega
  have hget2 : ∀ q, q < 9 → D2.getD q GATE_DEFAULT =
      if q = wb then anchorGate sb' wa V2' else if q = wa then edgeGate u u2 else
        rewireGate wa (.gate V1) sa (D.getD q GATE_DEFAULT) := by
    intro q hq
    rw [hD2, surgery_getD wa wb V1 V2' u u2 sa sb' D (show q < D.length by omega)]
  have hgetW : D2.getD wb GATE_DEFAULT = anchorGate sb' wa V2' := by
    rw [hget2 wb (by omega), ite_eq_left rfl]
  have hgetE : D2.getD wa GATE_DEFAULT = edgeGate u u2 := by
    rw [hget2 wa (by omega), ite_eq_right (show wa ≠ wb by omega), ite_eq_left rfl]
  have hgetO : ∀ q, q < 9 → q ≠ wa → q ≠ wb →
      D2.getD q GATE_DEFAULT = rewireGate wa (.gate V1) sa (D.getD q GATE_DEFAULT) := by
    intro q hq hqa hqb
    rw [hget2 q hq, ite_eq_right hqb, ite_eq_right hqa]
  -- the edges of `D` are unchanged
  have hsame : ∀ q, q < 9 → q ≠ wa → q ≠ wb → ∀ s, (D.getD q GATE_DEFAULT).fn = .xorLike s →
      D2.getD q GATE_DEFAULT = D.getD q GATE_DEFAULT := by
    intro q hq hqa hqb s hf
    obtain ⟨a, b, _, _, _, el, er⟩ :=
      two_edges h hX ha honly (show q < D.length by omega) hf hqa hqb
    rw [hgetO q hq hqa hqb]
    exact rewireGate_eq_of_not_gate _ _ _ _ (fun k e => by rw [el] at e; cases e)
      (fun k e => by rw [er] at e; cases e)
  have hedge2 : ∀ q, q < 9 → q ≠ wa → q ≠ wb → ∀ s, (D.getD q GATE_DEFAULT).fn = .xorLike s →
      ∀ a b, (D.getD q GATE_DEFAULT).lhs = .inp a → (D.getD q GATE_DEFAULT).rhs = .inp b →
        Reads D2 q a b := by
    intro q hq hqa hqb s hf a b el er
    have heq := hsame q hq hqa hqb s hf
    exact ⟨by rw [hlen2]; exact hq, ⟨s, by rw [heq, hf]⟩,
      Or.inl ⟨by rw [heq, el], by rw [heq, er]⟩⟩
  have hRe : Reads D2 wa u u2 :=
    ⟨by rw [hlen2]; omega, ⟨false, by rw [hgetE, edgeGate_fn]⟩,
      Or.inl ⟨by rw [hgetE, edgeGate_lhs], by rw [hgetE, edgeGate_rhs]⟩⟩
  -- on `x_u = 0` the surgery changes no gate but `wa`
  have hwa0 : ∀ x, x u = false →
      (runCircuitAux x [] D).getD wa false = xor ((runCircuitAux x [] D).getD V1 false) sa := by
    intro x hx
    rw [hvala, hx, Bool.false_xor]
  have hV1ne : (Wire.gate V1 : Wire) ≠ .gate wa := by
    intro e
    injection e with e
    omega
  have hagree : ∀ x, x u = false → ∀ t, t < 9 → t ≠ wa →
      (runCircuitAux x [] D2).getD t false = (runCircuitAux x [] D).getD t false := by
    intro x hx t
    induction t using Nat.strongRecOn with
    | _ t ih =>
      intro ht htwa
      have ht2 : t < D2.length := by rw [hlen2]; exact ht
      by_cases htb : t = wb
      · have hwa2 : (runCircuitAux x [] D2).getD wa false = x u2 := by
          rw [val_gate hwf2 (show wa < D2.length by omega) x, hgetE]
          show xor (xor (x u) (x u2)) false = x u2
          rw [hx, Bool.false_xor, Bool.xor_false]
        rw [val_gate hwf2 ht2 x, htb, hgetW, hvalb' x hx]
        show xor (xor ((runCircuitAux x [] D2).getD wa false)
          ((runCircuitAux x [] D2).getD V2' false)) sb' = _
        rw [hwa2, ih V2' (by omega) (by omega) hV2'ne]
      · have hok2 := refOk hwf2 ht2
        rw [hgetO t ht htwa htb] at hok2
        have hop : ∀ w : Wire, wireRefOk t w → w ≠ .gate wa →
            getWire x (runCircuitAux x [] D2) w = getWire x (runCircuitAux x [] D) w := by
          intro w hw hne
          cases w with
          | inp i => rfl
          | const b => rfl
          | gate k =>
              have hk : k < t := hw
              exact ih k hk (by omega) (fun e => hne (by rw [e]))
        rw [val_gate hwf2 ht2 x, hgetO t ht htwa htb, val_gate hwf (show t < D.length by omega) x,
          evalGate_rewireGate wa (.gate V1) sa x (runCircuitAux x [] D) (hwa0 x hx)
            (D.getD t GATE_DEFAULT),
          hop _ hok2.1 (rewireWire_ne_gate hV1ne _), hop _ hok2.2 (rewireWire_ne_gate hV1ne _)]
  -- a shift that keeps `u ⊕ u₂` and every edge changes no gate of the surgery
  have hinv2 : ∀ v : Nat → Bool, v u = v u2 →
      (∀ q, q < 9 → q ≠ wa → q ≠ wb → ∀ s, (D.getD q GATE_DEFAULT).fn = .xorLike s →
        ∀ a b, a < 5 → b < 5 → (D.getD q GATE_DEFAULT).lhs = .inp a →
          (D.getD q GATE_DEFAULT).rhs = .inp b → v a = v b) →
      ∀ x t, t < 9 → (runCircuitAux (shiftIn v x) [] D2).getD t false =
        (runCircuitAux x [] D2).getD t false := by
    intro v huv hedge x t ht
    refine shift_inv hwf2 v 9 (fun q hq _ => ?_) x t ht (by rw [hlen2]; exact ht)
    by_cases hqb : q = wb
    · left
      rw [hqb, hgetW, anchorGate_lhs, anchorGate_rhs]
      exact ⟨rfl, rfl⟩
    · by_cases hqa : q = wa
      · right
        rw [hqa, hgetE, edgeGate_fn, edgeGate_lhs, edgeGate_rhs]
        refine ⟨⟨false, rfl⟩, ?_⟩
        show xor (v u) (v u2) = false
        rw [huv, Bool.xor_self]
      · rw [hgetO q hq hqa hqb]
        cases hf : (D.getD q GATE_DEFAULT).fn with
        | andLike α β γ =>
            left
            obtain ⟨k1, e1, _⟩ := h.and_operand (show q < D.length by omega) hf (Or.inl rfl)
            obtain ⟨k2, e2, _⟩ := h.and_operand (show q < D.length by omega) hf (Or.inr rfl)
            exact ⟨inpVal_rewire e1 v, inpVal_rewire e2 v⟩
        | xorLike s =>
            right
            obtain ⟨a, b, ha5, hb5, _, el, er⟩ :=
              two_edges h hX ha honly (show q < D.length by omega) hf hqa hqb
            rw [rewireGate_eq_of_not_gate _ _ _ _ (fun k e => by rw [el] at e; cases e)
              (fun k e => by rw [er] at e; cases e), hf, el, er]
            refine ⟨⟨s, rfl⟩, ?_⟩
            show xor (v a) (v b) = false
            rw [hedge q hq hqa hqb s hf a b ha5 hb5 el er, Bool.xor_self]
  have hsig : ∀ x t, t < 9 →
      (runCircuitAux (sig x) [] D2).getD t false = (runCircuitAux x [] D2).getD t false :=
    hinv2 (fun i => decide (i < 5)) (by simp [hu, hu2])
      (fun _ _ _ _ _ _ a b ha5 hb5 _ _ => by simp [ha5, hb5])
  -- so the surgery computes `MOD₃^{5,1}`: `x` and `sig x` give it the same value
  have h8 : (8 : Nat) ≠ wa := by omega
  have hcomp2 : ∀ x, circuitOutput D2 x = MOD 3 1 5 x := by
    intro x
    have hl2 : D2.length - 1 = 8 := by rw [hlen2]
    have hlD : D.length - 1 = 8 := by rw [hD9]
    rw [output_eq_getD_last D2 x hpos2, hl2]
    cases hxu : x u
    · rw [hagree x hxu 8 (by omega) h8, ← hlD, ← output_eq_getD_last D x h.pos, computes5 h]
    · have hsu : sig x u = false := by simp [sig, hu, hxu]
      rw [← hsig x 8 (by omega), hagree (sig x) hsu 8 (by omega) h8, ← hlD,
        ← output_eq_getD_last D _ h.pos, computes5 h, MOD_sig]
  have hcrit2 : CritAt 4 1 D2 :=
    ⟨h.hm, h.hδ, lengthMinimalFor_of_same_length h.minimal hwf2 hcomp2 (by rw [hlen2, hD9]),
      by rw [hlen2]; omega, h.below⟩
  have hX2 : Xcount D2 = 5 := by
    have hxp : L4R9ListCore.xorPositions D2 = L4R9ListCore.xorPositions D := by
      unfold L4R9ListCore.xorPositions
      rw [hlen2, hD9]
      apply List.filter_congr
      intro q hq
      have hq9 := List.mem_range.mp hq
      show L4Parity.isXorGateB (D2.getD q GATE_DEFAULT) = L4Parity.isXorGateB (D.getD q GATE_DEFAULT)
      rw [hget2 q hq9]
      by_cases hqb : q = wb
      · rw [ite_eq_left hqb, hqb, isXor_of_fn (anchorGate_fn sb' wa V2'), isXor_of_fn hsb]
      · rw [ite_eq_right hqb]
        by_cases hqa : q = wa
        · rw [ite_eq_left hqa, hqa, isXor_of_fn (edgeGate_fn u u2), isXor_of_fn hsa]
        · rw [ite_eq_right hqa, isXor_rewire]
    rw [← L4R9ListCore.xorPositions_length, hxp, L4R9ListCore.xorPositions_length, hX]
  -- the path of the four input XOR gates of the surgery
  have hrr : ∀ {i q : Nat}, q ∈ inpReaders D2 i → ∃ j, j < 5 ∧ j ≠ i ∧ i < 5 ∧ Reads D2 q i j := by
    intro i q hq
    obtain ⟨hql, href⟩ := mem_inpReaders hq
    rw [← getD_eq_get_of_lt D2 q hql GATE_DEFAULT] at href
    have hq9 : q < 9 := by rw [hlen2] at hql; exact hql
    by_cases hqb : q = wb
    · rw [hqb, hgetW, anchorGate_lhs, anchorGate_rhs] at href
      rcases href with e | e <;> cases e
    · by_cases hqa : q = wa
      · rw [hqa] at hq ⊢
        rcases hRe.endpoint hq with rfl | rfl
        · exact ⟨u2, hu2, Ne.symm huu, hu, hRe⟩
        · exact ⟨u, hu, huu, hu2, hRe.symm⟩
      · cases hf : (D.getD q GATE_DEFAULT).fn with
        | andLike α β γ =>
            exfalso
            obtain ⟨k1, e1, _⟩ := h.and_operand (show q < D.length by omega) hf (Or.inl rfl)
            obtain ⟨k2, e2, _⟩ := h.and_operand (show q < D.length by omega) hf (Or.inr rfl)
            rw [hgetO q hq9 hqa hqb] at href
            rcases href with e | e
            · exact rewire_gate_ne_inp (p := wa) (q := V1) e1 i e
            · exact rewire_gate_ne_inp (p := wa) (q := V1) e2 i e
        | xorLike s =>
            obtain ⟨a, b, ha5, hb5, hab, el, er⟩ :=
              two_edges h hX ha honly (show q < D.length by omega) hf hqa hqb
            have hR := hedge2 q hq9 hqa hqb s hf a b el er
            rcases hR.endpoint hq with rfl | rfl
            · exact ⟨b, hb5, Ne.symm hab, ha5, hR⟩
            · exact ⟨a, ha5, hab, hb5, hR.symm⟩
  have hcl : ∀ S : Nat → Bool, (∀ q a b, Reads D2 q a b → S a = true → S b = true) →
      ∀ {a b : Nat}, a < 5 → b < 5 → S a = true → S b = false → False := by
    intro S hS a b ha5 hb5 hSa hSb
    have hSe : ∀ q c d, Reads D2 q c d → S c = S d := by
      intro q c d hR
      cases hc : S c
      · cases hd : S d
        · rfl
        · rw [hS q d c hR.symm hd] at hc
          cases hc
      · exact (hS q c d hR hc).symm
    let v : Nat → Bool := fun i => S i && decide (i < 5)
    have hsupp : ∀ i, 5 ≤ i → v i = false := by
      intro i hi
      simp [v]
      omega
    have hinv := hinv2 v (by simp [v, hu, hu2, hSe wa u u2 hRe])
      (fun q hq hqa hqb s hf a' b' ha' hb' el er => by
        have := hSe q a' b' (hedge2 q hq hqa hqb s hf a' b' el er)
        simp [v, this, ha', hb'])
    have hper : ∀ x, MOD 3 1 5 (flipBelow 5 v x) = xor (MOD 3 1 5 x) false := by
      intro x
      rw [Bool.xor_false, ← shiftIn_eq_flipBelow 5 v x hsupp, ← hcomp2, ← hcomp2,
        output_eq_getD_last D2 _ hpos2, output_eq_getD_last D2 x hpos2, hlen2]
      exact hinv x 8 (by omega)
    rcases shift_class v false hper with h0 | h1
    · have := h0 a ha5
      simp [v, hSa, ha5] at this
    · have := h1 b hb5
      simp [v, hSb] at this
  have hdeg : ∀ i, i < 5 → 1 ≤ inpOutDeg D2 i ∧ inpOutDeg D2 i ≤ 2 := fun i hi =>
    ⟨inputs_live_of_lengthMinimal hcrit2.minimal hcrit2.profile i hi, hcrit2.deg_le_two hi⟩
  have hterm2 : ∀ q, q < D2.length →
      ((List.range 5).filter (fun i => refsInpB (D2.getD q GATE_DEFAULT) i)).length +
        2 * bitNat (decide (q = wb)) = 2 * bitNat (isSumFn (D2.getD q GATE_DEFAULT).fn) := by
    intro q hq
    have hq9 : q < 9 := by rw [hlen2] at hq; exact hq
    by_cases hqb : q = wb
    · rw [hqb, hgetW, filter_length_zero_of_forall_false _ _ (fun i _ =>
        refsInpB_false (by rw [anchorGate_lhs]; intro e; cases e)
          (by rw [anchorGate_rhs]; intro e; cases e)), anchorGate_fn]
      simp [bitNat, isSumFn]
    · have hb0 : bitNat (decide (q = wb)) = 0 := by simp [bitNat, hqb]
      rw [hb0]
      by_cases hqa : q = wa
      · rw [hqa, hgetE, edgeGate_fn]
        simp only [refsInpB_inp (edgeGate_lhs u u2) (edgeGate_rhs u u2), count_two u u2 huu 5,
          ite_eq_left hu, ite_eq_left hu2]
        rfl
      · cases hf : (D.getD q GATE_DEFAULT).fn with
        | andLike α β γ =>
            obtain ⟨k1, e1, _⟩ := h.and_operand (show q < D.length by omega) hf (Or.inl rfl)
            obtain ⟨k2, e2, _⟩ := h.and_operand (show q < D.length by omega) hf (Or.inr rfl)
            rw [hgetO q hq9 hqa hqb, filter_length_zero_of_forall_false _ _ (fun i _ =>
              refsInpB_false (rewire_gate_ne_inp (p := wa) (q := V1) e1 i)
                (rewire_gate_ne_inp (p := wa) (q := V1) e2 i)), isSum_rewire, hf]
            rfl
        | xorLike s =>
            obtain ⟨a, b, ha5, hb5, hab, el, er⟩ :=
              two_edges h hX ha honly (show q < D.length by omega) hf hqa hqb
            rw [hsame q hq9 hqa hqb s hf, hf]
            simp only [refsInpB_inp el er, count_two a b hab 5, ite_eq_left ha5, ite_eq_left hb5]
            rfl
  have hone : ∃ i, i < 5 ∧ inpOutDeg D2 i = 1 := by
    apply Classical.byContradiction
    intro hno
    have h2 : ∀ i ∈ List.range 5, inpOutDeg D2 i = 2 := by
      intro i hi
      have hi' := List.mem_range.mp hi
      have := hdeg i hi'
      have : inpOutDeg D2 i ≠ 1 := fun e => hno ⟨i, hi', e⟩
      omega
    have h10 := sum_map_eq_const_mul_length (List.range 5) (fun i => inpOutDeg D2 i) 2 h2
    have hs := deg_sum_but (show wb < D2.length by omega) hterm2
    rw [h10, hX2] at hs
    simp at hs
  obtain ⟨v0, v1, v2, v3, v4, q0, q1, q2, q3, hvnd, hv0, hv1, hv2, hv3, hv4, hqnd,
    hR0, hR1, hR2, hR3⟩ := path_of hdeg hone hrr hcl
  -- the edge `e` at `wa` lies on the path
  have hqwb : ∀ q a b, Reads D2 q a b → q ≠ wb := by
    intro q a b hR e
    obtain ⟨_, _, hr⟩ := hR
    rw [e, hgetW, anchorGate_lhs] at hr
    rcases hr with ⟨hl, _⟩ | ⟨hl, _⟩ <;> cases hl
  have hwaq : wa = q0 ∨ wa = q1 ∨ wa = q2 ∨ wa = q3 := by
    apply Classical.byContradiction
    intro hno
    simp only [not_or] at hno
    obtain ⟨n0, n1, n2, n3⟩ := hno
    have hnd6 : ([wa, wb, q0, q1, q2, q3] : List Nat).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hqnd⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨by omega, n0, n1, n2, n3⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => hqwb q0 v0 v1 hR0 e.symm, fun e => hqwb q1 v1 v2 hR1 e.symm,
          fun e => hqwb q2 v2 v3 hR2 e.symm, fun e => hqwb q3 v3 v4 hR3 e.symm⟩
    have hmemR : ∀ q a b, Reads D2 q a b → q ∈ L4R9ListCore.xorPositions D2 := by
      intro q a b hR
      obtain ⟨hql, ⟨s, hs⟩, _⟩ := hR
      exact L4R9ListCore.mem_xorPositions D2 hql hs
    have hsub : ∀ a, a ∈ ([wa, wb, q0, q1, q2, q3] : List Nat) →
        a ∈ L4R9ListCore.xorPositions D2 := by
      intro a ha'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmemR _ _ _ hRe
      · exact L4R9ListCore.mem_xorPositions D2 (show a < D2.length by omega)
          (a := sb') (by rw [hgetW, anchorGate_fn])
      · exact hmemR _ _ _ hR0
      · exact hmemR _ _ _ hR1
      · exact hmemR _ _ _ hR2
      · exact hmemR _ _ _ hR3
    have := L4R9ListCore.nodup_subset_length_le _ _ hnd6 hsub
    rw [L4R9ListCore.xorPositions_length, hX2] at this
    simp at this
  -- F3′ makes `wb` the output, which it is not
  have hlast := f3prime hcrit2 hX2 hvnd hv0 hv1 hv2 hv3 hv4 hqnd hR0 hR1 hR2 hR3
    (show wb < D2.length by omega) (sW := sb') (by rw [hgetW, anchorGate_fn]) hwaq
    (Or.inl (by rw [hgetW, anchorGate_lhs]))
    (fun i hr => by
      unfold Rd at hr
      rw [hgetW, anchorGate_lhs, anchorGate_rhs] at hr
      rcases hr with e | e <;> cases e)
  exact anchor_not_last h hX hb ha (by omega) (by rw [hlen2] at hlast; rw [hD9]; exact hlast)

theorem two_anchors_false {D : Circuit} (h : CritAt 4 1 D) (hX : Xcount D = 5) {wa wb : Nat}
    (hab : wa ≠ wb) (ha : Anchor D wa) (hb : Anchor D wb)
    (honly : ∀ k, Anchor D k → k = wa ∨ k = wb) : False := by
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · exact two_anchors_lt h hX hlt ha hb honly
  · exact two_anchors_lt h hX hlt hb ha (fun k hk => (honly k hk).symm)

/-- **Anchors (items 3–4).** In a nine-gate `MOD₃^{5,1}` with five XOR gates, an anchor comes with
at least two more. -/
theorem three_anchors {D : Circuit} (h : CritAt 4 1 D) (hX : Xcount D = 5) {w : Nat}
    (hw : Anchor D w) : ∃ w1 w2, Anchor D w1 ∧ Anchor D w2 ∧ [w, w1, w2].Nodup := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨w1, hw1, h1⟩ : ∃ w1, Anchor D w1 ∧ w1 ≠ w := by
    apply Classical.byContradiction
    intro hn
    exact one_anchor_false h hw (fun k hk => Classical.byContradiction (fun hkw => hn ⟨k, hk, hkw⟩))
  apply two_anchors_false h hX (Ne.symm h1) hw hw1
  intro k hk
  apply Classical.byContradiction
  intro hk'
  simp only [not_or] at hk'
  refine hno ⟨w1, k, hw1, hk, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
    List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨Ne.symm h1, Ne.symm hk'.1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Ne.symm hk'.2

end KnuthAnchor
