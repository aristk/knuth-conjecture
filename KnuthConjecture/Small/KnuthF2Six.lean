import KnuthConjecture.Small.KnuthF2Semantics

set_option autoImplicit false
namespace KnuthF2Six
open KnuthMenu KnuthMenuLemmas KnuthShift KnuthCritGeneral KnuthCrit5 KnuthDeg4 KnuthF2
open L4GraphReducedMinimal L4ActualGraphCounts
variable {D : Circuit}

private theorem and_cover_two (hA : Acount D ≤ 2) (hlen : 2 ≤ D.length) :
    ∃ b1 b2, b1 < b2 ∧ b2 < D.length ∧ ∀ p, p < D.length → ∀ α β γ : Bool,
      (D.getD p GATE_DEFAULT).fn = .andLike α β γ → p = b1 ∨ p = b2 := by
  have hl : (KnuthCritical.andPositions D).length ≤ 2 := by
    rw [KnuthCritical.andPositions_length]
    exact hA
  have hsorted : (KnuthCritical.andPositions D).Pairwise (· < ·) :=
    List.Pairwise.sublist List.filter_sublist (List.pairwise_lt_range)
  have hlt : ∀ k ∈ KnuthCritical.andPositions D, k < D.length := fun k hk =>
    List.mem_range.mp (List.mem_filter.mp hk).1
  have hmem : ∀ p, p < D.length → ∀ α β γ : Bool,
      (D.getD p GATE_DEFAULT).fn = .andLike α β γ → p ∈ KnuthCritical.andPositions D :=
    fun p hp α β γ hf => KnuthCritical.mem_andPositions hp hf
  generalize KnuthCritical.andPositions D = L at hl hsorted hlt hmem
  rcases L with _ | ⟨u, _ | ⟨w, _ | ⟨z, rest⟩⟩⟩
  · refine ⟨0, 1, by omega, by omega, fun p hp α β γ hf => ?_⟩
    have := hmem p hp α β γ hf
    simp at this
  · have hu : u < D.length := hlt u (by simp)
    by_cases hu0 : u = 0
    · refine ⟨0, 1, by omega, by omega, fun p hp α β γ hf => Or.inl ?_⟩
      have := hmem p hp α β γ hf
      simp at this
      omega
    · refine ⟨0, u, by omega, hu, fun p hp α β γ hf => Or.inr ?_⟩
      have := hmem p hp α β γ hf
      simpa using this
  · have huw : u < w := List.rel_of_pairwise_cons hsorted (by simp)
    refine ⟨u, w, huw, hlt w (by simp), fun p hp α β γ hf => ?_⟩
    have := hmem p hp α β γ hf
    simpa using this
  · simp only [List.length_cons] at hl
    omega

/-- **`A ≥ 3`.** With at most two AND gates every gate has degree at most three
(`three_and_deg`, the third gate being an out-of-range constant), while the fourth
derivative of `MOD₃^{5,1}` along `e₀ ⊕ e₁, e₀ ⊕ e₂, e₃, e₄` is 1 (`mod_deriv4`). -/
theorem X_le_six (h : CritAt 4 1 D) : Xcount D ≤ 6 := by
  have hD9 : D.length = 9 := by have := h.length_eq; omega
  have hsum := Xcount_Acount_length D
  apply Classical.byContradiction
  intro hlt
  obtain ⟨b1, b2, h12, hb2, hcov⟩ := and_cover_two (D := D) (by omega) (by omega)
  have hdeg := three_and_deg (V := fun _ => True) (H := fun _ => True)
    (fun _ _ _ _ => trivial) h.minimal.wf h12 hb2 (aj := D.length)
    (fun p hp α β γ hf => Or.inr (hcov p hp α β γ hf)) (γj := false)
    (fun x _ => by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [runCircuitAux_length]; omega)]
      rfl)
    (D.length - 1) (by omega)
  have hout : (fun x => (runCircuitAux x [] D).getD (D.length - 1) false) = MOD 3 1 5 := by
    funext x
    rw [← output_eq_getD_last D x h.pos]
    exact computes5 h x
  rw [hout] at hdeg
  have hzero := deriv4_eq_false hdeg (x := fun _ => false) trivial
    (v1 := fun i => xor (decide (i = 0)) (decide (i = 1)))
    (v2 := fun i => xor (decide (i = 0)) (decide (i = 2)))
    (v3 := fun i => decide (i = 3)) (v4 := fun i => decide (i = 4))
    trivial trivial trivial trivial
  rw [mod_deriv4 (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (by simp) (by omega)
    (by omega) (by omega) (by omega) (by omega) (fun _ => false) rfl rfl rfl rfl] at hzero
  cases hzero

/-- **Two hidden gates (`X ≤ 6`).** If two XOR gates feed no AND gate, every other XOR gate
has an even linear part: the other at most four masks control every AND port. -/
theorem hidden_even6 (h : CritAt 4 1 D) (hX : Xcount D ≤ 6) {u1 u2 : Nat}
    (hu1 : u1 < D.length) (hu2 : u2 < D.length) (hu12 : u1 ≠ u2) {s1 s2 : Bool}
    (hf1 : (D.getD u1 GATE_DEFAULT).fn = .xorLike s1)
    (hf2 : (D.getD u2 GATE_DEFAULT).fn = .xorLike s2)
    (hh1 : ¬ KnuthCritical.AndRead D u1) (hh2 : ¬ KnuthCritical.AndRead D u2)
    {k : Nat} (hk : k < D.length) (hk1 : k ≠ u1) (hk2 : k ≠ u2) {s : Bool}
    (hfk : (D.getD k GATE_DEFAULT).fn = .xorLike s) :
    dot 5 ((runMask [] D).getD k (fun _ => false)) ones5 = false := by
  have hm1 := L4R9ListCore.mem_xorPositions D hu1 hf1
  have hm2 : u2 ∈ (L4R9ListCore.xorPositions D).erase u1 :=
    (List.mem_erase_of_ne (Ne.symm hu12)).mpr (L4R9ListCore.mem_xorPositions D hu2 hf2)
  exact KnuthCrit5.ones h ((((L4R9ListCore.xorPositions D).erase u1).erase u2).map
      (fun j => (runMask [] D).getD j (fun _ => false)))
    (by
      rw [List.length_map, List.length_erase_of_mem hm2, List.length_erase_of_mem hm1,
        L4R9ListCore.xorPositions_length]
      omega)
    (fun v _ horth j hj ⟨sj, hfj⟩ hread => by
      have hj1 : j ≠ u1 := fun e => hh1 (e ▸ hread)
      have hj2 : j ≠ u2 := fun e => hh2 (e ▸ hread)
      exact horth _ (List.mem_map_of_mem ((List.mem_erase_of_ne hj2).mpr
        ((List.mem_erase_of_ne hj1).mpr (L4R9ListCore.mem_xorPositions D hj hfj)))))
    _ (List.mem_map_of_mem ((List.mem_erase_of_ne hk2).mpr
      ((List.mem_erase_of_ne hk1).mpr (L4R9ListCore.mem_xorPositions D hk hfk))))

/-- **Mask collision.** An XOR gate outside two hidden gates whose mask vanishes below `5`,
or agrees there with the mask of a third XOR gate, leaves three forms controlling every AND
port. -/
theorem collision_false (h : CritAt 4 1 D) (hX : Xcount D ≤ 6) {u1 u2 : Nat}
    (hu1 : u1 < D.length) (hu2 : u2 < D.length) (hu12 : u1 ≠ u2) {s1 s2 : Bool}
    (hf1 : (D.getD u1 GATE_DEFAULT).fn = .xorLike s1)
    (hf2 : (D.getD u2 GATE_DEFAULT).fn = .xorLike s2)
    (hh1 : ¬ KnuthCritical.AndRead D u1) (hh2 : ¬ KnuthCritical.AndRead D u2)
    {k : Nat} (hk : k < D.length) (hk1 : k ≠ u1) (hk2 : k ≠ u2) {s : Bool}
    (hfk : (D.getD k GATE_DEFAULT).fn = .xorLike s)
    (hcol : (∀ i, i < 5 → (runMask [] D).getD k (fun _ => false) i = false) ∨
      ∃ g, g < D.length ∧ g ≠ u1 ∧ g ≠ u2 ∧ g ≠ k ∧
        (∃ sg, (D.getD g GATE_DEFAULT).fn = .xorLike sg) ∧
        ∀ i, i < 5 → (runMask [] D).getD k (fun _ => false) i =
          (runMask [] D).getD g (fun _ => false) i) : False := by
  have hm1 := L4R9ListCore.mem_xorPositions D hu1 hf1
  have hm2 : u2 ∈ (L4R9ListCore.xorPositions D).erase u1 :=
    (List.mem_erase_of_ne (Ne.symm hu12)).mpr (L4R9ListCore.mem_xorPositions D hu2 hf2)
  have hmk : k ∈ ((L4R9ListCore.xorPositions D).erase u1).erase u2 :=
    (List.mem_erase_of_ne hk2).mpr ((List.mem_erase_of_ne hk1).mpr
      (L4R9ListCore.mem_xorPositions D hk hfk))
  have hin : ∀ j, j < D.length → (∃ sj, (D.getD j GATE_DEFAULT).fn = .xorLike sj) →
      j ≠ u1 → j ≠ u2 → j ≠ k →
      j ∈ (((L4R9ListCore.xorPositions D).erase u1).erase u2).erase k := by
    intro j hj ⟨sj, hfj⟩ hj1 hj2 hjk
    exact (List.mem_erase_of_ne hjk).mpr ((List.mem_erase_of_ne hj2).mpr
      ((List.mem_erase_of_ne hj1).mpr (L4R9ListCore.mem_xorPositions D hj hfj)))
  apply KnuthCrit5.rank h ((((((L4R9ListCore.xorPositions D).erase u1).erase u2).erase k)).map
    (fun j => (runMask [] D).getD j (fun _ => false)))
    (by
      rw [List.length_map, List.length_erase_of_mem hmk, List.length_erase_of_mem hm2,
        List.length_erase_of_mem hm1, L4R9ListCore.xorPositions_length]
      omega)
  intro v _ horth j hj hx hread
  have hj1 : j ≠ u1 := fun e => hh1 (e ▸ hread)
  have hj2 : j ≠ u2 := fun e => hh2 (e ▸ hread)
  by_cases hjk : j = k
  · rw [hjk]
    rcases hcol with hzero | ⟨g, hg, hg1, hg2, hgk, hxg, hagree⟩
    · exact dot_zero_coeff _ v 5 hzero
    · rw [KnuthF2.dot_comm, dot_congr v _ _ 5 hagree, KnuthF2.dot_comm]
      exact horth _ (List.mem_map_of_mem (hin g hg hxg hg1 hg2 hgk))
  · exact horth _ (List.mem_map_of_mem (hin j hj hx hj1 hj2 hjk))

/-- An XOR gate reading an AND gate has the linear part of its other operand. -/
theorem mask_eq_of_and_operand (hwf : WFFrom 0 D) {k g : Nat} (hk : k < D.length) {s : Bool}
    (hfk : (D.getD k GATE_DEFAULT).fn = .xorLike s) (hg : g < D.length) {α β γ : Bool}
    (hfg : (D.getD g GATE_DEFAULT).fn = .andLike α β γ) {w : Wire}
    (hread : ((D.getD k GATE_DEFAULT).lhs = .gate g ∧ (D.getD k GATE_DEFAULT).rhs = w) ∨
      ((D.getD k GATE_DEFAULT).lhs = w ∧ (D.getD k GATE_DEFAULT).rhs = .gate g)) :
    (runMask [] D).getD k (fun _ => false) = wireMask (runMask [] D) w := by
  have hz : wireMask (runMask [] D) (.gate g) = fun _ => false :=
    runMask_getD_and D [] g α β γ hfg hg
  rw [runMask_getD_gate D [] hwf k hk, List.nil_append]
  unfold gateMask
  rw [hfk]
  funext i
  rcases hread with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [hl, hr, hz]
    simp [fnMask]
  · rw [hl, hr, hz]
    simp [fnMask]

/-- **An AND reader outside the hidden pair.** If an XOR gate `k` other than two hidden gates
reads an AND gate, its other operand is one of the hidden gates: an input would make the mask
of `k` odd, and an AND gate or another XOR gate would give a mask collision. -/
theorem and_reader_operand (h : CritAt 4 1 D) (hX : Xcount D ≤ 6) {u1 u2 : Nat}
    (hu1 : u1 < D.length) (hu2 : u2 < D.length) (hu12 : u1 ≠ u2) {s1 s2 : Bool}
    (hf1 : (D.getD u1 GATE_DEFAULT).fn = .xorLike s1)
    (hf2 : (D.getD u2 GATE_DEFAULT).fn = .xorLike s2)
    (hh1 : ¬ KnuthCritical.AndRead D u1) (hh2 : ¬ KnuthCritical.AndRead D u2)
    {k : Nat} (hk : k < D.length) (hk1 : k ≠ u1) (hk2 : k ≠ u2) {s : Bool}
    (hfk : (D.getD k GATE_DEFAULT).fn = .xorLike s) {g : Nat} (hg : g < D.length)
    {α β γ : Bool} (hfg : (D.getD g GATE_DEFAULT).fn = .andLike α β γ) {w : Wire}
    (hread : ((D.getD k GATE_DEFAULT).lhs = .gate g ∧ (D.getD k GATE_DEFAULT).rhs = w) ∨
      ((D.getD k GATE_DEFAULT).lhs = w ∧ (D.getD k GATE_DEFAULT).rhs = .gate g)) :
    w = .gate u1 ∨ w = .gate u2 := by
  have hwf := h.minimal.wf
  have hM := mask_eq_of_and_operand hwf hk hfk hg hfg hread
  have hev := hidden_even6 h hX hu1 hu2 hu12 hf1 hf2 hh1 hh2 hk hk1 hk2 hfk
  have hw : (D.getD k GATE_DEFAULT).lhs = w ∨ (D.getD k GATE_DEFAULT).rhs = w := by
    rcases hread with ⟨_, hr⟩ | ⟨hl, _⟩
    · exact Or.inr hr
    · exact Or.inl hl
  have hcol := collision_false h hX hu1 hu2 hu12 hf1 hf2 hh1 hh2 hk hk1 hk2 hfk
  cases w with
  | inp i =>
      have hin := no_extra_input_operand_of_lengthMinimal h.minimal h.profile hk
      rw [← getD_eq_get_of_lt D k hk GATE_DEFAULT] at hin
      have hi : i < 5 := by
        rcases hw with e | e
        · exact hin.1 i e
        · exact hin.2 i e
      rw [hM, dot_inp_ones5 hi] at hev
      cases hev
  | const b =>
      have hnc := no_const_operand_of_lengthMinimal h.minimal h.profile hk
      rw [← getD_eq_get_of_lt D k hk GATE_DEFAULT] at hnc
      exact absurd (hw.imp (fun e => ⟨b, e⟩) (fun e => ⟨b, e⟩)) hnc
  | gate g2 =>
      have hg2k : g2 < k := by
        have hok := refOk hwf hk
        rcases hw with e | e
        · have := hok.1
          rw [e] at this
          exact this
        · have := hok.2
          rw [e] at this
          exact this
      cases hfg2 : (D.getD g2 GATE_DEFAULT).fn with
      | andLike a b c =>
          exfalso
          apply hcol (Or.inl fun i _ => ?_)
          rw [hM]
          show (runMask [] D).getD g2 (fun _ => false) i = false
          rw [runMask_getD_and D [] g2 a b c hfg2 (by omega)]
      | xorLike sg2 =>
          by_cases h1 : g2 = u1
          · exact Or.inl (by rw [h1])
          · by_cases h2 : g2 = u2
            · exact Or.inr (by rw [h2])
            · exfalso
              apply hcol (Or.inr ⟨g2, by omega, h1, h2, by omega, ⟨sg2, hfg2⟩, fun i _ => ?_⟩)
              rw [hM]
              rfl

private theorem xor_rearrange (d1 z1 d2 z2 s : Bool) :
    xor (xor (xor d1 z1) (xor d2 z2)) s = xor (xor d1 d2) (xor (xor z1 z2) s) := by
  cases d1 <;> cases z1 <;> cases d2 <;> cases z2 <;> cases s <;> rfl

/-- If every XOR gate reads only inputs below `5` and XOR gates, every XOR gate is affine:
its value is its linear part at `x` plus its value at `0`. -/
theorem xor_affine (hwf : WFFrom 0 D)
    (hops : ∀ k, k < D.length → ∀ s, (D.getD k GATE_DEFAULT).fn = .xorLike s →
      ∀ w, ((D.getD k GATE_DEFAULT).lhs = w ∨ (D.getD k GATE_DEFAULT).rhs = w) →
        (∃ i, i < 5 ∧ w = .inp i) ∨
          (∃ g sg, w = .gate g ∧ (D.getD g GATE_DEFAULT).fn = .xorLike sg)) :
    ∀ k, k < D.length → ∀ s, (D.getD k GATE_DEFAULT).fn = .xorLike s → ∀ x,
      (runCircuitAux x [] D).getD k false =
        xor (dot 5 ((runMask [] D).getD k (fun _ => false)) x)
          ((runCircuitAux (fun _ => false) [] D).getD k false) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk s hfk x
    have hw : ∀ w, ((D.getD k GATE_DEFAULT).lhs = w ∨ (D.getD k GATE_DEFAULT).rhs = w) →
        getWire x (runCircuitAux x [] D) w =
          xor (dot 5 (wireMask (runMask [] D) w) x)
            (getWire (fun _ => false) (runCircuitAux (fun _ => false) [] D) w) := by
      intro w hwk
      rcases hops k hk s hfk w hwk with ⟨i, hi, rfl⟩ | ⟨g, sg, rfl, hfg⟩
      · show x i = xor (dot 5 (fun j => decide (j = i)) x) false
        rw [dot_single_lt i x 5 hi, Bool.xor_false]
      · have hgk : g < k := by
          have hok := refOk hwf hk
          rcases hwk with e | e
          · have := hok.1
            rw [e] at this
            exact this
          · have := hok.2
            rw [e] at this
            exact this
        exact ih g hgk (by omega) sg hfg x
    rw [val_gate hwf hk x, val_gate hwf hk (fun _ => false),
      runMask_getD_gate D [] hwf k hk, List.nil_append]
    unfold gateMask
    rw [hfk]
    simp only [evalGate, fnMask]
    rw [dot_xor, hw _ (Or.inl rfl), hw _ (Or.inr rfl)]
    exact xor_rearrange _ _ _ _ _

/-- An operand of the output that is an affine XOR gate with an even linear part would make
`MOD₃^{5,1}` constant on a coset of that part, or the gate itself constant. -/
theorem xor_operand_false (h : CritAt 4 1 D) {k : Nat} (hk : k < D.length)
    (haff : ∀ x, (runCircuitAux x [] D).getD k false =
      xor (dot 5 ((runMask [] D).getD k (fun _ => false)) x)
        ((runCircuitAux (fun _ => false) [] D).getD k false))
    (hev : dot 5 ((runMask [] D).getD k (fun _ => false)) ones5 = false)
    {b c : Bool} (hblock : ∀ x, (runCircuitAux x [] D).getD k false = b → MOD 3 1 5 x = c) :
    False := by
  by_cases hnz : ∃ i, i < 5 ∧ (runMask [] D).getD k (fun _ => false) i = true
  · apply even_coset_nonconstant _ hev hnz
      (xor b ((runCircuitAux (fun _ => false) [] D).getD k false)) c
    intro x hx
    apply hblock x
    rw [haff x, hx]
    cases b <;> cases (runCircuitAux (fun _ => false) [] D).getD k false <;> rfl
  · apply no_DegenAllX_of_lengthMinimal h.minimal h.profile hk
    left
    refine ⟨(runCircuitAux (fun _ => false) [] D).getD k false, fun x => ?_⟩
    rw [haff x, dot_zero_coeff _ x 5 (fun j hj => ?_)]
    · exact Bool.false_xor _
    · cases hM : (runMask [] D).getD k (fun _ => false) j
      · rfl
      · exact absurd ⟨j, hj, hM⟩ hnz

/-- **Two AND operands.** The output reads the AND gates `P₁ < P₂`, the only other AND gates.
If `P₂` reads `P₁`, the XOR operands give three forms controlling every port; otherwise the
circuit is the balanced form on four independent masks. -/
theorem two_ands_false (h : CritAt 4 1 D)
    (haff : ∀ k, k < D.length → ∀ s, (D.getD k GATE_DEFAULT).fn = .xorLike s → ∀ x,
      (runCircuitAux x [] D).getD k false =
        xor (dot 5 ((runMask [] D).getD k (fun _ => false)) x)
          ((runCircuitAux (fun _ => false) [] D).getD k false))
    {o p1 p2 : Nat} (ho : o < D.length) (h12 : p1 < p2) (h2o : p2 < o)
    {α1 β1 γ1 α2 β2 γ2 : Bool}
    (hf1 : (D.getD p1 GATE_DEFAULT).fn = .andLike α1 β1 γ1)
    (hf2 : (D.getD p2 GATE_DEFAULT).fn = .andLike α2 β2 γ2)
    (hall : ∀ p, p < D.length → ∀ a b c : Bool, (D.getD p GATE_DEFAULT).fn = .andLike a b c →
      p = o ∨ p = p1 ∨ p = p2)
    (hoRead : ∀ k, ((D.getD o GATE_DEFAULT).lhs = .gate k ∨
      (D.getD o GATE_DEFAULT).rhs = .gate k) → k = p1 ∨ k = p2)
    {α β γ : Bool}
    (hval : ∀ x, MOD 3 1 5 x = xor ((xor ((runCircuitAux x [] D).getD p1 false) α) &&
        (xor ((runCircuitAux x [] D).getD p2 false) β)) γ) : False := by
  have hwf := h.minimal.wf
  have hp1 : p1 < D.length := by omega
  have hp2 : p2 < D.length := by omega
  obtain ⟨g1, hl1, hg1⟩ := h.and_operand hp1 hf1 (Or.inl rfl)
  obtain ⟨g2, hr1, hg2⟩ := h.and_operand hp1 hf1 (Or.inr rfl)
  obtain ⟨g3, hl2, hg3⟩ := h.and_operand hp2 hf2 (Or.inl rfl)
  obtain ⟨g4, hr2, hg4⟩ := h.and_operand hp2 hf2 (Or.inr rfl)
  have hxor_or_p1 : ∀ g, g < p2 → g = p1 ∨ ∃ sg, (D.getD g GATE_DEFAULT).fn = .xorLike sg := by
    intro g hg
    cases hfg : (D.getD g GATE_DEFAULT).fn with
    | xorLike sg => exact Or.inr ⟨sg, rfl⟩
    | andLike a b c =>
        left
        rcases hall g (by omega) a b c hfg with e | e | e <;> omega
  obtain ⟨s1, hfg1⟩ : ∃ sg, (D.getD g1 GATE_DEFAULT).fn = .xorLike sg := by
    rcases hxor_or_p1 g1 (by omega) with e | e
    · omega
    · exact e
  obtain ⟨s2, hfg2⟩ : ∃ sg, (D.getD g2 GATE_DEFAULT).fn = .xorLike sg := by
    rcases hxor_or_p1 g2 (by omega) with e | e
    · omega
    · exact e
  -- every AND-read XOR gate is an operand of `P₁` or `P₂`
  have hreaders : ∀ k, k < D.length → (∃ s, (D.getD k GATE_DEFAULT).fn = .xorLike s) →
      KnuthCritical.AndRead D k → k = g1 ∨ k = g2 ∨ k = g3 ∨ k = g4 := by
    intro k _ hx hread
    obtain ⟨s, hfk⟩ := hx
    obtain ⟨t, ht, a, b, c, hft, hrd⟩ := hread
    rcases hall t ht a b c hft with e | e | e
    · rw [e] at hrd
      rcases hoRead k hrd with e' | e'
      · rw [e', hf1] at hfk
        cases hfk
      · rw [e', hf2] at hfk
        cases hfk
    · rw [e] at hrd
      rcases hrd with e' | e'
      · rw [hl1] at e'
        exact Or.inl (Wire.gate.inj e').symm
      · rw [hr1] at e'
        exact Or.inr (Or.inl (Wire.gate.inj e').symm)
    · rw [e] at hrd
      rcases hrd with e' | e'
      · rw [hl2] at e'
        exact Or.inr (Or.inr (Or.inl (Wire.gate.inj e').symm))
      · rw [hr2] at e'
        exact Or.inr (Or.inr (Or.inr (Wire.gate.inj e').symm))
  have hnd2 := no_duplicate_operand_of_lengthMinimal h.minimal h.profile hp2
  rw [← getD_eq_get_of_lt D p2 hp2 GATE_DEFAULT, hl2, hr2] at hnd2
  rcases hxor_or_p1 g3 hg3 with h3 | ⟨s3, hfg3⟩
  · -- `P₂ = P₁ · W`: three forms
    apply KnuthCrit5.rank h [(runMask [] D).getD g1 (fun _ => false),
      (runMask [] D).getD g2 (fun _ => false), (runMask [] D).getD g4 (fun _ => false)]
      (by simp)
    intro v _ horth k hk hx hread
    rcases hreaders k hk hx hread with e | e | e | e
    · rw [e]
      exact horth _ (by simp)
    · rw [e]
      exact horth _ (by simp)
    · exfalso
      obtain ⟨s, hfk⟩ := hx
      rw [e, h3, hf1] at hfk
      cases hfk
    · rw [e]
      exact horth _ (by simp)
  · rcases hxor_or_p1 g4 hg4 with h4 | ⟨s4, hfg4⟩
    · -- `P₂ = W · P₁`: three forms
      apply KnuthCrit5.rank h [(runMask [] D).getD g1 (fun _ => false),
        (runMask [] D).getD g2 (fun _ => false), (runMask [] D).getD g3 (fun _ => false)]
        (by simp)
      intro v _ horth k hk hx hread
      rcases hreaders k hk hx hread with e | e | e | e
      · rw [e]
        exact horth _ (by simp)
      · rw [e]
        exact horth _ (by simp)
      · rw [e]
        exact horth _ (by simp)
      · exfalso
        obtain ⟨s, hfk⟩ := hx
        rw [e, h4, hf1] at hfk
        cases hfk
    · -- the balanced form
      have hind : Independent4 ((runMask [] D).getD g1 (fun _ => false))
          ((runMask [] D).getD g2 (fun _ => false)) ((runMask [] D).getD g3 (fun _ => false))
          ((runMask [] D).getD g4 (fun _ => false)) :=
        four_port_masks_independent h _ _ _ _ (fun k hk hx hread => by
          rcases hreaders k hk hx hread with e | e | e | e
          · exact Or.inl (by rw [e])
          · exact Or.inr (Or.inl (by rw [e]))
          · exact Or.inr (Or.inr (Or.inl (by rw [e])))
          · exact Or.inr (Or.inr (Or.inr (by rw [e]))))
      apply balanced_false _ _ _ _ hind
        (xor ((runCircuitAux (fun _ => false) [] D).getD g1 false) α1)
        (xor ((runCircuitAux (fun _ => false) [] D).getD g2 false) β1)
        (xor ((runCircuitAux (fun _ => false) [] D).getD g3 false) α2)
        (xor ((runCircuitAux (fun _ => false) [] D).getD g4 false) β2)
        (xor γ1 α) (xor γ2 β) γ
      intro x
      rw [hval x, val_gate hwf hp1 x, val_gate hwf hp2 x, hf1, hf2, hl1, hr1, hl2, hr2]
      simp only [evalGate, getWire]
      rw [haff g1 (by omega) s1 hfg1 x, haff g2 (by omega) s2 hfg2 x,
        haff g3 (by omega) s3 hfg3 x, haff g4 (by omega) s4 hfg4 x]
      simp only [aff, Bool.xor_assoc]

/-- **Core of F2 at `X = 6`.** With three AND gates, no XOR gate reading an AND gate and
even masks on all AND ports, a nine-gate circuit cannot compute `MOD₃^{5,1}`. -/
theorem affine_ports_false (h : CritAt 4 1 D) (hX : Xcount D = 6)
    (hnoand : ∀ k, k < D.length → ∀ s, (D.getD k GATE_DEFAULT).fn = .xorLike s →
      ∀ g, ((D.getD k GATE_DEFAULT).lhs = .gate g ∨ (D.getD k GATE_DEFAULT).rhs = .gate g) →
        ∀ α β γ : Bool, (D.getD g GATE_DEFAULT).fn ≠ .andLike α β γ)
    (heven : ∀ k, k < D.length → ∀ s, (D.getD k GATE_DEFAULT).fn = .xorLike s →
      KnuthCritical.AndRead D k →
        dot 5 ((runMask [] D).getD k (fun _ => false)) ones5 = false) : False := by
  have hwf := h.minimal.wf
  have hD9 : D.length = 9 := by have := h.length_eq; omega
  have hA : Acount D = 3 := by have := Xcount_Acount_length D; omega
  have hops : ∀ k, k < D.length → ∀ s, (D.getD k GATE_DEFAULT).fn = .xorLike s →
      ∀ w, ((D.getD k GATE_DEFAULT).lhs = w ∨ (D.getD k GATE_DEFAULT).rhs = w) →
        (∃ i, i < 5 ∧ w = .inp i) ∨
          (∃ g sg, w = .gate g ∧ (D.getD g GATE_DEFAULT).fn = .xorLike sg) := by
    intro k hk s hfk w hw
    cases w with
    | inp i =>
        have hin := no_extra_input_operand_of_lengthMinimal h.minimal h.profile hk
        rw [← getD_eq_get_of_lt D k hk GATE_DEFAULT] at hin
        left
        refine ⟨i, ?_, rfl⟩
        rcases hw with e | e
        · exact hin.1 i e
        · exact hin.2 i e
    | const b =>
        have hnc := no_const_operand_of_lengthMinimal h.minimal h.profile hk
        rw [← getD_eq_get_of_lt D k hk GATE_DEFAULT] at hnc
        exact absurd (hw.imp (fun e => ⟨b, e⟩) (fun e => ⟨b, e⟩)) hnc
    | gate g =>
        right
        cases hfg : (D.getD g GATE_DEFAULT).fn with
        | xorLike sg => exact ⟨g, sg, rfl, hfg⟩
        | andLike a b c => exact absurd hfg (hnoand k hk s hfk g hw a b c)
  have haff := xor_affine hwf hops
  have ho : D.length - 1 < D.length := by omega
  have hout : ∀ x, MOD 3 1 5 x = (runCircuitAux x [] D).getD (D.length - 1) false := by
    intro x
    rw [← output_eq_getD_last D x h.pos]
    exact (computes5 h x).symm
  cases hfo : (D.getD (D.length - 1) GATE_DEFAULT).fn with
  | xorLike so =>
      apply affine_false ((runMask [] D).getD (D.length - 1) (fun _ => false))
        ((runCircuitAux (fun _ => false) [] D).getD (D.length - 1) false)
      intro x
      rw [hout x, haff _ ho so hfo x]
      rfl
  | andLike α β γ =>
      obtain ⟨k1, hl1, hk1⟩ := h.and_operand ho hfo (Or.inl rfl)
      obtain ⟨k2, hr2, hk2⟩ := h.and_operand ho hfo (Or.inr rfl)
      have hk1D : k1 < D.length := by omega
      have hk2D : k2 < D.length := by omega
      have hval : ∀ x, MOD 3 1 5 x = xor ((xor ((runCircuitAux x [] D).getD k1 false) α) &&
          (xor ((runCircuitAux x [] D).getD k2 false) β)) γ := by
        intro x
        rw [hout x, val_gate hwf ho x, hfo, hl1, hr2]
        rfl
      have hread1 : KnuthCritical.AndRead D k1 := ⟨D.length - 1, ho, α, β, γ, hfo, Or.inl hl1⟩
      have hread2 : KnuthCritical.AndRead D k2 := ⟨D.length - 1, ho, α, β, γ, hfo, Or.inr hr2⟩
      obtain ⟨α1, β1, γ1, hf1⟩ : ∃ a b c, (D.getD k1 GATE_DEFAULT).fn = .andLike a b c := by
        cases hf : (D.getD k1 GATE_DEFAULT).fn with
        | andLike a b c => exact ⟨a, b, c, rfl⟩
        | xorLike s1 =>
            exfalso
            apply xor_operand_false h hk1D (haff k1 hk1D s1 hf)
              (heven k1 hk1D s1 hf hread1) (b := α) (c := γ)
            intro x hx
            rw [hval x, hx]
            simp
      obtain ⟨α2, β2, γ2, hf2⟩ : ∃ a b c, (D.getD k2 GATE_DEFAULT).fn = .andLike a b c := by
        cases hf : (D.getD k2 GATE_DEFAULT).fn with
        | andLike a b c => exact ⟨a, b, c, rfl⟩
        | xorLike s2 =>
            exfalso
            apply xor_operand_false h hk2D (haff k2 hk2D s2 hf)
              (heven k2 hk2D s2 hf hread2) (b := β) (c := γ)
            intro x hx
            rw [hval x, hx]
            simp
      have hk12 : k1 ≠ k2 := by
        intro e
        have hnd := no_duplicate_operand_of_lengthMinimal h.minimal h.profile ho
        rw [← getD_eq_get_of_lt D _ ho GATE_DEFAULT, hl1, hr2, e] at hnd
        exact hnd rfl
      obtain ⟨b1, b2, _, _, hall3⟩ := three_ands hA ho hfo
      have hc1 := hall3 k1 hk1D α1 β1 γ1 hf1
      have hc2 := hall3 k2 hk2D α2 β2 γ2 hf2
      have hall : ∀ p, p < D.length → ∀ a b c : Bool,
          (D.getD p GATE_DEFAULT).fn = .andLike a b c →
          p = D.length - 1 ∨ p = k1 ∨ p = k2 := by
        intro p hp a b c hf
        rcases hall3 p hp a b c hf with e | e | e
        · exact Or.inl e
        · omega
        · omega
      have hoRead : ∀ k, ((D.getD (D.length - 1) GATE_DEFAULT).lhs = .gate k ∨
          (D.getD (D.length - 1) GATE_DEFAULT).rhs = .gate k) → k = k1 ∨ k = k2 := by
        intro k hk
        rcases hk with e | e
        · rw [hl1] at e
          exact Or.inl (Wire.gate.inj e).symm
        · rw [hr2] at e
          exact Or.inr (Wire.gate.inj e).symm
      rcases Nat.lt_or_gt_of_ne hk12 with hlt | hgt
      · exact two_ands_false h haff ho hlt hk2 hf1 hf2 hall hoRead hval
      · apply two_ands_false h haff ho hgt hk1 hf2 hf1
          (fun p hp a b c hf => by
            rcases hall p hp a b c hf with e | e | e
            · exact Or.inl e
            · exact Or.inr (Or.inr e)
            · exact Or.inr (Or.inl e))
          (fun k hk => (hoRead k hk).symm) (α := β) (β := α) (γ := γ)
        intro x
        rw [hval x, Bool.and_comm]

/-- The two hidden XOR gates leave the core situation once no XOR gate reads an AND gate. -/
theorem hidden_pair_false (h : CritAt 4 1 D) (hX : Xcount D = 6) {u1 u2 : Nat}
    (hu1 : u1 < D.length) (hu2 : u2 < D.length) (hu12 : u1 ≠ u2) {s1 s2 : Bool}
    (hf1 : (D.getD u1 GATE_DEFAULT).fn = .xorLike s1)
    (hf2 : (D.getD u2 GATE_DEFAULT).fn = .xorLike s2)
    (hh1 : ¬ KnuthCritical.AndRead D u1) (hh2 : ¬ KnuthCritical.AndRead D u2)
    (hnoand : ∀ k, k < D.length → ∀ s, (D.getD k GATE_DEFAULT).fn = .xorLike s →
      ∀ g, ((D.getD k GATE_DEFAULT).lhs = .gate g ∨ (D.getD k GATE_DEFAULT).rhs = .gate g) →
        ∀ α β γ : Bool, (D.getD g GATE_DEFAULT).fn ≠ .andLike α β γ) : False :=
  affine_ports_false h hX hnoand (fun k hk _ hfk hread =>
    hidden_even6 h (by omega) hu1 hu2 hu12 hf1 hf2 hh1 hh2 hk
      (fun e => hh1 (e ▸ hread)) (fun e => hh2 (e ▸ hread)) hfk)

/-- The other operand of an XOR gate `k` reading an AND gate `g` at a given side. -/
private theorem other_operand {k g : Nat}
    (hg : (D.getD k GATE_DEFAULT).lhs = .gate g ∨ (D.getD k GATE_DEFAULT).rhs = .gate g) :
    ∃ w : Wire, ((D.getD k GATE_DEFAULT).lhs = .gate g ∧ (D.getD k GATE_DEFAULT).rhs = w) ∨
      ((D.getD k GATE_DEFAULT).lhs = w ∧ (D.getD k GATE_DEFAULT).rhs = .gate g) := by
  rcases hg with e | e
  · exact ⟨_, Or.inl ⟨e, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨rfl, e⟩⟩

private theorem refs_of_read {k g : Nat} {w : Wire}
    (hread : ((D.getD k GATE_DEFAULT).lhs = .gate g ∧ (D.getD k GATE_DEFAULT).rhs = w) ∨
      ((D.getD k GATE_DEFAULT).lhs = w ∧ (D.getD k GATE_DEFAULT).rhs = .gate g))
    {u : Nat} (hw : w = .gate u) : refsGateB (D.getD k GATE_DEFAULT) u = true := by
  rcases hread with ⟨_, hr⟩ | ⟨hl, _⟩
  · exact KnuthCritical.refsGateB_of_rhs (hr.trans hw)
  · exact KnuthCritical.refsGateB_of_lhs (hl.trans hw)

/-- **F2 at `X = 6`, three leaves.** No private `Q = x_a ⊕ x_b` whose only reader is
`P = Q ⊕ x_c`. -/
theorem chain_false_six (h : CritAt 4 1 D) (hX : Xcount D = 6) {q p : Nat} (hp : p < D.length)
    {s s' : Bool} {a b c : Nat}
    (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike s)
    (hlq : (D.getD q GATE_DEFAULT).lhs = .inp a) (hrq : (D.getD q GATE_DEFAULT).rhs = .inp b)
    (hfp : (D.getD p GATE_DEFAULT).fn = .xorLike s')
    (hpq : ((D.getD p GATE_DEFAULT).lhs = .gate q ∧ (D.getD p GATE_DEFAULT).rhs = .inp c) ∨
      ((D.getD p GATE_DEFAULT).lhs = .inp c ∧ (D.getD p GATE_DEFAULT).rhs = .gate q))
    (honly : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q = true → t = p) :
    False := by
  have hwf := h.minimal.wf
  have hok := refOk hwf hp
  have hqp : q < p := by
    rcases hpq with ⟨hl, _⟩ | ⟨_, hr⟩
    · have := hok.1
      rw [hl] at this
      exact this
    · have := hok.2
      rw [hr] at this
      exact this
  have hq : q < D.length := by omega
  have hqNo := KnuthCritical.not_andRead_of_xor_reader hfp honly
  have hpNo := odd_not_port h hX hq hp hfq hlq hrq hfp hpq
  have hX6 : Xcount D ≤ 6 := by omega
  -- the mask of `P` is odd
  have hopsq := no_extra_input_operand_of_lengthMinimal h.minimal h.profile hq
  have hopsp := no_extra_input_operand_of_lengthMinimal h.minimal h.profile hp
  rw [← getD_eq_get_of_lt D q hq GATE_DEFAULT] at hopsq
  rw [← getD_eq_get_of_lt D p hp GATE_DEFAULT] at hopsp
  have hqd : dot 5 (wireMask (runMask [] D) (.gate q)) ones5 = false := by
    show dot 5 ((runMask [] D).getD q (fun _ => false)) ones5 = false
    rw [xor_dot hwf 5 hq hfq, hlq, hrq, dot_inp_ones5 (hopsq.1 a hlq),
      dot_inp_ones5 (hopsq.2 b hrq)]
    rfl
  have hpodd : dot 5 ((runMask [] D).getD p (fun _ => false)) ones5 = true := by
    rw [xor_dot hwf 5 hp hfp]
    rcases hpq with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr, hqd, dot_inp_ones5 (hopsp.2 c hr)]
      rfl
    · rw [hl, hr, hqd, dot_inp_ones5 (hopsp.1 c hl)]
      rfl
  apply hidden_pair_false h hX hq hp (by omega) hfq hfp hqNo hpNo
  intro k hk sk hfk g hg α β γ hfg
  have hgD : g < D.length := by
    have hk' := refOk hwf hk
    rcases hg with e | e
    · have := hk'.1
      rw [e] at this
      exact Nat.lt_trans this hk
    · have := hk'.2
      rw [e] at this
      exact Nat.lt_trans this hk
  by_cases hkq : k = q
  · rw [hkq, hlq, hrq] at hg
    rcases hg with e | e <;> cases e
  · by_cases hkp : k = p
    · rw [hkp] at hg
      rcases hpq with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · rw [hl, hr] at hg
        rcases hg with e | e
        · rw [← Wire.gate.inj e, hfq] at hfg
          cases hfg
        · cases e
      · rw [hl, hr] at hg
        rcases hg with e | e
        · cases e
        · rw [← Wire.gate.inj e, hfq] at hfg
          cases hfg
    · obtain ⟨w, hread⟩ := other_operand hg
      rcases and_reader_operand h hX6 hq hp (by omega) hfq hfp hqNo hpNo hk hkq hkp hfk hgD
          hfg hread with hw | hw
      · exact hkp (honly k hk (refs_of_read hread hw))
      · have hev := hidden_even6 h hX6 hq hp (by omega) hfq hfp hqNo hpNo hk hkq hkp hfk
        rw [mask_eq_of_and_operand hwf hk hfk hgD hfg hread, hw] at hev
        change dot 5 ((runMask [] D).getD p (fun _ => false)) ones5 = false at hev
        rw [hpodd] at hev
        cases hev

/-- **F2 at `X = 6`, four leaves.** No XOR `P = Q ⊕ Q'` of two private input XOR gates. -/
theorem pair_false_six (h : CritAt 4 1 D) (hX : Xcount D = 6) {p q q' : Nat}
    (hp : p < D.length) {s sq sq' : Bool} {a b c d : Nat}
    (hfp : (D.getD p GATE_DEFAULT).fn = .xorLike s)
    (hl : (D.getD p GATE_DEFAULT).lhs = .gate q) (hr : (D.getD p GATE_DEFAULT).rhs = .gate q')
    (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike sq)
    (hlq : (D.getD q GATE_DEFAULT).lhs = .inp a) (hrq : (D.getD q GATE_DEFAULT).rhs = .inp b)
    (hfq' : (D.getD q' GATE_DEFAULT).fn = .xorLike sq')
    (hlq' : (D.getD q' GATE_DEFAULT).lhs = .inp c) (hrq' : (D.getD q' GATE_DEFAULT).rhs = .inp d)
    (honly : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q = true → t = p)
    (honly' : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q' = true → t = p) :
    False := by
  have hwf := h.minimal.wf
  have hok := refOk hwf hp
  have hqp : q < p := by
    have := hok.1
    rw [hl] at this
    exact this
  have hq'p : q' < p := by
    have := hok.2
    rw [hr] at this
    exact this
  have hq : q < D.length := by omega
  have hq' : q' < D.length := by omega
  have hqq' : q ≠ q' := by
    intro e
    have hnd := no_duplicate_operand_of_lengthMinimal h.minimal h.profile hp
    rw [← getD_eq_get_of_lt D p hp GATE_DEFAULT, hl, hr, e] at hnd
    exact hnd rfl
  have hqNo := KnuthCritical.not_andRead_of_xor_reader hfp honly
  have hq'No := KnuthCritical.not_andRead_of_xor_reader hfp honly'
  have hX6 : Xcount D ≤ 6 := by omega
  apply hidden_pair_false h hX hq hq' hqq' hfq hfq' hqNo hq'No
  intro k hk sk hfk g hg α β γ hfg
  have hgD : g < D.length := by
    have hk' := refOk hwf hk
    rcases hg with e | e
    · have := hk'.1
      rw [e] at this
      exact Nat.lt_trans this hk
    · have := hk'.2
      rw [e] at this
      exact Nat.lt_trans this hk
  by_cases hkq : k = q
  · rw [hkq, hlq, hrq] at hg
    rcases hg with e | e <;> cases e
  · by_cases hkq' : k = q'
    · rw [hkq', hlq', hrq'] at hg
      rcases hg with e | e <;> cases e
    · obtain ⟨w, hread⟩ := other_operand hg
      have hkp : k = p := by
        rcases and_reader_operand h hX6 hq hq' hqq' hfq hfq' hqNo hq'No hk hkq hkq' hfk hgD
            hfg hread with hw | hw
        · exact honly k hk (refs_of_read hread hw)
        · exact honly' k hk (refs_of_read hread hw)
      rw [hkp, hl, hr] at hg
      rcases hg with e | e
      · rw [← Wire.gate.inj e, hfq] at hfg
        cases hfg
      · rw [← Wire.gate.inj e, hfq'] at hfg
        cases hfg

/-- **F2, three leaves.** In every `CritAt 4 1` circuit there is no private
`Q = x_a ⊕ x_b` whose only reader is `P = Q ⊕ x_c`. -/
theorem chain_false_crit (h : CritAt 4 1 D) {q p : Nat} (hp : p < D.length)
    {s s' : Bool} {a b c : Nat}
    (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike s)
    (hlq : (D.getD q GATE_DEFAULT).lhs = .inp a) (hrq : (D.getD q GATE_DEFAULT).rhs = .inp b)
    (hfp : (D.getD p GATE_DEFAULT).fn = .xorLike s')
    (hpq : ((D.getD p GATE_DEFAULT).lhs = .gate q ∧ (D.getD p GATE_DEFAULT).rhs = .inp c) ∨
      ((D.getD p GATE_DEFAULT).lhs = .inp c ∧ (D.getD p GATE_DEFAULT).rhs = .gate q))
    (honly : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q = true → t = p) :
    False := by
  have hX6 := X_le_six h
  by_cases hX5 : Xcount D ≤ 5
  · exact KnuthCrit5.chain_false h hX5 hp hfq hlq hrq hfp hpq honly
  · exact chain_false_six h (by omega) hp hfq hlq hrq hfp hpq honly

/-- **F2, four leaves.** In every `CritAt 4 1` circuit there is no XOR `P = Q ⊕ Q'` of two
input XOR gates whose only reader is `P`. -/
theorem pair_false_crit (h : CritAt 4 1 D) {p q q' : Nat}
    (hp : p < D.length) {s sq sq' : Bool} {a b c d : Nat}
    (hfp : (D.getD p GATE_DEFAULT).fn = .xorLike s)
    (hl : (D.getD p GATE_DEFAULT).lhs = .gate q) (hr : (D.getD p GATE_DEFAULT).rhs = .gate q')
    (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike sq)
    (hlq : (D.getD q GATE_DEFAULT).lhs = .inp a) (hrq : (D.getD q GATE_DEFAULT).rhs = .inp b)
    (hfq' : (D.getD q' GATE_DEFAULT).fn = .xorLike sq')
    (hlq' : (D.getD q' GATE_DEFAULT).lhs = .inp c) (hrq' : (D.getD q' GATE_DEFAULT).rhs = .inp d)
    (honly : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q = true → t = p)
    (honly' : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q' = true → t = p) :
    False := by
  have hX6 := X_le_six h
  by_cases hX5 : Xcount D ≤ 5
  · exact KnuthCrit5.pair_false h hX5 hp hfp hl hr hfq hfq' honly honly'
  · exact pair_false_six h (by omega) hp hfp hl hr hfq hlq hrq hfq' hlq' hrq' honly honly'

end KnuthF2Six
