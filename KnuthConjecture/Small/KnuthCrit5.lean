import KnuthConjecture.Small.KnuthCriticalSlack

set_option autoImplicit false
namespace KnuthCritGeneral.CritAt
open KnuthMenu KnuthMenuLemmas KnuthShift L4GraphReducedMinimal L4ActualGraphCounts
variable {m s : Nat} {D : Circuit}

theorem pos (h : CritAt m s D) : 0 < D.length := by
  have := h.length_eq
  have := h.hm
  omega

/-- Every operand of an AND gate of a critical optimum is an earlier gate
(K1 and the profile). -/
theorem and_operand (h : CritAt m s D) {t : Nat} (ht : t < D.length)
    {a b cc : Bool} (hfn : (D.getD t GATE_DEFAULT).fn = .andLike a b cc) {w : Wire}
    (hw : (D.getD t GATE_DEFAULT).lhs = w ∨ (D.getD t GATE_DEFAULT).rhs = w) :
    ∃ k, w = .gate k ∧ k < t := by
  have hnc := no_const_operand_of_lengthMinimal h.minimal h.profile ht
  have hok := WFFrom_get 0 D h.minimal.wf t ht
  have hget := getD_eq_get_of_lt D t ht GATE_DEFAULT
  cases w with
  | inp i => exact (h.K1 t ht a b cc hfn i hw).elim
  | const c0 =>
      rw [hget] at hw
      exact (hnc (by rcases hw with h | h; exact Or.inl ⟨c0, h⟩; exact Or.inr ⟨c0, h⟩)).elim
  | gate k =>
      refine ⟨k, rfl, ?_⟩
      rw [hget] at hw
      rcases hw with h | h
      · have := hok.1; rw [h] at this; simpa [wireRefOk] using this
      · have := hok.2; rw [h] at this; simpa [wireRefOk] using this

/-- By K1, a shift orthogonal to the linear part of every XOR gate feeding an
AND gate is blind. -/
theorem andBlind (h : CritAt m s D) (v : Nat → Bool) (hsupp : ∀ i, m + 1 ≤ i → v i = false)
    (horth : ∀ k, k < D.length → (∃ s, (D.getD k GATE_DEFAULT).fn = .xorLike s) →
      KnuthCritical.AndRead D k → dot (m + 1) ((runMask [] D).getD k (fun _ => false)) v = false) :
    AndBlind v D := by
  apply andBlind_of_orth (m + 1) D v hsupp
  intro gd hgd a b cc hfn w hw hp
  obtain ⟨t, ht, rfl⟩ := KnuthCritical.exists_index_of_mem hgd
  obtain ⟨k, rfl, _⟩ := h.and_operand ht hfn hw
  rcases hp with ⟨i, hi⟩ | ⟨k', s', hk', hkk, hfk⟩
  · cases hi
  · cases hkk
    exact horth k hk' ⟨s', hfk⟩ ⟨t, ht, a, b, cc, hfn, hw⟩

end KnuthCritGeneral.CritAt
namespace KnuthCrit5
open KnuthMenu KnuthMenuLemmas KnuthShift KnuthCofactorParity KnuthCritGeneral
open L4GraphReducedMinimal L4ActualGraphCounts

/-- The linear part of an XOR gate is the sum of those of its operands. -/
theorem xor_dot {D : Circuit} (hwf : WFFrom 0 D) (n : Nat) {p : Nat} (hp : p < D.length)
    {s : Bool} (hfn : (D.getD p GATE_DEFAULT).fn = .xorLike s) (v : Nat → Bool) :
    dot n ((runMask [] D).getD p (fun _ => false)) v =
      xor (dot n (wireMask (runMask [] D) (D.getD p GATE_DEFAULT).lhs) v)
        (dot n (wireMask (runMask [] D) (D.getD p GATE_DEFAULT).rhs) v) := by
  rw [runMask_getD_gate D [] hwf p hp, List.nil_append]
  unfold gateMask
  rw [hfn]
  exact dot_xor _ _ v n

/-- **Shift classification.** The general full-degree cofactor argument
leaves only `00000` and `11111` for `MOD₃^{5,1}`. -/
theorem shift_class (v : Nat → Bool) (e : Bool)
    (h : ∀ x, MOD 3 1 5 (flipBelow 5 v x) = xor (MOD 3 1 5 x) e) :
    (∀ i, i < 5 → v i = false) ∨ (∀ i, i < 5 → v i = true) := by
  exact KnuthCriticalShift.shift_class 5 1 (by omega) (by omega) v e h

variable {D : Circuit}

theorem computes5 (h : CritAt 4 1 D) : ∀ x, circuitOutput D x = MOD 3 1 5 x :=
  h.minimal.computes

/-- A blind shift of a five-input critical optimum is `00000` or `11111`. -/
theorem blind_const (h : CritAt 4 1 D) (v : Nat → Bool) (hsupp : ∀ i, 5 ≤ i → v i = false)
    (hblind : AndBlind v D) : (∀ i, i < 5 → v i = false) ∨ (∀ i, i < 5 → v i = true) := by
  apply shift_class v ((runDelta v [] D).getD (D.length - 1) false)
  intro x
  rw [← shiftIn_eq_flipBelow 5 v x hsupp, ← computes5 h, ← computes5 h]
  exact shift_output v D h.minimal.wf h.pos hblind x

def ones5 : Nat → Bool := fun i => decide (i < 5)

/-- **Rank.** The XOR gates feeding AND gates cannot have their linear parts
controlled by at most three forms: with the fifth coordinate these leave a
nonzero blind shift that is not `11111`. -/
theorem rank (h : CritAt 4 1 D) (Ls : List (Nat → Bool)) (hlen : Ls.length ≤ 3)
    (hcov : ∀ v : Nat → Bool, (∀ i, 5 ≤ i → v i = false) → (∀ L ∈ Ls, dot 5 L v = false) →
      ∀ k, k < D.length → (∃ s, (D.getD k GATE_DEFAULT).fn = .xorLike s) →
        KnuthCritical.AndRead D k → dot 5 ((runMask [] D).getD k (fun _ => false)) v = false) :
    False := by
  have hr := KnuthCriticalShift.controlling_forms_length 5 1 (by omega) (by omega)
    D h.minimal.wf h.pos (computes5 h) Ls
    (fun v hsupp horth => h.andBlind v hsupp (hcov v hsupp horth))
  omega

/-- With at most four controlling forms, every form vanishes at `11111`: the
nonzero blind shift they leave must be `11111`. -/
theorem ones (h : CritAt 4 1 D) (Ls : List (Nat → Bool)) (hlen : Ls.length ≤ 4)
    (hcov : ∀ v : Nat → Bool, (∀ i, 5 ≤ i → v i = false) → (∀ L ∈ Ls, dot 5 L v = false) →
      ∀ k, k < D.length → (∃ s, (D.getD k GATE_DEFAULT).fn = .xorLike s) →
        KnuthCritical.AndRead D k → dot 5 ((runMask [] D).getD k (fun _ => false)) v = false) :
    ∀ L ∈ Ls, dot 5 L ones5 = false := by
  exact KnuthCriticalShift.controlling_forms_ones 5 1 (by omega) (by omega)
    D h.minimal.wf h.pos (computes5 h) Ls (by omega)
    (fun v hsupp horth => h.andBlind v hsupp (hcov v hsupp horth))

/-- `X ≥ 4`. -/
theorem X_ge_four (h : CritAt 4 1 D) : 4 ≤ Xcount D := by
  apply Classical.byContradiction
  intro hlt
  apply rank h ((L4R9ListCore.xorPositions D).map
    (fun q => (runMask [] D).getD q (fun _ => false)))
    (by rw [List.length_map, L4R9ListCore.xorPositions_length]; omega)
  intro v _ horth k hk hx _
  exact horth _ (KnuthCritical.xor_mask_mem hk hx)

/-- **Two hidden gates (`X ≤ 5`).** At most one XOR gate feeds no AND gate: the
other XOR gates would leave at most three controlling forms. -/
theorem two_hidden (h : CritAt 4 1 D) (hX : Xcount D ≤ 5) {q q' : Nat} (hq : q < D.length)
    (hq' : q' < D.length) (hqq : q ≠ q') {s s' : Bool}
    (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike s)
    (hfq' : (D.getD q' GATE_DEFAULT).fn = .xorLike s')
    (hh : ¬ KnuthCritical.AndRead D q) (hh' : ¬ KnuthCritical.AndRead D q') : False := by
  apply rank h ((((L4R9ListCore.xorPositions D).erase q).erase q').map
    (fun k => (runMask [] D).getD k (fun _ => false)))
    (by
      have hm := L4R9ListCore.mem_xorPositions D hq hfq
      have hm' : q' ∈ (L4R9ListCore.xorPositions D).erase q :=
        (List.mem_erase_of_ne (Ne.symm hqq)).mpr (L4R9ListCore.mem_xorPositions D hq' hfq')
      rw [List.length_map, List.length_erase_of_mem hm', List.length_erase_of_mem hm,
        L4R9ListCore.xorPositions_length]
      omega)
  intro v _ horth k hk ⟨sk, hfk⟩ hread
  have hkq : k ≠ q := fun h => hh (h ▸ hread)
  have hkq' : k ≠ q' := fun h => hh' (h ▸ hread)
  exact horth _ (List.mem_map_of_mem ((List.mem_erase_of_ne hkq').mpr
    ((List.mem_erase_of_ne hkq).mpr (L4R9ListCore.mem_xorPositions D hk hfk))))

/-- **One hidden gate (`X ≤ 5`).** If an XOR gate feeds no AND gate, the linear
part of every other XOR gate vanishes at `11111`. -/
theorem hidden_even (h : CritAt 4 1 D) (hX : Xcount D ≤ 5) {q : Nat} (hq : q < D.length)
    {s : Bool} (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike s)
    (hh : ¬ KnuthCritical.AndRead D q) {p : Nat} (hp : p < D.length) (hpq : p ≠ q) {s' : Bool}
    (hfp : (D.getD p GATE_DEFAULT).fn = .xorLike s') :
    dot 5 ((runMask [] D).getD p (fun _ => false)) ones5 = false := by
  exact ones h (((L4R9ListCore.xorPositions D).erase q).map
      (fun k => (runMask [] D).getD k (fun _ => false)))
    (by
      rw [List.length_map, List.length_erase_of_mem (L4R9ListCore.mem_xorPositions D hq hfq),
        L4R9ListCore.xorPositions_length]
      omega)
    (fun v _ horth k hk ⟨sk, hfk⟩ hread => by
      have hkq : k ≠ q := fun h => hh (h ▸ hread)
      exact horth _ (List.mem_map_of_mem ((List.mem_erase_of_ne hkq).mpr
        (L4R9ListCore.mem_xorPositions D hk hfk))))
    _ (List.mem_map_of_mem ((List.mem_erase_of_ne hpq).mpr
      (L4R9ListCore.mem_xorPositions D hp hfp)))

theorem dot_inp_ones5 {i : Nat} (hi : i < 5) (pm : List (Nat → Bool)) :
    dot 5 (wireMask pm (.inp i)) ones5 = true := by
  show dot 5 (fun j => decide (j = i)) ones5 = true
  rw [dot_single_lt i ones5 5 hi]
  simp [ones5, hi]

/-- **F2 for `X ≤ 5`, three leaves.** No private `Q = x_a ⊕ x_b` whose only reader
is `P = Q ⊕ x_c`: the linear part of `P` is odd at `11111`. -/
theorem chain_false (h : CritAt 4 1 D) (hX : Xcount D ≤ 5) {q p : Nat} (hp : p < D.length)
    {s s' : Bool} {a b c : Nat}
    (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike s)
    (hlq : (D.getD q GATE_DEFAULT).lhs = .inp a) (hrq : (D.getD q GATE_DEFAULT).rhs = .inp b)
    (hfp : (D.getD p GATE_DEFAULT).fn = .xorLike s')
    (hpq : ((D.getD p GATE_DEFAULT).lhs = .gate q ∧ (D.getD p GATE_DEFAULT).rhs = .inp c) ∨
      ((D.getD p GATE_DEFAULT).lhs = .inp c ∧ (D.getD p GATE_DEFAULT).rhs = .gate q))
    (honly : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q = true → t = p) :
    False := by
  have hmin := h.minimal
  have hok := L4R3ReplaceGateAt.WFFrom_getD_local 0 D hmin.wf p hp
  have hqp : q < p := by
    rcases hpq with ⟨h, _⟩ | ⟨_, h⟩
    · have := hok.1; rw [h] at this; simpa [wireRefOk] using this
    · have := hok.2; rw [h] at this; simpa [wireRefOk] using this
  have hq : q < D.length := by omega
  have hopsq := no_extra_input_operand_of_lengthMinimal hmin h.profile hq
  have hopsp := no_extra_input_operand_of_lengthMinimal hmin h.profile hp
  rw [← getD_eq_get_of_lt D q hq GATE_DEFAULT] at hopsq
  rw [← getD_eq_get_of_lt D p hp GATE_DEFAULT] at hopsp
  have heven := hidden_even h hX hq hfq (KnuthCritical.not_andRead_of_xor_reader hfp honly) hp
    (by omega) hfp
  rw [xor_dot hmin.wf 5 hp hfp] at heven
  have hqd : dot 5 (wireMask (runMask [] D) (.gate q)) ones5 = false := by
    show dot 5 ((runMask [] D).getD q (fun _ => false)) ones5 = false
    rw [xor_dot hmin.wf 5 hq hfq, hlq, hrq, dot_inp_ones5 (hopsq.1 a hlq),
      dot_inp_ones5 (hopsq.2 b hrq)]
    all_goals rfl
  rcases hpq with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [hl, hr, hqd, dot_inp_ones5 (hopsp.2 c hr)] at heven
    simp at heven
  · rw [hl, hr, hqd, dot_inp_ones5 (hopsp.1 c hl)] at heven
    simp at heven

/-- **F2 for `X ≤ 5`, four leaves.** No XOR `P = Q ⊕ Q'` of two XOR gates whose
only reader is `P`: both would feed no AND gate. -/
theorem pair_false (h : CritAt 4 1 D) (hX : Xcount D ≤ 5) {p q q' : Nat} (hp : p < D.length)
    {s sq sq' : Bool} (hfp : (D.getD p GATE_DEFAULT).fn = .xorLike s)
    (hl : (D.getD p GATE_DEFAULT).lhs = .gate q) (hr : (D.getD p GATE_DEFAULT).rhs = .gate q')
    (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike sq)
    (hfq' : (D.getD q' GATE_DEFAULT).fn = .xorLike sq')
    (honly : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q = true → t = p)
    (honly' : ∀ t, t < D.length → refsGateB (D.getD t GATE_DEFAULT) q' = true → t = p) :
    False := by
  have hok := L4R3ReplaceGateAt.WFFrom_getD_local 0 D h.minimal.wf p hp
  have hqp : q < p := by have := hok.1; rw [hl] at this; simpa [wireRefOk] using this
  have hq'p : q' < p := by have := hok.2; rw [hr] at this; simpa [wireRefOk] using this
  have hnd := no_duplicate_operand_of_lengthMinimal h.minimal h.profile hp
  rw [← getD_eq_get_of_lt D p hp GATE_DEFAULT] at hnd
  exact two_hidden h hX (by omega) (by omega) (fun h => hnd (by rw [hl, hr, h])) hfq hfq'
    (KnuthCritical.not_andRead_of_xor_reader hfp honly)
    (KnuthCritical.not_andRead_of_xor_reader hfp honly')

end KnuthCrit5
