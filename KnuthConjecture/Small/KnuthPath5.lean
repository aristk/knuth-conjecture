import KnuthConjecture.Small.KnuthU2

set_option autoImplicit false
namespace KnuthPath5
open KnuthMenu KnuthMenuLemmas KnuthShift KnuthCofactorParity KnuthCritGeneral KnuthCrit5
open L4GraphReducedMinimal L4ActualGraphCounts
variable {D : Circuit}

/-- With four XOR gates, every linear part of an XOR gate vanishes at `11111`. -/
theorem even4 (h : CritAt 4 1 D) (hX : Xcount D = 4) {q : Nat} (hq : q < D.length) {s : Bool}
    (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike s) :
    dot 5 ((runMask [] D).getD q (fun _ => false)) ones5 = false :=
  ones h ((L4R9ListCore.xorPositions D).map (fun k => (runMask [] D).getD k (fun _ => false)))
    (by rw [List.length_map, L4R9ListCore.xorPositions_length]; omega)
    (fun _ _ horth k hk hx _ => horth _ (KnuthCritical.xor_mask_mem hk hx))
    _ (KnuthCritical.xor_mask_mem hq ⟨s, hfq⟩)

/-- The linear part of a gate operand vanishes at `11111`. -/
theorem gate_even (h : CritAt 4 1 D) (hX : Xcount D = 4) {b : Nat} (hb : b < D.length) :
    dot 5 (wireMask (runMask [] D) (.gate b)) ones5 = false := by
  show dot 5 ((runMask [] D).getD b (fun _ => false)) ones5 = false
  cases hfn : (D.getD b GATE_DEFAULT).fn with
  | xorLike s => exact even4 h hX hb hfn
  | andLike a b' cc => exact dot_and_gate 5 ones5 D hb hfn

/-- **Every XOR gate reads two distinct inputs.** -/
theorem xor_reads_inputs (h : CritAt 4 1 D) (hX : Xcount D = 4) {q : Nat} (hq : q < D.length)
    {s : Bool} (hfq : (D.getD q GATE_DEFAULT).fn = .xorLike s) :
    ∃ a b, a < 5 ∧ b < 5 ∧ a ≠ b ∧ (D.getD q GATE_DEFAULT).lhs = .inp a ∧
      (D.getD q GATE_DEFAULT).rhs = .inp b := by
  have hmin := h.minimal
  have hnc := no_const_operand_of_lengthMinimal hmin h.profile hq
  have hnd := no_duplicate_operand_of_lengthMinimal hmin h.profile hq
  have hops := no_extra_input_operand_of_lengthMinimal hmin h.profile hq
  have hget := getD_eq_get_of_lt D q hq GATE_DEFAULT
  rw [← hget] at hnc hnd hops
  have hok := L4R3ReplaceGateAt.WFFrom_getD_local 0 D hmin.wf q hq
  have hev := even4 h hX hq hfq
  rw [xor_dot hmin.wf 5 hq hfq] at hev
  -- an operand that is a gate lies below `q`
  have hlt : ∀ w : Wire, wireRefOk (0 + q) w → ∀ b, w = .gate b → b < D.length := by
    intro w hw b hb
    subst hb
    simp only [wireRefOk, Nat.zero_add] at hw
    omega
  -- no operand reading an input: the other three XOR gates control all four
  have hboth : ∀ a b : Nat, (D.getD q GATE_DEFAULT).lhs = .gate a →
      (D.getD q GATE_DEFAULT).rhs = .gate b → False := by
    intro a b hl hr
    have ha : a < q := by have := hok.1; rw [hl] at this; simpa [wireRefOk] using this
    have hb : b < q := by have := hok.2; rw [hr] at this; simpa [wireRefOk] using this
    have hmem := L4R9ListCore.mem_xorPositions D hq hfq
    apply rank h (((L4R9ListCore.xorPositions D).erase q).map
      (fun k => (runMask [] D).getD k (fun _ => false)))
      (by rw [List.length_map, List.length_erase_of_mem hmem, L4R9ListCore.xorPositions_length]; omega)
    intro v _ horth k hk ⟨sk, hfk⟩ _
    have hctrl : ∀ g, g < q → dot 5 ((runMask [] D).getD g (fun _ => false)) v = false := by
      intro g hg
      cases hfg : (D.getD g GATE_DEFAULT).fn with
      | xorLike sg =>
          exact horth _ (List.mem_map_of_mem ((List.mem_erase_of_ne (by omega)).mpr
            (L4R9ListCore.mem_xorPositions D (by omega) hfg)))
      | andLike a' b' c' => exact dot_and_gate 5 v D (by omega) hfg
    by_cases hkq : k = q
    · subst hkq
      rw [xor_dot hmin.wf 5 hk hfk, hl, hr]
      show xor (dot 5 ((runMask [] D).getD a (fun _ => false)) v)
        (dot 5 ((runMask [] D).getD b (fun _ => false)) v) = false
      rw [hctrl a ha, hctrl b hb]
      rfl
    · exact horth _ (List.mem_map_of_mem ((List.mem_erase_of_ne hkq).mpr
        (L4R9ListCore.mem_xorPositions D hk hfk)))
  cases hl : (D.getD q GATE_DEFAULT).lhs with
  | const c0 => exact (hnc (Or.inl ⟨c0, hl⟩)).elim
  | gate a =>
      cases hr : (D.getD q GATE_DEFAULT).rhs with
      | const c0 => exact (hnc (Or.inr ⟨c0, hr⟩)).elim
      | gate b => exact (hboth a b hl hr).elim
      | inp j =>
          exfalso
          rw [hl, hr, gate_even h hX (hlt _ (hl ▸ hok.1) a rfl), KnuthCrit5.dot_inp_ones5
            (hops.2 j hr)] at hev
          cases hev
  | inp i =>
      cases hr : (D.getD q GATE_DEFAULT).rhs with
      | const c0 => exact (hnc (Or.inr ⟨c0, hr⟩)).elim
      | gate b =>
          exfalso
          rw [hl, hr, gate_even h hX (hlt _ (hr ▸ hok.2) b rfl), KnuthCrit5.dot_inp_ones5
            (hops.1 i hl)] at hev
          cases hev
      | inp j =>
          refine ⟨i, j, hops.1 i hl, hops.2 j hr, fun hij => hnd ?_, rfl, rfl⟩
          rw [hl, hr, hij]

/-- **Connectivity.** A set of inputs that every XOR gate meets in both of its inputs
or in neither is empty or everything. -/
theorem closed_const (h : CritAt 4 1 D) (hX : Xcount D = 4) (S : Nat → Bool)
    (hcl : ∀ q, q < D.length → ∀ s a b, (D.getD q GATE_DEFAULT).fn = .xorLike s →
      (D.getD q GATE_DEFAULT).lhs = .inp a → (D.getD q GATE_DEFAULT).rhs = .inp b → S a = S b) :
    (∀ i, i < 5 → S i = false) ∨ (∀ i, i < 5 → S i = true) := by
  let v : Nat → Bool := fun i => if i < 5 then S i else false
  have hsupp : ∀ i, 5 ≤ i → v i = false := fun i hi => by simp [v]; omega
  have hv : ∀ i, i < 5 → v i = S i := fun i hi => by simp [v, hi]
  have hblind := h.andBlind v hsupp (fun k hk ⟨s, hfk⟩ _ => by
    obtain ⟨a, b, ha, hb, _, hl, hr⟩ := xor_reads_inputs h hX hk hfk
    rw [xor_dot h.minimal.wf 5 hk hfk, hl, hr]
    show xor (dot 5 (fun j => decide (j = a)) v) (dot 5 (fun j => decide (j = b)) v) = false
    rw [dot_single_lt a v 5 ha, dot_single_lt b v 5 hb, hv a ha, hv b hb,
      hcl k hk s a b hfk hl hr]
    simp)
  rcases blind_const h v hsupp hblind with h' | h'
  · exact Or.inl fun i hi => by rw [← hv i hi]; exact h' i hi
  · exact Or.inr fun i hi => by rw [← hv i hi]; exact h' i hi

/-- A closed set containing one input and missing another is impossible. -/
theorem closed_false (h : CritAt 4 1 D) (hX : Xcount D = 4) (S : Nat → Bool) {a b : Nat}
    (ha : a < 5) (hb : b < 5) (hSa : S a = true) (hSb : S b = false)
    (hcl : ∀ q, q < D.length → ∀ s a b, (D.getD q GATE_DEFAULT).fn = .xorLike s →
      (D.getD q GATE_DEFAULT).lhs = .inp a → (D.getD q GATE_DEFAULT).rhs = .inp b → S a = S b) :
    False := by
  rcases closed_const h hX S hcl with h' | h'
  · rw [h' a ha] at hSa
    cases hSa
  · rw [h' b hb] at hSb
    cases hSb

/-- The number of indices below `n` equal to one of two distinct values below `n`. -/
theorem count_two (a b : Nat) (hab : a ≠ b) :
    ∀ n, ((List.range n).filter (fun i => decide (i = a) || decide (i = b))).length =
      (if a < n then 1 else 0) + (if b < n then 1 else 0)
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.filter_append, List.length_append, count_two a b hab n]
      by_cases hna : n = a
      · subst hna
        simp
        split <;> split <;> omega
      · by_cases hnb : n = b
        · subst hnb
          simp [hna]
          split <;> split <;> omega
        · simp [hna, hnb]
          split <;> split <;> split <;> split <;> omega

theorem sum_map_two_mul {α : Type} (l : List α) (f : α → Nat) :
    (l.map (fun a => 2 * f a)).sum = 2 * (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

theorem refsInpB_inp {gd : GateDef} {a b : Nat} (hl : gd.lhs = .inp a) (hr : gd.rhs = .inp b)
    (i : Nat) : refsInpB gd i = (decide (i = a) || decide (i = b)) := by
  unfold refsInpB
  rw [hl, hr, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Wire.inp.injEq]
  constructor
  · rintro (e | e)
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  · rintro (e | e)
    · exact Or.inl e.symm
    · exact Or.inr e.symm

/-- **Degree sum.** The five input degrees add up to eight. -/
theorem deg_sum (h : CritAt 4 1 D) (hX : Xcount D = 4) :
    ((List.range 5).map (fun i => inpOutDeg D i)).sum = 8 := by
  have hswap := sum_filter_count_swap (List.range 5) (List.range D.length)
    (fun i q => refsInpB (D.getD q GATE_DEFAULT) i)
  have hleft : ((List.range 5).map (fun i => inpOutDeg D i)).sum =
      ((List.range 5).map (fun i => ((List.range D.length).filter
        (fun q => refsInpB (D.getD q GATE_DEFAULT) i)).length)).sum := rfl
  rw [hleft, hswap]
  have hterm : ∀ q ∈ List.range D.length,
      ((List.range 5).filter (fun i => refsInpB (D.getD q GATE_DEFAULT) i)).length =
        2 * bitNat (isSumFn (D.getD q GATE_DEFAULT).fn) := by
    intro q hq
    have hq' := List.mem_range.mp hq
    cases hfn : (D.getD q GATE_DEFAULT).fn with
    | xorLike s =>
        obtain ⟨a, b, ha, hb, hab, hl, hr⟩ := xor_reads_inputs h hX hq' hfn
        simp only [refsInpB_inp hl hr, count_two a b hab 5, ite_eq_left ha, ite_eq_left hb, isSumFn,
          bitNat]
        rfl
    | andLike α β γ =>
        have h0 : ((List.range 5).filter (fun i => refsInpB (D.getD q GATE_DEFAULT) i)).length = 0 := by
          apply filter_length_zero_of_forall_false
          intro i _
          unfold refsInpB
          cases hlhs : (D.getD q GATE_DEFAULT).lhs == .inp i <;>
            cases hrhs : (D.getD q GATE_DEFAULT).rhs == .inp i
          · rfl
          all_goals exfalso
          all_goals apply h.K1 q hq' α β γ hfn i
          · exact Or.inr (by simpa using hrhs)
          · exact Or.inl (by simpa using hlhs)
          · exact Or.inl (by simpa using hlhs)
        rw [h0]
        simp [isSumFn, bitNat]
  rw [List.map_congr_left hterm, sum_map_two_mul, ← filter_length_eq_sum_bitNat]
  have hr := KnuthShift.range_filter_getD_length (fun gd : GateDef => isSumFn gd.fn)
    GATE_DEFAULT D
  rw [hr]
  have hXc : (D.filter (fun gd => isSumFn gd.fn)).length = Xcount D := by
    unfold Xcount
    congr 1
  rw [hXc, hX]

/-- XOR gate `q` reads the inputs `a` and `b`, in either order. -/
def Reads (D : Circuit) (q a b : Nat) : Prop :=
  q < D.length ∧ (∃ s, (D.getD q GATE_DEFAULT).fn = .xorLike s) ∧
    (((D.getD q GATE_DEFAULT).lhs = .inp a ∧ (D.getD q GATE_DEFAULT).rhs = .inp b) ∨
     ((D.getD q GATE_DEFAULT).lhs = .inp b ∧ (D.getD q GATE_DEFAULT).rhs = .inp a))

theorem Reads.symm {q a b : Nat} (h : Reads D q a b) : Reads D q b a :=
  ⟨h.1, h.2.1, h.2.2.symm⟩

theorem inp_inj {a b : Nat} (h : Wire.inp a = Wire.inp b) : a = b := by
  injection h

/-- The other input of an XOR gate is determined. -/
theorem Reads.unique {q a b c : Nat} (h1 : Reads D q a b) (h2 : Reads D q a c) : b = c := by
  obtain ⟨_, _, h1⟩ := h1
  obtain ⟨_, _, h2⟩ := h2
  rcases h1 with ⟨l1, r1⟩ | ⟨l1, r1⟩ <;> rcases h2 with ⟨l2, r2⟩ | ⟨l2, r2⟩
  · exact inp_inj (r1.symm.trans r2)
  · have e1 := inp_inj (l1.symm.trans l2)
    have e2 := inp_inj (r1.symm.trans r2)
    omega
  · have e1 := inp_inj (l1.symm.trans l2)
    have e2 := inp_inj (r1.symm.trans r2)
    omega
  · exact inp_inj (l1.symm.trans l2)

theorem Reads.mem {q a b : Nat} (h : Reads D q a b) : q ∈ inpReaders D a := by
  obtain ⟨hq, _, hr⟩ := h
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hq, ?_⟩
  unfold refsInpB
  rcases hr with ⟨hl, _⟩ | ⟨_, hr⟩
  · rw [hl]
    simp
  · rw [hr]
    simp

/-- Every reader of an input is an XOR gate reading one more input. -/
theorem reader_reads (h : CritAt 4 1 D) (hX : Xcount D = 4) {i q : Nat}
    (hq : q ∈ inpReaders D i) : ∃ j, j < 5 ∧ j ≠ i ∧ i < 5 ∧ Reads D q i j := by
  obtain ⟨hql, href⟩ := mem_inpReaders hq
  rw [← getD_eq_get_of_lt D q hql GATE_DEFAULT] at href
  cases hfn : (D.getD q GATE_DEFAULT).fn with
  | andLike α β γ => exact (h.K1 q hql α β γ hfn i href).elim
  | xorLike s =>
      obtain ⟨a, b, ha, hb, hab, hl, hr⟩ := xor_reads_inputs h hX hql hfn
      rcases href with h1 | h1
      · rw [hl] at h1
        have e := inp_inj h1
        subst e
        exact ⟨b, hb, fun e => hab e.symm, ha, hql, ⟨s, hfn⟩, Or.inl ⟨hl, hr⟩⟩
      · rw [hr] at h1
        have e := inp_inj h1
        subst e
        exact ⟨a, ha, hab, hb, hql, ⟨s, hfn⟩, Or.inr ⟨hl, hr⟩⟩

/-- **Closed sets, in terms of `Reads`.** -/
theorem closed_reads (h : CritAt 4 1 D) (hX : Xcount D = 4) (S : Nat → Bool)
    (hcl : ∀ q a b, Reads D q a b → S a = true → S b = true)
    {a b : Nat} (ha : a < 5) (hb : b < 5) (hSa : S a = true) (hSb : S b = false) : False := by
  apply closed_false h hX S ha hb hSa hSb
  intro q hq s a' b' hfn hl hr
  have hR : Reads D q a' b' := ⟨hq, ⟨s, hfn⟩, Or.inl ⟨hl, hr⟩⟩
  cases h1 : S a'
  · cases h2 : S b'
    · rfl
    · have := hcl q b' a' hR.symm h2
      rw [h1] at this
      cases this
  · rw [hcl q a' b' hR h1]

theorem deg_bounds (h : CritAt 4 1 D) {i : Nat} (hi : i < 5) :
    1 ≤ inpOutDeg D i ∧ inpOutDeg D i ≤ 2 := by
  have h1 := inputs_live_of_lengthMinimal h.minimal h.profile i hi
  have h2 := h.deg_le_two (i := i) hi
  omega

theorem exists_deg_one (h : CritAt 4 1 D) (hX : Xcount D = 4) :
    ∃ i, i < 5 ∧ inpOutDeg D i = 1 := by
  apply Classical.byContradiction
  intro hno
  have h2 : ∀ i ∈ List.range 5, inpOutDeg D i = 2 := by
    intro i hi
    have hi' := List.mem_range.mp hi
    have := deg_bounds h hi'
    have : inpOutDeg D i ≠ 1 := fun e => hno ⟨i, hi', e⟩
    omega
  have := sum_map_eq_const_mul_length (List.range 5) (fun i => inpOutDeg D i) 2 h2
  rw [deg_sum h hX] at this
  simp at this

/-- Readers of an input of degree one. -/
theorem readers_one {i : Nat} (hd : inpOutDeg D i = 1) : ∃ q, inpReaders D i = [q] := by
  rw [← inpReaders_length] at hd
  exact List.length_eq_one_iff.mp hd

/-- Readers of an input of degree two. -/
theorem readers_two {i : Nat} (hd : inpOutDeg D i = 2) :
    ∃ q q', q ≠ q' ∧ inpReaders D i = [q, q'] := by
  rw [← inpReaders_length] at hd
  have hnd := inpReaders_nodup D i
  generalize inpReaders D i = l at hd hnd ⊢
  match l, hd with
  | [], h => simp at h
  | [_], h => simp at h
  | [q, q'], _ => exact ⟨q, q', by simpa using hnd, rfl⟩
  | _ :: _ :: _ :: _, h => simp at h

/-- An input outside a list of at most four inputs. -/
theorem exists_outside (l : List Nat) (hl : l.length ≤ 4) : ∃ b, b < 5 ∧ b ∉ l := by
  apply Classical.byContradiction
  intro hno
  have hsub : List.range 5 ⊆ l := by
    intro b hb
    apply Classical.byContradiction
    intro hbl
    exact hno ⟨b, List.mem_range.mp hb, hbl⟩
  have := L4R9ListCore.nodup_subset_length_le (List.range 5) l List.nodup_range
    (fun a ha => hsub ha)
  simp at this
  omega

/-- A gate reading `a, b` reads no third input. -/
theorem Reads.endpoint {q a b c : Nat} (h : Reads D q a b) (hc : q ∈ inpReaders D c) :
    c = a ∨ c = b := by
  obtain ⟨hql, href⟩ := mem_inpReaders hc
  rw [← getD_eq_get_of_lt D q hql GATE_DEFAULT] at href
  obtain ⟨_, _, hr⟩ := h
  rcases hr with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rcases href with e | e
  · rw [hl] at e
    exact Or.inl (inp_inj e).symm
  · rw [hr] at e
    exact Or.inr (inp_inj e).symm
  · rw [hl] at e
    exact Or.inr (inp_inj e).symm
  · rw [hr] at e
    exact Or.inl (inp_inj e).symm

/-- The second reader of an input of degree two. -/
theorem other_reader {i q0 : Nat} (hd : inpOutDeg D i = 2) (hq0 : q0 ∈ inpReaders D i) :
    ∃ q1, q1 ≠ q0 ∧ q1 ∈ inpReaders D i ∧ ∀ q, q ∈ inpReaders D i → q = q0 ∨ q = q1 := by
  obtain ⟨qa, qb, hab, he⟩ := readers_two hd
  have hmem : ∀ q, q ∈ inpReaders D i ↔ q = qa ∨ q = qb := by
    intro q
    rw [he]
    simp
  rcases (hmem q0).mp hq0 with h0 | h0
  · refine ⟨qb, ?_, (hmem qb).mpr (Or.inr rfl), fun q hq => ?_⟩
    · rw [h0]
      exact fun e => hab e.symm
    · rcases (hmem q).mp hq with e | e
      · exact Or.inl (e.trans h0.symm)
      · exact Or.inr e
  · refine ⟨qa, ?_, (hmem qa).mpr (Or.inl rfl), fun q hq => ?_⟩
    · rw [h0]
      exact hab
    · rcases (hmem q).mp hq with e | e
      · exact Or.inr e
      · exact Or.inl (e.trans h0.symm)

theorem nodup5 {a b c d e : Nat} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e)
    (h5 : b ≠ c) (h6 : b ≠ d) (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    [a, b, c, d, e].Nodup := by
  simp [List.nodup_cons, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem nodup4 {a b c d : Nat} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h5 : b ≠ c) (h6 : b ≠ d)
    (h8 : c ≠ d) : [a, b, c, d].Nodup := by
  simp [List.nodup_cons, h1, h2, h3, h5, h6, h8]

/-- **The walk.** If every reader of an input is an XOR gate of two inputs, the input
degrees are one or two with a degree-one input, and no proper set of inputs is closed
under these gates, then they are the edges `q₀ … q₃` of a path `v₀ … v₄` through all
five inputs. -/
theorem path_of (hdeg : ∀ i, i < 5 → 1 ≤ inpOutDeg D i ∧ inpOutDeg D i ≤ 2)
    (hone : ∃ i, i < 5 ∧ inpOutDeg D i = 1)
    (hrr : ∀ {i q : Nat}, q ∈ inpReaders D i → ∃ j, j < 5 ∧ j ≠ i ∧ i < 5 ∧ Reads D q i j)
    (hcl : ∀ S : Nat → Bool, (∀ q a b, Reads D q a b → S a = true → S b = true) →
      ∀ {a b : Nat}, a < 5 → b < 5 → S a = true → S b = false → False) :
    ∃ v0 v1 v2 v3 v4 q0 q1 q2 q3 : Nat,
      [v0, v1, v2, v3, v4].Nodup ∧ v0 < 5 ∧ v1 < 5 ∧ v2 < 5 ∧ v3 < 5 ∧ v4 < 5 ∧
      [q0, q1, q2, q3].Nodup ∧
      Reads D q0 v0 v1 ∧ Reads D q1 v1 v2 ∧ Reads D q2 v2 v3 ∧ Reads D q3 v3 v4 := by
  -- the first edge, from an input of degree one
  obtain ⟨v0, hv0, hd0⟩ := hone
  obtain ⟨q0, hr0⟩ := readers_one hd0
  have hrd0 : ∀ q, q ∈ inpReaders D v0 → q = q0 := by
    intro q hq
    rw [hr0] at hq
    simpa using hq
  obtain ⟨v1, hv1, hv10, _, hR0⟩ :=
    hrr (show q0 ∈ inpReaders D v0 by rw [hr0]; exact List.mem_singleton_self _)
  -- `v1` has a second reader
  have hd1 : inpOutDeg D v1 = 2 := by
    have hb := hdeg v1 hv1
    have hne : inpOutDeg D v1 ≠ 1 := by
      intro hd1'
      obtain ⟨q', hr1⟩ := readers_one hd1'
      have hrd1 : ∀ q, q ∈ inpReaders D v1 → q = q0 := by
        intro q hq
        have h1 : q0 ∈ inpReaders D v1 := hR0.symm.mem
        rw [hr1] at hq h1
        simp only [List.mem_singleton] at hq h1
        rw [hq, h1]
      obtain ⟨b, hb5, hbn⟩ := exists_outside [v0, v1] (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hbn
      apply hcl (fun i => decide (i = v0 ∨ i = v1)) ?_ hv0 hb5 (by simp)
        (by simp; omega)
      intro q a c hR hSa
      simp only [decide_eq_true_eq] at hSa ⊢
      rcases hSa with rfl | rfl
      · rw [hrd0 q hR.mem] at hR
        exact Or.inr (hR0.unique hR).symm
      · rw [hrd1 q hR.mem] at hR
        exact Or.inl (hR0.symm.unique hR).symm
    omega
  obtain ⟨q1, hq10, hq1m, hrd1⟩ := other_reader hd1 hR0.symm.mem
  obtain ⟨v2, hv2, hv21, _, hR1⟩ := hrr hq1m
  have hv20 : v2 ≠ v0 := by
    intro e
    subst e
    exact hq10 (hrd0 q1 hR1.symm.mem)
  -- `v2` has a second reader
  have hd2 : inpOutDeg D v2 = 2 := by
    have hb := hdeg v2 hv2
    have hne : inpOutDeg D v2 ≠ 1 := by
      intro hd2'
      obtain ⟨q', hr2⟩ := readers_one hd2'
      have hrd2 : ∀ q, q ∈ inpReaders D v2 → q = q1 := by
        intro q hq
        have h1 : q1 ∈ inpReaders D v2 := hR1.symm.mem
        rw [hr2] at hq h1
        simp only [List.mem_singleton] at hq h1
        rw [hq, h1]
      obtain ⟨b, hb5, hbn⟩ := exists_outside [v0, v1, v2] (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hbn
      apply hcl (fun i => decide (i = v0 ∨ i = v1 ∨ i = v2)) ?_ hv0 hb5 (by simp)
        (by simp; omega)
      intro q a c hR hSa
      simp only [decide_eq_true_eq] at hSa ⊢
      rcases hSa with rfl | rfl | rfl
      · rw [hrd0 q hR.mem] at hR
        exact Or.inr (Or.inl (hR0.unique hR).symm)
      · rcases hrd1 q hR.mem with e | e <;> rw [e] at hR
        · exact Or.inl (hR0.symm.unique hR).symm
        · exact Or.inr (Or.inr (hR1.unique hR).symm)
      · rw [hrd2 q hR.mem] at hR
        exact Or.inr (Or.inl (hR1.symm.unique hR).symm)
    omega
  obtain ⟨q2, hq21, hq2m, hrd2⟩ := other_reader hd2 hR1.symm.mem
  have hq20 : q2 ≠ q0 := by
    intro e
    rw [e] at hq2m
    rcases hR0.endpoint hq2m with e' | e'
    · exact hv20 e'
    · exact hv21 e'
  obtain ⟨v3, hv3, hv32, _, hR2⟩ := hrr hq2m
  have hv31 : v3 ≠ v1 := by
    intro e
    subst e
    rcases hrd1 q2 hR2.symm.mem with e' | e'
    · exact hq20 e'
    · exact hq21 e'
  have hv30 : v3 ≠ v0 := by
    intro e
    subst e
    exact hq20 (hrd0 q2 hR2.symm.mem)
  -- `v3` has a second reader
  have hd3 : inpOutDeg D v3 = 2 := by
    have hb := hdeg v3 hv3
    have hne : inpOutDeg D v3 ≠ 1 := by
      intro hd3'
      obtain ⟨q', hr3⟩ := readers_one hd3'
      have hrd3 : ∀ q, q ∈ inpReaders D v3 → q = q2 := by
        intro q hq
        have h1 : q2 ∈ inpReaders D v3 := hR2.symm.mem
        rw [hr3] at hq h1
        simp only [List.mem_singleton] at hq h1
        rw [hq, h1]
      obtain ⟨b, hb5, hbn⟩ := exists_outside [v0, v1, v2, v3] (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hbn
      apply hcl (fun i => decide (i = v0 ∨ i = v1 ∨ i = v2 ∨ i = v3)) ?_ hv0 hb5
        (by simp) (by simp; omega)
      intro q a c hR hSa
      simp only [decide_eq_true_eq] at hSa ⊢
      rcases hSa with rfl | rfl | rfl | rfl
      · rw [hrd0 q hR.mem] at hR
        exact Or.inr (Or.inl (hR0.unique hR).symm)
      · rcases hrd1 q hR.mem with e | e <;> rw [e] at hR
        · exact Or.inl (hR0.symm.unique hR).symm
        · exact Or.inr (Or.inr (Or.inl (hR1.unique hR).symm))
      · rcases hrd2 q hR.mem with e | e <;> rw [e] at hR
        · exact Or.inr (Or.inl (hR1.symm.unique hR).symm)
        · exact Or.inr (Or.inr (Or.inr (hR2.unique hR).symm))
      · rw [hrd3 q hR.mem] at hR
        exact Or.inr (Or.inr (Or.inl (hR2.symm.unique hR).symm))
    omega
  obtain ⟨q3, hq32, hq3m, _⟩ := other_reader hd3 hR2.symm.mem
  have hq30 : q3 ≠ q0 := by
    intro e
    rw [e] at hq3m
    rcases hR0.endpoint hq3m with e' | e'
    · exact hv30 e'
    · exact hv31 e'
  have hq31 : q3 ≠ q1 := by
    intro e
    rw [e] at hq3m
    rcases hR1.endpoint hq3m with e' | e'
    · exact hv31 e'
    · exact hv32 e'
  obtain ⟨v4, hv4, hv43, _, hR3⟩ := hrr hq3m
  have hv42 : v4 ≠ v2 := by
    intro e
    subst e
    rcases hrd2 q3 hR3.symm.mem with e' | e'
    · exact hq31 e'
    · exact hq32 e'
  have hv41 : v4 ≠ v1 := by
    intro e
    subst e
    rcases hrd1 q3 hR3.symm.mem with e' | e'
    · exact hq30 e'
    · exact hq31 e'
  have hv40 : v4 ≠ v0 := by
    intro e
    subst e
    exact hq30 (hrd0 q3 hR3.symm.mem)
  exact ⟨v0, v1, v2, v3, v4, q0, q1, q2, q3,
    nodup5 hv10.symm hv20.symm hv30.symm hv40.symm hv21.symm hv31.symm hv41.symm hv32.symm
      hv42.symm hv43.symm, hv0, hv1, hv2, hv3, hv4,
    nodup4 hq10.symm hq20.symm hq30.symm hq21.symm hq31.symm hq32.symm,
    hR0, hR1, hR2, hR3⟩

/-- **The path.** The four XOR gates are the edges `q₀ … q₃` of a path `v₀ … v₄`
through all five inputs. -/
theorem path (h : CritAt 4 1 D) (hX : Xcount D = 4) :
    ∃ v0 v1 v2 v3 v4 q0 q1 q2 q3 : Nat,
      [v0, v1, v2, v3, v4].Nodup ∧ v0 < 5 ∧ v1 < 5 ∧ v2 < 5 ∧ v3 < 5 ∧ v4 < 5 ∧
      [q0, q1, q2, q3].Nodup ∧
      Reads D q0 v0 v1 ∧ Reads D q1 v1 v2 ∧ Reads D q2 v2 v3 ∧ Reads D q3 v3 v4 :=
  path_of (fun _ hi => deg_bounds h hi) (exists_deg_one h hX) (reader_reads h hX)
    (fun S hS _ _ ha hb hSa hSb => closed_reads h hX S hS ha hb hSa hSb)

end KnuthPath5
