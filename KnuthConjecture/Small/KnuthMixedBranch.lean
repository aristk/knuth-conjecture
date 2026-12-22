import KnuthConjecture.Small.KnuthInputAndBranch

set_option autoImplicit false
namespace KnuthMixedBranch
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma KnuthInputAndBranch
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- No AND gate reads two inputs. -/
def NoInputAnd (C : Circuit) : Prop :=
  ∀ g, g < C.length → ∀ (a b cc : Bool) (i j : Nat),
    (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
    (C.getD g GATE_DEFAULT).lhs = .inp i → (C.getD g GATE_DEFAULT).rhs = .inp j → False

/-- At most one XOR gate feeds no AND gate. -/
def OneNonfeeding (C : Circuit) : Prop :=
  ∀ q q', q < C.length → q' < C.length → q ≠ q' → ∀ s s' : Bool,
    (C.getD q GATE_DEFAULT).fn = .xorLike s → (C.getD q' GATE_DEFAULT).fn = .xorLike s' →
    ¬ AndRead C q → ¬ AndRead C q' → False

theorem refs_of_reads {gd : GateDef} {k : Nat} (h : gd.lhs = .gate k ∨ gd.rhs = .gate k) :
    refsGateB gd k = true := by
  rcases h with h | h
  · exact KnuthCritical.refsGateB_of_lhs h
  · exact KnuthCritical.refsGateB_of_rhs h

/-- The last gate has no reader. -/
theorem last_outDeg {C : Circuit} (hwf : WFFrom 0 C) :
    gateOutDeg C (C.length - 1) = 0 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨t, ht, htk⟩ := exists_reader_of_pos (by omega : 0 < gateOutDeg C (C.length - 1))
  have := gate_operand_lt hwf ht (reads_of_refsGateB htk)
  omega

/-- The output of a correct circuit for `MOD₃^{5,r}` depends on every input. -/
theorem output_depends {r : Nat} {C : Circuit} (hcomp : ∀ x, circuitOutput C x = MOD 3 r 5 x)
    {z : Nat} (hz : z < 5)
    (h : ∀ x y : Nat → Bool, (∀ i, i ≠ z → x i = y i) → circuitOutput C x = circuitOutput C y) :
    False := by
  obtain ⟨x, y, hxy, hne⟩ := MOD3_essential r 5 z (by omega) hz
  exact hne (by rw [← hcomp, ← hcomp]; exact h x y hxy)

/-- Some input below 5 avoids three given indices. -/
theorem exists_avoid (a b c : Nat) : ∃ z, z < 5 ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c := by
  have : (0 ≠ a ∧ 0 ≠ b ∧ 0 ≠ c) ∨ (1 ≠ a ∧ 1 ≠ b ∧ 1 ≠ c) ∨ (2 ≠ a ∧ 2 ≠ b ∧ 2 ≠ c) ∨
      (3 ≠ a ∧ 3 ≠ b ∧ 3 ≠ c) := by omega
  rcases this with h | h | h | h
  · exact ⟨0, by omega, h⟩
  · exact ⟨1, by omega, h⟩
  · exact ⟨2, by omega, h⟩
  · exact ⟨3, by omega, h⟩

/-- An input read once by an AND gate whose other operand is a gate is
impossible without input AND gates: move it onto input 4 (`branch_III_at4`). -/
theorem once_and_false (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) (hnoAND : NoInputAnd C)
    {z M U : Nat} (hz : z < 5) (hz1 : inpOutDeg C z = 1) (hM : M < C.length) {α β γ : Bool}
    (hfM : (C.getD M GATE_DEFAULT).fn = .andLike α β γ)
    (hzU : ((C.getD M GATE_DEFAULT).lhs = .inp z ∧ (C.getD M GATE_DEFAULT).rhs = .gate U) ∨
      ((C.getD M GATE_DEFAULT).lhs = .gate U ∧ (C.getD M GATE_DEFAULT).rhs = .inp z)) :
    False := by
  have hwf := hmin.wf
  let σ := swapIdx z 4
  have dmin : LengthMinimalFor (MOD 3 r 5) (relabel σ C) :=
    lengthMinimalFor_of_same_length hmin (WFFrom_relabel σ 0 C hwf)
      (computes_swap r 5 z 4 hz (by omega) C hmin.computes) (relabel_length σ C)
  have hDlen : (relabel σ C).length = C.length := relabel_length σ C
  have hσz : σ z = 4 := swapIdx_self z 4
  have hz4 : relabelWire σ (.inp z) = .inp 4 := congrArg Wire.inp hσz
  have hnoD : ∀ g, g < (relabel σ C).length → ∀ (a b cc : Bool) (i j : Nat),
      ((relabel σ C).getD g GATE_DEFAULT).fn = .andLike a b cc →
      ((relabel σ C).getD g GATE_DEFAULT).lhs = .inp i →
      ((relabel σ C).getD g GATE_DEFAULT).rhs = .inp j → False := by
    intro g hg a b cc i j hfg hl hr
    have hgC : g < C.length := by omega
    rw [relabel_getD σ hgC] at hfg hl hr
    obtain ⟨i', hi', _⟩ := relabel_inp_of hl
    obtain ⟨j', hj', _⟩ := relabel_inp_of hr
    exact hnoAND g hgC a b cc i' j' hfg hi' hj'
  have key : ∀ (bb bU : Bool),
      ((((relabel σ C).getD M GATE_DEFAULT).lhs = .inp 4 ∧ bb = α) ∨
        (((relabel σ C).getD M GATE_DEFAULT).rhs = .inp 4 ∧ bb = β)) →
      ((((relabel σ C).getD M GATE_DEFAULT).lhs = .gate U ∧ bU = α) ∨
        (((relabel σ C).getD M GATE_DEFAULT).rhs = .gate U ∧ bU = β)) → False :=
    fun bb bU hbb hMU => branch_III_at4 r hδ dmin (by omega) hnoD
      (by rw [inpOutDeg_swap]; exact hz1) (by omega) (by rw [relabel_getD σ hM]; exact hfM)
      hbb hMU
  rw [relabel_getD σ hM] at key
  rcases hzU with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact key α β (Or.inl ⟨by show relabelWire σ _ = _; rw [hl]; exact hz4, rfl⟩)
      (Or.inr ⟨by show relabelWire σ _ = _; rw [hr]; rfl, rfl⟩)
  · exact key β α (Or.inr ⟨by show relabelWire σ _ = _; rw [hr]; exact hz4, rfl⟩)
      (Or.inl ⟨by show relabelWire σ _ = _; rw [hl]; rfl, rfl⟩)

/-- **The only AND-read input.** In branch (I.b) every AND gate reading an input
is `mv`, and the input is `v`. -/
theorem and_reads_input (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) (hnoAND : NoInputAnd C)
    {v sv mv tv : Nat} (hdeg : inpOutDeg C v = 2) (hsv : sv < C.length) (hmv : mv < C.length)
    {s : Bool} (hfs : (C.getD sv GATE_DEFAULT).fn = .xorLike s)
    (hrs : refsInpB (C.getD sv GATE_DEFAULT) v = true) {a0 b0 c0 : Bool}
    (hfm : (C.getD mv GATE_DEFAULT).fn = .andLike a0 b0 c0)
    (hrm : refsInpB (C.getD mv GATE_DEFAULT) v = true) (hM : MixedAt C v sv mv tv)
    {g i : Nat} (hg : g < C.length) {a b cc : Bool}
    (hfg : (C.getD g GATE_DEFAULT).fn = .andLike a b cc)
    (hgi : (C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) :
    i = v ∧ g = mv := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 5 (by omega)
  have hno := KnuthMixedReaders.five_no_menu r hδ hlen
  have hstr := KnuthFiveLower.counterexample_structure r hδ C hmin hlen
  have hops := no_extra_input_operand_of_lengthMinimal hmin hprof hg
  have hnc := no_const_operand_of_lengthMinimal hmin hprof hg
  rw [← getD_ops hg] at hops hnc
  have hi : i < 5 := by
    rcases hgi with h | h
    · exact hops.1 i h
    · exact hops.2 i h
  obtain ⟨U, hgU⟩ : ∃ U, ((C.getD g GATE_DEFAULT).lhs = .inp i ∧
      (C.getD g GATE_DEFAULT).rhs = .gate U) ∨
      ((C.getD g GATE_DEFAULT).lhs = .gate U ∧ (C.getD g GATE_DEFAULT).rhs = .inp i) := by
    rcases hgi with hl | hr
    · obtain ⟨w, hw⟩ : ∃ w, (C.getD g GATE_DEFAULT).rhs = w := ⟨_, rfl⟩
      cases w with
      | const b0 => exact (hnc (Or.inr ⟨b0, hw⟩)).elim
      | inp j => exact (hnoAND g hg a b cc i j hfg hl hw).elim
      | gate k => exact ⟨k, Or.inl ⟨hl, hw⟩⟩
    · obtain ⟨w, hw⟩ : ∃ w, (C.getD g GATE_DEFAULT).lhs = w := ⟨_, rfl⟩
      cases w with
      | const b0 => exact (hnc (Or.inl ⟨b0, hw⟩)).elim
      | inp j => exact (hnoAND g hg a b cc j i hfg hw hr).elim
      | gate k => exact ⟨k, Or.inr ⟨hw, hr⟩⟩
  rcases hstr.2.2.2.2.1 i hi with h1 | h2
  · exact (once_and_false r hδ hmin hlen hnoAND hi h1 hg hfg hgU).elim
  obtain ⟨h, hh, hhg, hhi⟩ :=
    KnuthInputAND.other_input_reader (p := g) (by omega : 2 ≤ inpOutDeg C i)
  rw [← getD_ops hh] at hhi
  obtain ⟨fh, hfh⟩ : ∃ f, (C.getD h GATE_DEFAULT).fn = f := ⟨_, rfl⟩
  cases fh with
  | andLike a' b' c' =>
      exact (hno (KnuthDoubleBlocked.two_and_readers_witness_at (m := 4) (by omega) hmin i hi
        hh hg hhg (by rw [← getD_ops hh]; exact hhi) (by rw [← getD_ops hg]; exact hgi)
        a' b' c' a b cc (by rw [← getD_ops hh]; exact hfh)
        (by rw [← getD_ops hg]; exact hfg))).elim
  | xorLike sh =>
      by_cases hiv : i = v
      · subst hiv
        refine ⟨rfl, ?_⟩
        have hsm : sv ≠ mv := by
          intro he
          rw [he, hfm] at hfs
          cases hfs
        rcases readers_of_deg_two hdeg hsv hmv hsm hrs hrm g hg (refsInpB_of_reads hgi) with
          he | he
        · rw [he, hfs] at hfg
          cases hfg
        · exact he
      · exfalso
        obtain ⟨Ti, hMi⟩ := mixedAt_exists r hδ hmin hlen hi h2 hh hg hfh
          (refsInpB_of_reads hhi) hfg (refsInpB_of_reads hgi)
        have hmt : mv < tv := gate_operand_lt hwf hM.tv_lt (reads_of_refsGateB hM.tv_reads)
        rcases hM.and_input g hg a b cc hfg i hgi with hgm | hgt
        · rw [hgm] at hgU
          have hmv' := reads_of_refsInpB hrm
          rcases hgU with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rcases hmv' with h' | h'
          · rw [hl] at h'
            cases h'
            exact hiv rfl
          · rw [hr] at h'
            cases h'
          · rw [hl] at h'
            cases h'
          · rw [hr] at h'
            cases h'
            exact hiv rfl
        · rcases hMi.and_input mv hmv a0 b0 c0 hfm v (reads_of_refsInpB hrm) with he | he
          · omega
          · have hr' := hMi.tv_reads
            rw [← he] at hr'
            have := gate_operand_lt hwf hmv (reads_of_refsGateB hr')
            omega

/-- **One non-feeding XOR.** If the only input read by an AND gate is `v`, at
most one XOR gate feeds no AND gate: the ports would be `v` and at most three
XOR gates, fewer than `ports_rank` allows. -/
theorem one_nonfeeding (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hX : Xcount C = 5) {v : Nat}
    (hport : ∀ g, g < C.length → ∀ a b cc : Bool,
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      ∀ i, ((C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) → i = v)
    {q q' : Nat} (hq : q < C.length) (hq' : q' < C.length) (hqq : q ≠ q') {s s' : Bool}
    (hfq : (C.getD q GATE_DEFAULT).fn = .xorLike s)
    (hfq' : (C.getD q' GATE_DEFAULT).fn = .xorLike s')
    (hh : ¬ AndRead C q) (hh' : ¬ AndRead C q') : False := by
  have hwf := hmin.wf
  have hlenX := Xcount_Acount_length C
  have hm : q ∈ L4R9ListCore.xorPositions C := L4R9ListCore.mem_xorPositions C hq hfq
  have hm' : q' ∈ (L4R9ListCore.xorPositions C).erase q :=
    (List.mem_erase_of_ne (Ne.symm hqq)).mpr (L4R9ListCore.mem_xorPositions C hq' hfq')
  have h := KnuthShift.ports_rank 5 r (by omega) hδ C hwf (by omega) hmin.computes
    (Wire.inp v :: (((L4R9ListCore.xorPositions C).erase q).erase q').map Wire.gate) (by
      intro gd hgd a b cc hfn w hw hp
      obtain ⟨t, ht, rfl⟩ := exists_index_of_mem hgd
      rcases hp with ⟨i, rfl⟩ | ⟨k, s'', hk, rfl, hfk⟩
      · rw [hport t ht a b cc hfn i hw]
        exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        apply List.mem_map_of_mem
        have hkq : k ≠ q := fun he => hh ⟨t, ht, a, b, cc, hfn, by rw [← he]; exact hw⟩
        have hkq' : k ≠ q' := fun he => hh' ⟨t, ht, a, b, cc, hfn, by rw [← he]; exact hw⟩
        exact (List.mem_erase_of_ne hkq').mpr ((List.mem_erase_of_ne hkq).mpr
          (L4R9ListCore.mem_xorPositions C hk hfk)))
  rw [List.length_cons, List.length_map, List.length_erase_of_mem hm',
    List.length_erase_of_mem hm, L4R9ListCore.xorPositions_length] at h
  omega

/-- A private XOR gate. -/
def PrivXor (C : Circuit) (k : Nat) : Prop :=
  (∃ s, (C.getD k GATE_DEFAULT).fn = .xorLike s) ∧ gateOutDeg C k = 1

theorem exists_first_aux (P : Nat → Prop) :
    ∀ n g, g ≤ n → ¬ P g → ∃ g', ¬ P g' ∧ g' ≤ g ∧ ∀ k, k < g' → P k
  | 0, g, hg, hP => ⟨g, hP, Nat.le_refl g, fun k hk => by omega⟩
  | n + 1, g, hg, hP => by
      by_cases h : ∃ g', g' ≤ n ∧ g' ≤ g ∧ ¬ P g'
      · obtain ⟨g', hg'n, hg'g, hPg'⟩ := h
        obtain ⟨g'', h1, h2, h3⟩ := exists_first_aux P n g' hg'n hPg'
        exact ⟨g'', h1, by omega, h3⟩
      · refine ⟨g, hP, Nat.le_refl g, fun k hk => ?_⟩
        apply Classical.byContradiction
        intro hk'
        exact h ⟨k, by omega, by omega, hk'⟩

/-- **The first gate** that is not a private XOR exists: the last gate has no
reader. -/
theorem exists_first {C : Circuit} (hwf : WFFrom 0 C) (hpos : 0 < C.length) :
    ∃ G, G < C.length ∧ ¬ PrivXor C G ∧ ∀ k, k < G → PrivXor C k := by
  have hlast : ¬ PrivXor C (C.length - 1) := fun h => by
    have := h.2
    rw [last_outDeg hwf] at this
    cases this
  obtain ⟨G, hG, hGle, hfirst⟩ :=
    exists_first_aux (PrivXor C) (C.length - 1) (C.length - 1) (Nat.le_refl _) hlast
  exact ⟨G, by omega, hG, hfirst⟩

/-- A gate operand of a gate `t ≤ G` below the first gate is a private XOR
read only by `t`. -/
theorem operand_first {C : Circuit} (hwf : WFFrom 0 C) {G t k : Nat}
    (hfirst : ∀ k, k < G → PrivXor C k) (ht : t < C.length) (htG : t ≤ G)
    (hk : (C.getD t GATE_DEFAULT).lhs = .gate k ∨ (C.getD t GATE_DEFAULT).rhs = .gate k) :
    k < t ∧ (∃ s, (C.getD k GATE_DEFAULT).fn = .xorLike s) ∧
      ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) k = true → q = t := by
  have hkt := gate_operand_lt hwf ht hk
  obtain ⟨hx, hdeg⟩ := hfirst k (by omega)
  exact ⟨hkt, hx, only_reader (Nat.le_of_eq hdeg) ht (refs_of_reads hk)⟩

/-- The operands of a gate of a length-minimal circuit are inputs below 5 or
gates. -/
theorem wire_cases (r : Nat) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 5) C) {t : Nat}
    (ht : t < C.length) :
    ((∃ i, (C.getD t GATE_DEFAULT).lhs = .inp i ∧ i < 5) ∨
      (∃ k, (C.getD t GATE_DEFAULT).lhs = .gate k)) ∧
    ((∃ i, (C.getD t GATE_DEFAULT).rhs = .inp i ∧ i < 5) ∨
      (∃ k, (C.getD t GATE_DEFAULT).rhs = .gate k)) := by
  have hprof := MOD3_profile r 5 (by omega)
  have hops := no_extra_input_operand_of_lengthMinimal hmin hprof ht
  have hnc := no_const_operand_of_lengthMinimal hmin hprof ht
  rw [← getD_ops ht] at hops hnc
  constructor
  · obtain ⟨w, hw⟩ : ∃ w, (C.getD t GATE_DEFAULT).lhs = w := ⟨_, rfl⟩
    cases w with
    | const b0 => exact (hnc (Or.inl ⟨b0, hw⟩)).elim
    | inp i => exact Or.inl ⟨i, hw, hops.1 i hw⟩
    | gate k => exact Or.inr ⟨k, hw⟩
  · obtain ⟨w, hw⟩ : ∃ w, (C.getD t GATE_DEFAULT).rhs = w := ⟨_, rfl⟩
    cases w with
    | const b0 => exact (hnc (Or.inr ⟨b0, hw⟩)).elim
    | inp i => exact Or.inl ⟨i, hw, hops.2 i hw⟩
    | gate k => exact Or.inr ⟨k, hw⟩

/-- **An XOR first gate** tops a private chain `q → G`, branches, and is read
by an AND gate: two gate operands, or a gate operand reading a gate, would be
two non-feeding XOR gates, and an input XOR `G` would be private. -/
theorem first_xor (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) (hone : OneNonfeeding C)
    {G : Nat} (hG : G < C.length) (hnot : ¬ PrivXor C G) (hfirst : ∀ k, k < G → PrivXor C k)
    {sG : Bool} (hfG : (C.getD G GATE_DEFAULT).fn = .xorLike sG) :
    ∃ q a b c, ChainAt C q G a b c ∧ 2 ≤ gateOutDeg C G ∧ AndRead C G := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 5 (by omega)
  have hnd := no_duplicate_operand_of_lengthMinimal hmin hprof hG
  rw [← getD_ops hG] at hnd
  have hdeg1 : gateOutDeg C G ≠ 1 := fun h => hnot ⟨⟨sG, hfG⟩, h⟩
  have branch : ∀ z, z < 5 →
      (∀ x y : Nat → Bool, (∀ i, i ≠ z → x i = y i) →
        (runCircuitAux x [] C).getD G false = (runCircuitAux y [] C).getD G false) →
      2 ≤ gateOutDeg C G := by
    intro z hz hval
    by_cases hGl : G + 1 < C.length
    · have := gates_live_of_lengthMinimal hmin G hGl
      omega
    · exfalso
      have hGe : C.length - 1 = G := by omega
      apply output_depends hmin.computes hz
      intro x y hxy
      rw [output_eq_getD_last C x (by omega), output_eq_getD_last C y (by omega), hGe]
      exact hval x y hxy
  have gate_op : ∀ k, ((C.getD G GATE_DEFAULT).lhs = .gate k ∨
      (C.getD G GATE_DEFAULT).rhs = .gate k) →
      k < G ∧ (∃ s, (C.getD k GATE_DEFAULT).fn = .xorLike s) ∧ ¬ AndRead C k ∧
        ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) k = true → t = G := by
    intro k hk
    obtain ⟨hkG, hxk, honly⟩ := operand_first hwf hfirst hG (Nat.le_refl G) hk
    exact ⟨hkG, hxk, not_andRead_of_xor_reader hfG honly, honly⟩
  have chain : ∀ k c, (((C.getD G GATE_DEFAULT).lhs = .gate k ∧
      (C.getD G GATE_DEFAULT).rhs = .inp c) ∨
      ((C.getD G GATE_DEFAULT).lhs = .inp c ∧ (C.getD G GATE_DEFAULT).rhs = .gate k)) →
      ∃ q a b c, ChainAt C q G a b c ∧ 2 ≤ gateOutDeg C G ∧ AndRead C G := by
    intro k c hkc
    have hk : (C.getD G GATE_DEFAULT).lhs = .gate k ∨ (C.getD G GATE_DEFAULT).rhs = .gate k := by
      rcases hkc with ⟨h, _⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨hkG, ⟨sk, hfk⟩, hnk, honly⟩ := gate_op k hk
    have hkl : k < C.length := by omega
    have no_gate : ∀ k', ((C.getD k GATE_DEFAULT).lhs = .gate k' ∨
        (C.getD k GATE_DEFAULT).rhs = .gate k') → False := by
      intro k' hk'
      obtain ⟨hk'k, ⟨sk', hfk'⟩, honly'⟩ := operand_first hwf hfirst hkl (by omega) hk'
      exact hone k k' hkl (by omega) (by omega) sk sk' hfk hfk' hnk
        (not_andRead_of_xor_reader hfk honly')
    obtain ⟨hwl, hwr⟩ := wire_cases r hmin hkl
    obtain ⟨a, hla, _⟩ : ∃ a, (C.getD k GATE_DEFAULT).lhs = .inp a ∧ a < 5 := by
      rcases hwl with h | ⟨k', h⟩
      · exact h
      · exact (no_gate k' (Or.inl h)).elim
    obtain ⟨b, hrb, _⟩ : ∃ b, (C.getD k GATE_DEFAULT).rhs = .inp b ∧ b < 5 := by
      rcases hwr with h | ⟨k', h⟩
      · exact h
      · exact (no_gate k' (Or.inr h)).elim
    have hch : ChainAt C k G a b c := ⟨hkl, hG, ⟨sk, hfk⟩, hla, hrb, ⟨sG, hfG⟩, hkc, honly⟩
    refine ⟨k, a, b, c, hch, ?_, ?_⟩
    · obtain ⟨z, hz, hza, hzb, hzc⟩ := exists_avoid a b c
      apply branch z hz
      intro x y hxy
      have hkr : KnuthMixedReaders.ReadsPair (C.getD k GATE_DEFAULT) a b := Or.inl ⟨hla, hrb⟩
      rw [gate_value hwf hG x, gate_value hwf hG y, hfG]
      rcases hkc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [getWire] <;>
        rw [xor_value hwf hkl hfk hkr x, xor_value hwf hkl hfk hkr y, hxy a (Ne.symm hza),
          hxy b (Ne.symm hzb), hxy c (Ne.symm hzc)]
    · apply Classical.byContradiction
      intro hnG
      exact hone k G hkl hG (by omega) sk sG hfk hfG hnk hnG
  obtain ⟨hwl, hwr⟩ := wire_cases r hmin hG
  rcases hwl with ⟨i, hl, hi⟩ | ⟨k, hl⟩ <;> rcases hwr with ⟨j, hr, hj⟩ | ⟨k', hr⟩
  · exfalso
    have hij : i ≠ j := fun h => hnd (by rw [hl, hr, h])
    have hpriv := inputXor_private r hδ hmin hlen hG hfG hi hj hij hl hr
    obtain ⟨z, hz, hzi, hzj, -⟩ := exists_avoid i j i
    have h2 := branch z hz (fun x y hxy => by
      rw [xor_value hwf hG hfG (Or.inl ⟨hl, hr⟩) x, xor_value hwf hG hfG (Or.inl ⟨hl, hr⟩) y,
        hxy i (Ne.symm hzi), hxy j (Ne.symm hzj)])
    omega
  · exact chain k' i (Or.inr ⟨hl, hr⟩)
  · exact chain k j (Or.inl ⟨hl, hr⟩)
  · exfalso
    have hkk : k ≠ k' := fun h => hnd (by rw [hl, hr, h])
    obtain ⟨hkG, ⟨s1, hf1⟩, hn1, _⟩ := gate_op k (Or.inl hl)
    obtain ⟨hk'G, ⟨s2, hf2⟩, hn2, _⟩ := gate_op k' (Or.inr hr)
    exact hone k k' (by omega) (by omega) hkk s1 s2 hf1 hf2 hn1 hn2

theorem exists_two_free {c d e : Nat} (hc : c < 5) (hd : d < 5) (he : e < 5) :
    ∃ f1 f2, f1 < 5 ∧ f2 < 5 ∧ f1 ≠ f2 ∧ f1 ≠ c ∧ f1 ≠ d ∧ f1 ≠ e ∧ f2 ≠ c ∧ f2 ≠ d ∧
      f2 ≠ e := by
  have : (0 ≠ c ∧ 0 ≠ d ∧ 0 ≠ e ∧ 1 ≠ c ∧ 1 ≠ d ∧ 1 ≠ e) ∨
      (0 ≠ c ∧ 0 ≠ d ∧ 0 ≠ e ∧ 2 ≠ c ∧ 2 ≠ d ∧ 2 ≠ e) ∨
      (0 ≠ c ∧ 0 ≠ d ∧ 0 ≠ e ∧ 3 ≠ c ∧ 3 ≠ d ∧ 3 ≠ e) ∨
      (0 ≠ c ∧ 0 ≠ d ∧ 0 ≠ e ∧ 4 ≠ c ∧ 4 ≠ d ∧ 4 ≠ e) ∨
      (1 ≠ c ∧ 1 ≠ d ∧ 1 ≠ e ∧ 2 ≠ c ∧ 2 ≠ d ∧ 2 ≠ e) ∨
      (1 ≠ c ∧ 1 ≠ d ∧ 1 ≠ e ∧ 3 ≠ c ∧ 3 ≠ d ∧ 3 ≠ e) ∨
      (1 ≠ c ∧ 1 ≠ d ∧ 1 ≠ e ∧ 4 ≠ c ∧ 4 ≠ d ∧ 4 ≠ e) ∨
      (2 ≠ c ∧ 2 ≠ d ∧ 2 ≠ e ∧ 3 ≠ c ∧ 3 ≠ d ∧ 3 ≠ e) ∨
      (2 ≠ c ∧ 2 ≠ d ∧ 2 ≠ e ∧ 4 ≠ c ∧ 4 ≠ d ∧ 4 ≠ e) ∨
      (3 ≠ c ∧ 3 ≠ d ∧ 3 ≠ e ∧ 4 ≠ c ∧ 4 ≠ d ∧ 4 ≠ e) := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h
  · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  · exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  · exact ⟨0, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  · exact ⟨0, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  · exact ⟨1, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  · exact ⟨1, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  · exact ⟨2, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  · exact ⟨2, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  · exact ⟨3, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩

/-- `MOD₃^{5,r}` takes the value 1 with any three inputs fixed: the two other
inputs carry weights `w, w + 1, w + 2`. -/
theorem MOD35_true_at3 (r : Nat) {c d e : Nat} (hc : c < 5) (hd : d < 5) (he : e < 5)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) (vc vd ve : Bool) :
    ∃ x : Nat → Bool, x c = vc ∧ x d = vd ∧ x e = ve ∧ MOD 3 r 5 x = true := by
  obtain ⟨f1, f2, hf1, hf2, h12, h1c, h1d, h1e, h2c, h2d, h2e⟩ := exists_two_free hc hd he
  let y0 : Nat → Bool := upd (upd (upd (fun _ => false) c vc) d vd) e ve
  let y1 : Nat → Bool := upd y0 f1 true
  let y2 : Nat → Bool := upd y1 f2 true
  have hy0c : y0 c = vc := by simp [y0, upd, hcd, hce]
  have hy0d : y0 d = vd := by simp [y0, upd, hde]
  have hy0e : y0 e = ve := by simp [y0, upd]
  have hy1 : ∀ i, i ≠ f1 → y1 i = y0 i := fun i hi => by simp [y1, upd, hi]
  have hy2 : ∀ i, i ≠ f2 → y2 i = y1 i := fun i hi => by simp [y2, upd, hi]
  have hp1 : popcountBelow 5 y1 = popcountBelow 5 y0 + 1 := by
    have h := popcountBelow_upd_lt 5 f1 hf1 true y0
    have : y0 f1 = false := by simp [y0, upd, h1c, h1d, h1e]
    rw [this] at h
    simpa using h
  have hp2 : popcountBelow 5 y2 = popcountBelow 5 y1 + 1 := by
    have h := popcountBelow_upd_lt 5 f2 hf2 true y1
    have : y1 f2 = false := by rw [hy1 f2 (Ne.symm h12)]; simp [y0, upd, h2c, h2d, h2e]
    rw [this] at h
    simpa using h
  have hres : popcountBelow 5 y0 % 3 = r % 3 ∨ popcountBelow 5 y1 % 3 = r % 3 ∨
      popcountBelow 5 y2 % 3 = r % 3 := by omega
  rcases hres with h | h | h
  · exact ⟨y0, hy0c, hy0d, hy0e, by simp [MOD, h]⟩
  · exact ⟨y1, by rw [hy1 c (Ne.symm h1c)]; exact hy0c, by rw [hy1 d (Ne.symm h1d)]; exact hy0d,
      by rw [hy1 e (Ne.symm h1e)]; exact hy0e, by simp [MOD, h]⟩
  · exact ⟨y2, by rw [hy2 c (Ne.symm h2c), hy1 c (Ne.symm h1c)]; exact hy0c,
      by rw [hy2 d (Ne.symm h2d), hy1 d (Ne.symm h1d)]; exact hy0d,
      by rw [hy2 e (Ne.symm h2e), hy1 e (Ne.symm h1e)]; exact hy0e, by simp [MOD, h]⟩

/-- **Blocked by a gate on three inputs**: `input_blocker_false` when the
blocker takes the blocking value whenever three inputs take given values. -/
theorem input_blocker3_false (r : Nat) {C : Circuit} (hwf : WFFrom 0 C)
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
    (hSu : ¬ S u) (hlast : ¬ S (C.length - 1)) {c d e : Nat} (hc : c < 5) (hd : d < 5)
    (he : e < 5) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) (vc vd ve : Bool)
    (hval : ∀ x, x c = vc → x d = vd → x e = ve → (runCircuitAux x [] C).getD u false = bb) :
    False := by
  obtain ⟨x, hxc, hxd, hxe, hmod⟩ := MOD35_true_at3 r hc hd he hcd hce hde vc vd ve
  have h0 := KnuthOutputGuard.chain_blocked_zero 5 r C hwf hcomp z hz S M hM a b cc bb hfn
    (.gate u) hbb hin hS (fun h => Wire.noConfusion h) (fun k hk => by cases hk; exact hSu)
    hlast x (hval x hxc hxd hxe)
  rw [hmod] at h0
  cases h0

/-- **Pair fixation with a dead subtree** (`disjoint_fix_last` generalized).
`Q` reads inputs `3, 4` and feeds the AND `H`; `x₄ = 1, x₃ = 0` gives `Q` the
value blocking `H` (`input_xor_reader_not_blocked`). `H` and the gates `Dead`,
read only inside `H :: Dead`, are constified; `Q`, the readers `Rd` of the fixed
inputs and the exit of the constant chain from `H` degenerate. Six deletions
meet `K(5,r) - K(3,r+2) = 6`. -/
theorem fix_pair_dead (r : Nat) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hno : ¬ MenuWitness 5 r C) {Q H : Nat}
    (hQ : Q < C.length) {sQ : Bool} (hfQ : (C.getD Q GATE_DEFAULT).fn = .xorLike sQ)
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) 3 4)
    (hH : H < C.length) {α β γ : Bool} (hfH : (C.getD H GATE_DEFAULT).fn = .andLike α β γ)
    (hHQ : (C.getD H GATE_DEFAULT).lhs = .gate Q ∨ (C.getD H GATE_DEFAULT).rhs = .gate Q)
    (Dead : List Nat) (hDlt : ∀ p ∈ Dead, p < H)
    (hDread : ∀ p ∈ Dead, ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) p = true →
      t = H ∨ t ∈ Dead)
    (Rd : List Nat) (hRd : ∀ q ∈ Rd, q < C.length ∧
      (((C.getD q GATE_DEFAULT).lhs = .inp 3 ∨ (C.getD q GATE_DEFAULT).rhs = .inp 3) ∨
        ((C.getD q GATE_DEFAULT).lhs = .inp 4 ∨ (C.getD q GATE_DEFAULT).rhs = .inp 4)))
    (hnd : ((H :: Dead) ++ (Q :: Rd)).Nodup) (hcount : 3 ≤ Dead.length + Rd.length) :
    False := by
  have hwf := hmin.wf
  have hQH : Q < H := gate_operand_lt hwf hH hHQ
  obtain ⟨bb, hbb⟩ : ∃ bb, ((C.getD H GATE_DEFAULT).lhs = .gate Q ∧ bb = α) ∨
      ((C.getD H GATE_DEFAULT).rhs = .gate Q ∧ bb = β) := by
    rcases hHQ with h | h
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
  let val : Nat → Bool := fun _ => γ
  have hP : KnuthConstify.Admissible (H :: Dead) val c1 := by
    intro p hp
    rcases List.mem_cons.mp hp with hp | hp
    · rw [hp]
      exact Or.inl hvH
    · refine Or.inr (fun q hq hread => ?_)
      have hqC : q < C.length := by omega
      have hq' : refsGateB (c1.getD q GATE_DEFAULT) p = true := by
        rw [getD_eq_get_of_lt c1 q hq]
        exact refs_of_reads hread
      rw [fix2_refsGateB true false hqC] at hq'
      rcases hDread p hp q hqC hq' with h | h
      · rw [h]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
  have hHnot : ∀ t, H < t → t ∉ H :: Dead := by
    intro t ht hmem
    rcases List.mem_cons.mp hmem with h | h
    · omega
    · have := hDlt t h
      omega
  have hkeep : KnuthConstify.Keep (H :: Dead) val c1 k' := by
    by_cases hk'H : k' = H
    · right
      intro x
      rw [hk'H]
      exact hvH x
    · left
      exact hHnot k' (by omega)
  obtain ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd
  have hnP : ∀ q, q ∈ Q :: Rd → q ∉ H :: Dead := fun q hq hq' => hdisj q hq' q hq rfl
  have hQ3 : refsInpB (C.getD Q GATE_DEFAULT) 3 = true := refsInpB_of_reads hQr.reads_left
  have hQE : Q ≠ E := fun he => by rw [he, hE3] at hQ3; cases hQ3
  have hRdE : ∀ q ∈ Rd, q ≠ E := by
    intro q hq he
    obtain ⟨_, hqr⟩ := hRd q hq
    rw [he] at hqr
    rcases hqr with h | h
    · have := refsInpB_of_reads h
      rw [hE3] at this
      cases this
    · have := refsInpB_of_reads h
      rw [hE4] at this
      cases this
  have hK : knuthK (3 + 2) r ≤ 6 + knuthK 3 (r + 2 * bn true + 2 * bn false) := by
    have e1 : bn true = 1 := rfl
    have e0 : bn false = 0 := rfl
    rw [e1, e0]
    unfold knuthK knuthDelta
    split <;> split <;> omega
  refine hno (KnuthPairRestrict.fix2_constify_witness (k := 3) (by omega) hwf hmin.computes
    true false (H :: Dead) val hP (fun p hp => ?_) (by omega)
    (Or.inl (hHnot _ (by omega))) (Q :: Rd ++ [E]) ?_ (fun q hq => ?_) ?_)
  · rcases List.mem_cons.mp hp with h | h
    · omega
    · have := hDlt p h
      omega
  · have happ : (H :: Dead) ++ (Q :: Rd ++ [E]) = ((H :: Dead) ++ (Q :: Rd)) ++ [E] := by
      simp
    rw [happ]
    refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    rw [hb] at hab
    rw [hab] at ha
    rcases List.mem_append.mp ha with h | h
    · exact hHnot E (by omega) h
    · rcases List.mem_cons.mp h with h | h
      · exact hQE h.symm
      · exact hRdE E h rfl
  · rcases List.mem_append.mp hq with h | h
    · rcases List.mem_cons.mp h with h' | h'
      · rw [h']
        exact ⟨hQ, KnuthConstify.constify_degen_const val hwf1 (by omega)
          (hnP Q List.mem_cons_self)
          (fix2_const_operand true false hQ (Or.inl rfl) hQr.reads_left)⟩
      · obtain ⟨hql, hqr⟩ := hRd q h'
        refine ⟨hql, KnuthConstify.constify_degen_const val hwf1 (by omega)
          (hnP q (List.mem_cons_of_mem _ h')) ?_⟩
        rcases hqr with h3 | h4
        · exact fix2_const_operand true false hql (Or.inl rfl) h3
        · exact fix2_const_operand true false hql (Or.inr rfl) h4
    · rw [List.mem_singleton] at h
      rw [h]
      refine ⟨hE, constify_degen_reads_const hwf1 hP (by omega) hkeep hv' (by omega)
        (hHnot E (by omega)) ?_⟩
      have := fix2_refsGateB true false hE k'
      rw [hEk'] at this
      rw [← getD_eq_get_of_lt c1 E (by omega)]
      exact reads_of_refsGateB this
  · simp only [List.length_cons, List.length_append, List.length_nil]
    omega

/-- A non-feeding private XOR up to the first gate reads two inputs: a gate
operand would be a second non-feeding XOR. -/
theorem nonfeeding_inputs (r : Nat) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 5) C)
    (hone : OneNonfeeding C) {G Q : Nat} (hfirst : ∀ k, k < G → PrivXor C k) (hQ : Q < C.length)
    (hQG : Q ≤ G) {sQ : Bool} (hfQ : (C.getD Q GATE_DEFAULT).fn = .xorLike sQ)
    (hnQ : ¬ AndRead C Q) :
    ∃ c d, KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) c d ∧ c < 5 ∧ d < 5 ∧ c ≠ d := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 5 (by omega)
  have hnd := no_duplicate_operand_of_lengthMinimal hmin hprof hQ
  rw [← getD_ops hQ] at hnd
  have no_gate : ∀ k, ((C.getD Q GATE_DEFAULT).lhs = .gate k ∨
      (C.getD Q GATE_DEFAULT).rhs = .gate k) → False := by
    intro k hk
    obtain ⟨hkQ, ⟨sk, hfk⟩, honly⟩ := operand_first hwf hfirst hQ hQG hk
    exact hone Q k hQ (by omega) (by omega) sQ sk hfQ hfk hnQ
      (not_andRead_of_xor_reader hfQ honly)
  obtain ⟨hwl, hwr⟩ := wire_cases r hmin hQ
  rcases hwl with ⟨c, hl, hc⟩ | ⟨k, hl⟩
  · rcases hwr with ⟨d, hr, hd⟩ | ⟨k, hr⟩
    · exact ⟨c, d, Or.inl ⟨hl, hr⟩, hc, hd, fun h => hnd (by rw [hl, hr, h])⟩
    · exact (no_gate k (Or.inr hr)).elim
  · exact (no_gate k (Or.inl hl)).elim

/-- **Gate operands of the first gate**: an input XOR, or an XOR of an input
and a non-feeding input XOR read only by it. -/
theorem xor_shape (r : Nat) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 5) C)
    (hone : OneNonfeeding C) {G k : Nat} (hfirst : ∀ k, k < G → PrivXor C k)
    (hk : k < C.length) (hkG : k < G) {sk : Bool}
    (hfk : (C.getD k GATE_DEFAULT).fn = .xorLike sk) :
    (∃ a b, KnuthMixedReaders.ReadsPair (C.getD k GATE_DEFAULT) a b ∧ a < 5 ∧ b < 5 ∧ a ≠ b) ∨
    (∃ Q e c d, (((C.getD k GATE_DEFAULT).lhs = .gate Q ∧ (C.getD k GATE_DEFAULT).rhs = .inp e) ∨
        ((C.getD k GATE_DEFAULT).lhs = .inp e ∧ (C.getD k GATE_DEFAULT).rhs = .gate Q)) ∧
      e < 5 ∧ Q < C.length ∧ (∃ s, (C.getD Q GATE_DEFAULT).fn = .xorLike s) ∧
      (∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = k) ∧
      ¬ AndRead C Q ∧ KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) c d ∧
      c < 5 ∧ d < 5 ∧ c ≠ d) := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 5 (by omega)
  have hnd := no_duplicate_operand_of_lengthMinimal hmin hprof hk
  rw [← getD_ops hk] at hnd
  have sub : ∀ Q, ((C.getD k GATE_DEFAULT).lhs = .gate Q ∨
      (C.getD k GATE_DEFAULT).rhs = .gate Q) →
      Q < C.length ∧ (∃ s, (C.getD Q GATE_DEFAULT).fn = .xorLike s) ∧
      (∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = k) ∧
      ¬ AndRead C Q ∧ ∃ c d, KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) c d ∧
        c < 5 ∧ d < 5 ∧ c ≠ d := by
    intro Q hQ
    obtain ⟨hQk, ⟨sQ, hfQ⟩, honly⟩ := operand_first hwf hfirst hk (by omega) hQ
    have hnQ := not_andRead_of_xor_reader hfk honly
    exact ⟨by omega, ⟨sQ, hfQ⟩, honly, hnQ,
      nonfeeding_inputs r hmin hone hfirst (by omega) (by omega) hfQ hnQ⟩
  obtain ⟨hwl, hwr⟩ := wire_cases r hmin hk
  rcases hwl with ⟨a, hl, ha⟩ | ⟨Q, hl⟩ <;> rcases hwr with ⟨b, hr, hb⟩ | ⟨Q', hr⟩
  · exact Or.inl ⟨a, b, Or.inl ⟨hl, hr⟩, ha, hb, fun h => hnd (by rw [hl, hr, h])⟩
  · obtain ⟨hQ', hxQ, honly, hnQ, c, d, hcd⟩ := sub Q' (Or.inr hr)
    exact Or.inr ⟨Q', a, c, d, Or.inr ⟨hl, hr⟩, ha, hQ', hxQ, honly, hnQ, hcd⟩
  · obtain ⟨hQ', hxQ, honly, hnQ, c, d, hcd⟩ := sub Q (Or.inl hl)
    exact Or.inr ⟨Q, b, c, d, Or.inl ⟨hl, hr⟩, hb, hQ', hxQ, honly, hnQ, hcd⟩
  · exfalso
    have hQQ : Q ≠ Q' := fun h => hnd (by rw [hl, hr, h])
    obtain ⟨hQl, ⟨s1, hf1⟩, _, hn1, _⟩ := sub Q (Or.inl hl)
    obtain ⟨hQl', ⟨s2, hf2⟩, _, hn2, _⟩ := sub Q' (Or.inr hr)
    exact hone Q Q' hQl hQl' hQQ s1 s2 hf1 hf2 hn1 hn2

theorem nodup_five {G R Q L S : Nat} (h1 : G ≠ R) (h2 : G ≠ Q) (h3 : G ≠ L) (h4 : G ≠ S)
    (h5 : R ≠ Q) (h6 : R ≠ L) (h7 : R ≠ S) (h8 : Q ≠ L) (h9 : Q ≠ S) (h10 : L ≠ S) :
    ((G :: [R, Q]) ++ (L :: [S])).Nodup := by
  show [G, R, Q, L, S].Nodup
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- Trees on two and three leaves under one AND gate `G`: the private input XOR
`L` on `a, b`, and the private XOR `R` of the input `e` and the private input
XOR `Q` on `c, d`. -/
structure Pair23 (C : Circuit) (G L R Q a b c d e : Nat) : Prop where
  hG : G < C.length
  andG : ∃ α β γ, (C.getD G GATE_DEFAULT).fn = .andLike α β γ
  opsG : ((C.getD G GATE_DEFAULT).lhs = .gate L ∧ (C.getD G GATE_DEFAULT).rhs = .gate R) ∨
    ((C.getD G GATE_DEFAULT).lhs = .gate R ∧ (C.getD G GATE_DEFAULT).rhs = .gate L)
  hL : L < C.length
  xorL : ∃ s, (C.getD L GATE_DEFAULT).fn = .xorLike s
  readsL : KnuthMixedReaders.ReadsPair (C.getD L GATE_DEFAULT) a b
  onlyL : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) L = true → t = G
  hR : R < C.length
  xorR : ∃ s, (C.getD R GATE_DEFAULT).fn = .xorLike s
  opsR : ((C.getD R GATE_DEFAULT).lhs = .gate Q ∧ (C.getD R GATE_DEFAULT).rhs = .inp e) ∨
    ((C.getD R GATE_DEFAULT).lhs = .inp e ∧ (C.getD R GATE_DEFAULT).rhs = .gate Q)
  onlyR : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) R = true → t = G
  hQ : Q < C.length
  xorQ : ∃ s, (C.getD Q GATE_DEFAULT).fn = .xorLike s
  readsQ : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) c d
  onlyQ : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = R
  ha : a < 5
  hb : b < 5
  hc : c < 5
  hd : d < 5
  he : e < 5
  hab : a ≠ b
  hcd : c ≠ d

/-- **Two shared leaves.** If `R = L ⊕ x_f ⊕ k` as functions, the AND `G` over
`L, R` is one AND gate on `L` and `x_f` (`and_shear`); replacing it leaves `R`
and its private child `Q` dead, a circuit two gates shorter. -/
theorem shared_two_false (r : Nat) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 5) C)
    {G L R Q f : Nat} (hG : G < C.length) {α β γ : Bool}
    (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ)
    (hops : ((C.getD G GATE_DEFAULT).lhs = .gate L ∧ (C.getD G GATE_DEFAULT).rhs = .gate R) ∨
      ((C.getD G GATE_DEFAULT).lhs = .gate R ∧ (C.getD G GATE_DEFAULT).rhs = .gate L))
    (hLG : L < G) (hRG : R < G) (hQR : Q < R) (hLR : L ≠ R) (hLQ : L ≠ Q)
    (honlyR : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) R = true → t = G)
    (honlyQ : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = R)
    {k : Bool} (hRv : ∀ x, (runCircuitAux x [] C).getD R false =
      xor (xor ((runCircuitAux x [] C).getD L false) (x f)) k) : False := by
  have hwf := hmin.wf
  obtain ⟨p, q, hGv⟩ : ∃ p q : Bool, ∀ x, (runCircuitAux x [] C).getD G false =
      xor (and (xor ((runCircuitAux x [] C).getD L false) p)
        (xor ((runCircuitAux x [] C).getD R false) q)) γ := by
    rcases hops with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨α, β, fun x => by rw [gate_value hwf hG x, hfG, h1, h2]; rfl⟩
    · refine ⟨β, α, fun x => ?_⟩
      rw [gate_value hwf hG x, hfG, h1, h2]
      show xor (and (xor ((runCircuitAux x [] C).getD R false) α)
        (xor ((runCircuitAux x [] C).getD L false) β)) γ = _
      rw [Bool.and_comm]
  let G' : GateDef := { fn := .andLike p (!(xor p (xor k q))) γ, lhs := .gate L, rhs := .inp f }
  have hval : ∀ x : Nat → Bool, evalGate G'.fn (getWire x (runCircuitAux x [] C) G'.lhs)
      (getWire x (runCircuitAux x [] C) G'.rhs) = (runCircuitAux x [] C).getD G false := by
    intro x
    show evalGate (.andLike p (!(xor p (xor k q))) γ) ((runCircuitAux x [] C).getD L false)
      (x f) = _
    rw [and_shear, hGv x, hRv x]
    cases (runCircuitAux x [] C).getD L false <;> cases x f <;> cases k <;> cases q <;>
      cases p <;> rfl
  have hlen' : (L4R3ReplaceGateAt.replaceGateAt G G' C).length = C.length :=
    L4R3ReplaceGateAt.replaceGateAt_length C G G'
  have hwf' : WFFrom 0 (L4R3ReplaceGateAt.replaceGateAt G G' C) :=
    L4R3ReplaceGateAt.WF_replaceGateAt C hwf G G' hLG trivial
  have hcomp' : ∀ x, circuitOutput (L4R3ReplaceGateAt.replaceGateAt G G' C) x = MOD 3 r 5 x := by
    intro x
    rw [L4R3ReplaceGateAt.circuitOutput_replaceGateAt C hwf G hG G' hLG trivial
      (fun z => (hval z).trans (gate_value hwf hG z)) x, hmin.computes]
  have hget' : ∀ t, t < C.length → t ≠ G →
      (L4R3ReplaceGateAt.replaceGateAt G G' C).getD t GATE_DEFAULT = C.getD t GATE_DEFAULT :=
    fun t ht htG => by rw [replaceGateAt_getD C G G' t ht, ite_eq_right htG]
  have hP : KnuthConstify.Admissible [R, Q] (fun _ => false)
      (L4R3ReplaceGateAt.replaceGateAt G G' C) := by
    intro p0 hp0
    right
    intro t ht hread
    have htC : t < C.length := by omega
    have hr : refsGateB ((L4R3ReplaceGateAt.replaceGateAt G G' C).getD t GATE_DEFAULT) p0 =
        true := by
      rw [getD_eq_get_of_lt _ t ht]
      exact refs_of_reads hread
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp0 ⊢
    by_cases htG : t = G
    · exfalso
      rw [htG, replaceGateAt_getD C G G' G hG, ite_eq_left rfl] at hr
      rcases reads_of_refsGateB hr with h | h
      · have h' : Wire.gate L = Wire.gate p0 := h
        injection h' with h''
        rcases hp0 with rfl | rfl
        · exact hLR h''
        · exact hLQ h''
      · have h' : Wire.inp f = Wire.gate p0 := h
        cases h'
    · rw [hget' t htC htG] at hr
      rcases hp0 with rfl | rfl
      · exact absurd (honlyR t htC hr) htG
      · exact Or.inl (honlyQ t htC hr)
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ := KnuthConstify.shorten_constify
    (MOD3_not_const _ 5 (by omega)) (MOD3_not_proj _ 5 (by omega)) hwf' hcomp' [R, Q]
    (fun _ => false) hP
    (fun p0 hp0 => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp0; omega)
    (by omega) (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) []
    (by simp; omega) (fun q0 hq0 => by simp at hq0)
  have := hmin.minimal d hdwf hdcomp
  simp only [List.length_cons, List.length_nil] at hdlen
  omega

/-- **Trees on two and three leaves under one AND** (§8.1, `k = 2`, `ℓ = 3`).
A leaf of `L` outside the leaves of `R` is read twice (`input_blocker3_false`:
`R` is a parity of three inputs), and fixing the pair of `L` kills `G`, the
dead `R, Q`, `L`, the leaf's second reader and an exit (`fix_pair_dead`). If
both leaves of `L` are leaves of `R`, then `R = L ⊕ x_f` up to a constant
(`shared_two_false`). -/
theorem pair23_false (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) {G L R Q a b c d e : Nat}
    (h : Pair23 C G L R Q a b c d e) : False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 5 (by omega)
  have hno := KnuthMixedReaders.five_no_menu r hδ hlen
  have hGl := h.hG
  have hLl := h.hL
  have hRl := h.hR
  have hQl := h.hQ
  obtain ⟨α, β, γ, hfG⟩ := h.andG
  obtain ⟨sL, hfL⟩ := h.xorL
  obtain ⟨sR, hfR⟩ := h.xorR
  obtain ⟨sQ, hfQ⟩ := h.xorQ
  have hGL : (C.getD G GATE_DEFAULT).lhs = .gate L ∨ (C.getD G GATE_DEFAULT).rhs = .gate L := by
    rcases h.opsG with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hGR : (C.getD G GATE_DEFAULT).lhs = .gate R ∨ (C.getD G GATE_DEFAULT).rhs = .gate R := by
    rcases h.opsG with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr h2
    · exact Or.inl h1
  have hRQ : (C.getD R GATE_DEFAULT).lhs = .gate Q ∨ (C.getD R GATE_DEFAULT).rhs = .gate Q := by
    rcases h.opsR with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hLG : L < G := gate_operand_lt hwf h.hG hGL
  have hRG : R < G := gate_operand_lt hwf h.hG hGR
  have hQR : Q < R := gate_operand_lt hwf h.hR hRQ
  have hLR : L ≠ R := by
    have hnd := no_duplicate_operand_of_lengthMinimal hmin hprof h.hG
    rw [← getD_ops h.hG] at hnd
    intro he'
    apply hnd
    rcases h.opsG with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, he']
  have hLQ : L ≠ Q := by
    intro he'
    have := h.onlyQ G h.hG (by rw [← he']; exact refs_of_reads hGL)
    omega
  have hQv : ∀ x, (runCircuitAux x [] C).getD Q false = xor (xor (x c) (x d)) sQ :=
    fun x => xor_value hwf h.hQ hfQ h.readsQ x
  have hRv : ∀ x, (runCircuitAux x [] C).getD R false =
      xor (xor (xor (xor (x c) (x d)) sQ) (x e)) sR := by
    intro x
    rw [gate_value hwf h.hR x, hfR]
    rcases h.opsR with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [getWire] <;>
      rw [hQv x]
    · rfl
    · show xor (xor (x e) _) sR = _
      rw [Bool.xor_comm (x e)]
  have hce : c ≠ e := by
    intro he'
    apply no_DegenAllX_of_lengthMinimal hmin hprof h.hR
    refine Or.inr ⟨.inp d, xor sQ sR, (fun k hk => by cases hk), (fun hk => by cases hk),
      fun x => ?_⟩
    rw [hRv x, ← he']
    show _ = xor (x d) (xor sQ sR)
    cases x c <;> cases x d <;> cases sQ <;> cases sR <;> rfl
  have hde : d ≠ e := by
    intro he'
    apply no_DegenAllX_of_lengthMinimal hmin hprof h.hR
    refine Or.inr ⟨.inp c, xor sQ sR, (fun k hk => by cases hk), (fun hk => by cases hk),
      fun x => ?_⟩
    rw [hRv x, ← he']
    show _ = xor (x c) (xor sQ sR)
    cases x c <;> cases x d <;> cases sQ <;> cases sR <;> rfl
  by_cases hout : (a ≠ c ∧ a ≠ d ∧ a ≠ e) ∨ (b ≠ c ∧ b ≠ d ∧ b ≠ e)
  · obtain ⟨ℓ, ℓ', hℓ, hℓ', hℓℓ', hLr, hℓc, hℓd, hℓe⟩ : ∃ ℓ ℓ', ℓ < 5 ∧ ℓ' < 5 ∧ ℓ ≠ ℓ' ∧
        KnuthMixedReaders.ReadsPair (C.getD L GATE_DEFAULT) ℓ' ℓ ∧ ℓ ≠ c ∧ ℓ ≠ d ∧ ℓ ≠ e := by
      rcases hout with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact ⟨a, b, h.ha, h.hb, h.hab, h.readsL.symm, h1, h2, h3⟩
      · exact ⟨b, a, h.hb, h.ha, Ne.symm h.hab, h.readsL, h1, h2, h3⟩
    -- The leaf `ℓ` is read twice: read once, it would be blocked by `R`.
    have hℓ2 : inpOutDeg C ℓ = 2 := by
      rcases (KnuthFiveLower.counterexample_structure r hδ C hmin hlen).2.2.2.2.1 ℓ hℓ with
        h1 | h2
      · exfalso
        obtain ⟨bb, hbb⟩ : ∃ bb, ((C.getD G GATE_DEFAULT).lhs = .gate R ∧ bb = α) ∨
            ((C.getD G GATE_DEFAULT).rhs = .gate R ∧ bb = β) := by
          rcases h.opsG with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ⟨β, Or.inr ⟨h2, rfl⟩⟩
          · exact ⟨α, Or.inl ⟨h1, rfl⟩⟩
        refine input_blocker3_false r hwf hmin.computes ℓ hℓ (fun q => q = L) G h.hG α β γ bb
          hfG R hbb (fun q hq hread => ?_) (fun q s hq hs hread => ?_)
          (fun he' => hLR (Eq.symm he')) (by show ¬ (C.length - 1 = L); omega) h.hc h.hd h.he
          h.hcd hce hde (xor (xor bb sQ) sR) false false (fun x hxc hxd hxe => ?_)
        · left
          apply Classical.byContradiction
          intro hqL
          have := KnuthInputAND.only_reader_getD h1 h.hL hLr.symm.reads_left q hq hqL
          rw [refsInpB_of_reads hread] at this
          cases this
        · right
          have hs' : s = L := hs
          rw [hs'] at hread
          exact h.onlyL q hq (refs_of_reads hread)
        · rw [hRv x, hxc, hxd, hxe]
          cases bb <;> cases sQ <;> cases sR <;> rfl
      · exact h2
    obtain ⟨S, hS, hSL, hSr⟩ :=
      KnuthInputAND.other_input_reader (p := L) (by omega : 2 ≤ inpOutDeg C ℓ)
    rw [← getD_ops hS] at hSr
    have hGS : G ≠ S := by
      intro he'
      rw [← he'] at hSr
      rcases h.opsG with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hSr with h' | h'
      · rw [h1] at h'; cases h'
      · rw [h2] at h'; cases h'
      · rw [h1] at h'; cases h'
      · rw [h2] at h'; cases h'
    have hRS : R ≠ S := by
      intro he'
      rw [← he'] at hSr
      rcases h.opsR with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hSr with h' | h'
      · rw [h1] at h'; cases h'
      · rw [h2] at h'; cases h'; exact hℓe rfl
      · rw [h1] at h'; cases h'; exact hℓe rfl
      · rw [h2] at h'; cases h'
    have hQS : Q ≠ S := by
      intro he'
      rw [← he'] at hSr
      rcases reads_mem_pair h.readsQ hSr with h1 | h1
      · exact hℓc h1
      · exact hℓd h1
    obtain ⟨σ, D, dmin, dlen, dback, hσ3, hσ4, dget⟩ :=
      KnuthMixedReaders.exists_pair_last (k := 3) hmin (by omega : ℓ' < 3 + 2)
        (by omega : ℓ < 3 + 2) (Ne.symm hℓℓ')
    have hgetD : ∀ p, p < C.length →
        D.getD p GATE_DEFAULT = relabelGate σ (C.getD p GATE_DEFAULT) := by
      intro p hp
      rw [getD_eq_get_of_lt D p (by omega), getD_eq_get_of_lt C p hp, dget p hp (by omega)]
    refine fix_pair_dead r dmin (fun hw => hno (dback hw)) (Q := L) (H := G) (by omega)
      (by rw [hgetD L h.hL]; exact hfL) ?_ (by omega) (by rw [hgetD G h.hG]; exact hfG) ?_
      [R, Q] ?_ ?_ [S] ?_ ?_ (by simp)
    · rw [hgetD L h.hL]
      have := hLr.relabel σ
      rwa [hσ3, hσ4] at this
    · rw [hgetD G h.hG]
      rcases hGL with h1 | h1
      · left
        show relabelWire σ _ = _
        rw [h1]
        rfl
      · right
        show relabelWire σ _ = _
        rw [h1]
        rfl
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      omega
    · intro p hp t ht hr
      have htC : t < C.length := by omega
      rw [hgetD t htC, refsGateB_relabelGate] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with rfl | rfl
      · exact Or.inl (h.onlyR t htC hr)
      · exact Or.inr (Or.inl (h.onlyQ t htC hr))
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [hq]
      refine ⟨by omega, Or.inr ?_⟩
      rw [hgetD S hS]
      exact KnuthMixedReaders.relabel_reads_inp hσ4 hSr
    · exact nodup_five (by omega) (by omega) (by omega) hGS (by omega) (Ne.symm hLR) hRS
        (Ne.symm hLQ) hQS (Ne.symm hSL)
  · have hpairs : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
      rintro (⟨hac, hbd⟩ | ⟨had, hbc⟩)
      · refine KnuthMixedReaders.five_pair_readers_false r hδ C hmin hlen h.hc h.hd h.hcd h.hL
          h.hQ hLQ ?_ (by rw [← getD_ops h.hQ]; exact h.readsQ)
        rw [← getD_ops h.hL, ← hac, ← hbd]
        exact h.readsL
      · refine KnuthMixedReaders.five_pair_readers_false r hδ C hmin hlen h.hc h.hd h.hcd h.hL
          h.hQ hLQ ?_ (by rw [← getD_ops h.hQ]; exact h.readsQ)
        rw [← getD_ops h.hL, ← hbc, ← had]
        exact h.readsL.symm
    have hLv : ∀ x, (runCircuitAux x [] C).getD L false = xor (xor (x a) (x b)) sL :=
      fun x => xor_value hwf h.hL hfL h.readsL x
    have ha' : a = c ∨ a = d ∨ a = e := by omega
    have hb' : b = c ∨ b = d ∨ b = e := by omega
    obtain ⟨f, hRv'⟩ : ∃ f, ∀ x, (runCircuitAux x [] C).getD R false =
        xor (xor ((runCircuitAux x [] C).getD L false) (x f)) (xor (xor sL sQ) sR) := by
      rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb'
      · exact absurd (ha'.trans hb'.symm) h.hab
      · exact absurd (Or.inl ⟨ha', hb'⟩) hpairs
      · refine ⟨d, fun x => ?_⟩
        rw [hRv x, hLv x, ha', hb']
        cases x c <;> cases x d <;> cases x e <;> cases sL <;> cases sQ <;> cases sR <;> rfl
      · exact absurd (Or.inr ⟨ha', hb'⟩) hpairs
      · exact absurd (ha'.trans hb'.symm) h.hab
      · refine ⟨c, fun x => ?_⟩
        rw [hRv x, hLv x, ha', hb']
        cases x c <;> cases x d <;> cases x e <;> cases sL <;> cases sQ <;> cases sR <;> rfl
      · refine ⟨d, fun x => ?_⟩
        rw [hRv x, hLv x, ha', hb']
        cases x c <;> cases x d <;> cases x e <;> cases sL <;> cases sQ <;> cases sR <;> rfl
      · refine ⟨c, fun x => ?_⟩
        rw [hRv x, hLv x, ha', hb']
        cases x c <;> cases x d <;> cases x e <;> cases sL <;> cases sQ <;> cases sR <;> rfl
      · exact absurd (ha'.trans hb'.symm) h.hab
    exact shared_two_false r hmin h.hG hfG h.opsG hLG hRG hQR hLR hLQ h.onlyR h.onlyQ hRv'

/-- **An AND first gate** is impossible: its operands are private XOR gates (an
input operand makes it `mv`, whose gate operand branches), two input XORs
(`no_intersecting_pair`, `no_disjoint_pair`), or an input XOR and a chain
(`pair23_false`). -/
theorem first_and (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) (hnoAND : NoInputAnd C)
    (hone : OneNonfeeding C) {v mv : Nat} (hv : v < 5) (hdegv : inpOutDeg C v = 2)
    (hport : ∀ g i, g < C.length → ∀ a b cc : Bool,
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      ((C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) →
      i = v ∧ g = mv)
    {G : Nat} (hG : G < C.length) (hfirst : ∀ k, k < G → PrivXor C k) {α β γ : Bool}
    (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ) : False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 5 (by omega)
  have hnd := no_duplicate_operand_of_lengthMinimal hmin hprof hG
  rw [← getD_ops hG] at hnd
  have input_gate : ∀ i k, (((C.getD G GATE_DEFAULT).lhs = .inp i ∧
      (C.getD G GATE_DEFAULT).rhs = .gate k) ∨
      ((C.getD G GATE_DEFAULT).lhs = .gate k ∧ (C.getD G GATE_DEFAULT).rhs = .inp i)) →
      False := by
    intro i k hik
    have hi : (C.getD G GATE_DEFAULT).lhs = .inp i ∨ (C.getD G GATE_DEFAULT).rhs = .inp i := by
      rcases hik with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hk : (C.getD G GATE_DEFAULT).lhs = .gate k ∨ (C.getD G GATE_DEFAULT).rhs = .gate k := by
      rcases hik with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr h2
      · exact Or.inl h1
    obtain ⟨hiv, _⟩ := hport G i hG α β γ hfG hi
    obtain ⟨hkG, _, honly⟩ := operand_first hwf hfirst hG (Nat.le_refl G) hk
    have h2 := KnuthDeadOperand.five_and_reader_operand_branching r hδ C hmin hlen v hv
      (by omega) G hG α β γ (by rw [← getD_ops hG]; exact hfG)
      (by rw [← getD_ops hG, ← hiv]; exact hi) k (by omega) (by rw [← getD_ops hG]; exact hk)
    have h1 := outDeg_eq_one hG (refs_of_reads hk) honly
    omega
  obtain ⟨hwl, hwr⟩ := wire_cases r hmin hG
  rcases hwl with ⟨i, hl, _⟩ | ⟨k1, hl⟩ <;> rcases hwr with ⟨j, hr, _⟩ | ⟨k2, hr⟩
  · exact hnoAND G hG α β γ i j hfG hl hr
  · exact input_gate i k2 (Or.inl ⟨hl, hr⟩)
  · exact input_gate j k1 (Or.inr ⟨hl, hr⟩)
  have hk12 : k1 ≠ k2 := fun h => hnd (by rw [hl, hr, h])
  obtain ⟨hk1G, ⟨s1, hf1⟩, honly1⟩ := operand_first hwf hfirst hG (Nat.le_refl G) (Or.inl hl)
  obtain ⟨hk2G, ⟨s2, hf2⟩, honly2⟩ := operand_first hwf hfirst hG (Nat.le_refl G) (Or.inr hr)
  have hk1 : k1 < C.length := by omega
  have hk2 : k2 < C.length := by omega
  rcases xor_shape r hmin hone hfirst hk1 hk1G hf1 with
    ⟨a, b, hr1, ha, hb, hab⟩ |
    ⟨Q1, e1, c1, d1, hops1, he1, hQ1, hxQ1, honlyQ1, hnQ1, hrQ1, hc1, hd1, hcd1⟩ <;>
  rcases xor_shape r hmin hone hfirst hk2 hk2G hf2 with
    ⟨c, d, hr2, hc, hd, hcd⟩ |
    ⟨Q2, e2, c2, d2, hops2, he2, hQ2, hxQ2, honlyQ2, hnQ2, hrQ2, hc2, hd2, hcd2⟩
  · have hcfg : XorPairUnderAnd C k1 k2 G :=
      ⟨hk1, hk2, hG, ⟨s1, hf1⟩, ⟨s2, hf2⟩, ⟨α, β, γ, hfG⟩, Or.inl ⟨hl, hr⟩, honly1, honly2⟩
    have same_pair : KnuthMixedReaders.ReadsPair (C.getD k2 GATE_DEFAULT) a b → False :=
      fun h' => KnuthMixedReaders.five_pair_readers_false r hδ C hmin hlen ha hb hab hk1 hk2 hk12
        (by rw [← getD_ops hk1]; exact hr1) (by rw [← getD_ops hk2]; exact h')
    by_cases hac : a = c
    · subst hac
      by_cases hbd : b = d
      · subst hbd
        exact same_pair hr2
      · exact no_intersecting_pair r hδ hmin hlen hcfg hr1 hr2 ha hb hd hab hcd hbd
    by_cases had : a = d
    · subst had
      by_cases hbc : b = c
      · subst hbc
        exact same_pair hr2.symm
      · exact no_intersecting_pair r hδ hmin hlen hcfg hr1 hr2.symm ha hb hc hab hac hbc
    by_cases hbc : b = c
    · subst hbc
      exact no_intersecting_pair r hδ hmin hlen hcfg hr1.symm hr2 hb ha hd (Ne.symm hab) hcd had
    by_cases hbd : b = d
    · subst hbd
      exact no_intersecting_pair r hδ hmin hlen hcfg hr1.symm hr2.symm hb ha hc (Ne.symm hab)
        (Ne.symm hcd) hac
    exact no_disjoint_pair r hδ hmin hlen hcfg hr1 hr2 ha hb hc hd hab hcd hac had hbc hbd
  · exact pair23_false r hδ hmin hlen ⟨hG, ⟨α, β, γ, hfG⟩, Or.inl ⟨hl, hr⟩, hk1, ⟨s1, hf1⟩,
      hr1, honly1, hk2, ⟨s2, hf2⟩, hops2, honly2, hQ2, hxQ2, hrQ2, honlyQ2, ha, hb, hc2, hd2,
      he2, hab, hcd2⟩
  · exact pair23_false r hδ hmin hlen ⟨hG, ⟨α, β, γ, hfG⟩, Or.inr ⟨hl, hr⟩, hk2, ⟨s2, hf2⟩,
      hr2, honly2, hk1, ⟨s1, hf1⟩, hops1, honly1, hQ1, hxQ1, hrQ1, honlyQ1, hc, hd, hc1, hd1,
      he1, hcd, hcd1⟩
  · have hQQ : Q1 ≠ Q2 := by
      intro he'
      apply hk12
      apply honlyQ2 k1 hk1
      rw [← he']
      rcases hops1 with ⟨h', _⟩ | ⟨_, h'⟩
      · exact refs_of_reads (Or.inl h')
      · exact refs_of_reads (Or.inr h')
    obtain ⟨sq1, hsq1⟩ := hxQ1
    obtain ⟨sq2, hsq2⟩ := hxQ2
    exact hone Q1 Q2 hQ1 hQ2 hQQ sq1 sq2 hsq1 hsq2 hnQ1 hnQ2

end KnuthMixedBranch
