import KnuthConjecture.Small.KnuthMixedGeneral
import KnuthConjecture.Small.KnuthSixMerge
import KnuthConjecture.Small.KnuthSixThree

set_option autoImplicit false
namespace KnuthSixMixed
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma KnuthInputAndBranch KnuthMixedBranch KnuthMixedChain KnuthMixedMerge
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

theorem output_depends6 {r : Nat} {C : Circuit} (hcomp : ∀ x, circuitOutput C x = MOD 3 r 6 x)
    {z : Nat} (hz : z < 6)
    (h : ∀ x y : Nat → Bool, (∀ i, i ≠ z → x i = y i) → circuitOutput C x = circuitOutput C y) :
    False := by
  obtain ⟨x, y, hxy, hne⟩ := MOD3_essential r 6 z (by omega) hz
  exact hne (by rw [← hcomp, ← hcomp]; exact h x y hxy)

theorem wire_cases6 (r : Nat) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C) {t : Nat}
    (ht : t < C.length) :
    ((∃ i, (C.getD t GATE_DEFAULT).lhs = .inp i ∧ i < 6) ∨
      (∃ k, (C.getD t GATE_DEFAULT).lhs = .gate k)) ∧
    ((∃ i, (C.getD t GATE_DEFAULT).rhs = .inp i ∧ i < 6) ∨
      (∃ k, (C.getD t GATE_DEFAULT).rhs = .gate k)) := by
  have hprof := MOD3_profile r 6 (by omega)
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

/-- An input read once by an AND gate whose other operand is a gate is
impossible without input AND gates: move it onto input 5 (`branch_III_at5`). -/
theorem once_and_false6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) (hnoAND : NoInputAnd C)
    {z M U : Nat} (hz : z < 6) (hz1 : inpOutDeg C z = 1) (hM : M < C.length) {α β γ : Bool}
    (hfM : (C.getD M GATE_DEFAULT).fn = .andLike α β γ)
    (hzU : ((C.getD M GATE_DEFAULT).lhs = .inp z ∧ (C.getD M GATE_DEFAULT).rhs = .gate U) ∨
      ((C.getD M GATE_DEFAULT).lhs = .gate U ∧ (C.getD M GATE_DEFAULT).rhs = .inp z)) :
    False := by
  have hwf := hmin.wf
  let σ := swapIdx z 5
  have dmin : LengthMinimalFor (MOD 3 r 6) (relabel σ C) :=
    lengthMinimalFor_of_same_length hmin (WFFrom_relabel σ 0 C hwf)
      (computes_swap r 6 z 5 hz (by omega) C hmin.computes) (relabel_length σ C)
  have hDlen : (relabel σ C).length = C.length := relabel_length σ C
  have hσz : σ z = 5 := swapIdx_self z 5
  have hz5 : relabelWire σ (.inp z) = .inp 5 := congrArg Wire.inp hσz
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
      ((((relabel σ C).getD M GATE_DEFAULT).lhs = .inp 5 ∧ bb = α) ∨
        (((relabel σ C).getD M GATE_DEFAULT).rhs = .inp 5 ∧ bb = β)) →
      ((((relabel σ C).getD M GATE_DEFAULT).lhs = .gate U ∧ bU = α) ∨
        (((relabel σ C).getD M GATE_DEFAULT).rhs = .gate U ∧ bU = β)) → False :=
    fun bb bU hbb hMU => KnuthSix.branch_III_at5 r hδ dmin (by omega) hnoD
      (by rw [inpOutDeg_swap]; exact hz1) (by omega) (by rw [relabel_getD σ hM]; exact hfM)
      hbb hMU
  rw [relabel_getD σ hM] at key
  rcases hzU with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact key α β (Or.inl ⟨by show relabelWire σ _ = _; rw [hl]; exact hz5, rfl⟩)
      (Or.inr ⟨by show relabelWire σ _ = _; rw [hr]; rfl, rfl⟩)
  · exact key β α (Or.inr ⟨by show relabelWire σ _ = _; rw [hr]; exact hz5, rfl⟩)
      (Or.inl ⟨by show relabelWire σ _ = _; rw [hl]; rfl, rfl⟩)

/-- **The only AND-read input** at six inputs: every AND gate reading an input
is `mv`, and the input is `v`. A once-read input is `once_and_false6`, two AND
readers are a menu witness, and a second mixed input is `two_mixed_false`. -/
theorem and_reads_input6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) (hnoAND : NoInputAnd C)
    {v sv mv : Nat} (hv : v < 6) (hdeg : inpOutDeg C v = 2) (hsv : sv < C.length)
    (hmv : mv < C.length) {s : Bool} (hfs : (C.getD sv GATE_DEFAULT).fn = .xorLike s)
    (hrs : refsInpB (C.getD sv GATE_DEFAULT) v = true) {a0 b0 c0 : Bool}
    (hfm : (C.getD mv GATE_DEFAULT).fn = .andLike a0 b0 c0)
    (hrm : refsInpB (C.getD mv GATE_DEFAULT) v = true)
    {g i : Nat} (hg : g < C.length) {a b cc : Bool}
    (hfg : (C.getD g GATE_DEFAULT).fn = .andLike a b cc)
    (hgi : (C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) :
    i = v ∧ g = mv := by
  have hprof := MOD3_profile r 6 (by omega)
  have hno := KnuthSix.six_no_menu r hδ hlen
  have hK : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  have hstr := KnuthGeneral.counterexample_structure_ih (n := 6) (r := r) (by omega) (by omega)
    KnuthGeneral.kBelow_six hmin (by omega)
  have hops := no_extra_input_operand_of_lengthMinimal hmin hprof hg
  have hnc := no_const_operand_of_lengthMinimal hmin hprof hg
  rw [← getD_ops hg] at hops hnc
  have hi : i < 6 := by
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
  · exact (once_and_false6 r hδ hmin hlen hnoAND hi h1 hg hfg hgU).elim
  obtain ⟨h, hh, hhg, hhi⟩ :=
    KnuthInputAND.other_input_reader (p := g) (by omega : 2 ≤ inpOutDeg C i)
  rw [← getD_ops hh] at hhi
  obtain ⟨fh, hfh⟩ : ∃ f, (C.getD h GATE_DEFAULT).fn = f := ⟨_, rfl⟩
  cases fh with
  | andLike a' b' c' =>
      exact (hno (KnuthDoubleBlocked.two_and_readers_witness_at (m := 5) (by omega) hmin i hi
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
      · exact (KnuthMixedGeneral.two_mixed_false (m := 4) (by omega) (by omega)
          KnuthGeneral.kBelow_six hmin (by show C.length < knuthK 6 r; omega) hnoAND hv hi
          (Ne.symm hiv) hsv hmv hh hg hfs hrs hfm hrm hfh (refsInpB_of_reads hhi) hfg
          (refsInpB_of_reads hgi)).elim

/-- **One non-feeding XOR** at six inputs. If the only input read by an AND
gate is `v`, two XOR gates fed to no AND gate leave the covering list of `v` and
the other `X - 2` XOR gates; the rank gives `X = 7`, `A = 5`, and R10
(`first_and_inputs`) produces an input AND gate. -/
theorem one_nonfeeding6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) (hnoAND : NoInputAnd C)
    {v : Nat}
    (hport : ∀ g, g < C.length → ∀ a b cc : Bool,
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      ∀ i, ((C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) → i = v) :
    OneNonfeeding C := by
  intro q q' hq hq' hqq s s' hfq hfq' hh hh'
  have hwf := hmin.wf
  have hK : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  have hst := KnuthGeneral.counterexample_structure_ih (n := 6) (r := r) (by omega) (by omega)
    KnuthGeneral.kBelow_six hmin (by omega)
  have hC12 : C.length = 12 := hst.1
  have hX7 : Xcount C ≤ 7 := hst.2.2.2.1
  have hlenX := Xcount_Acount_length C
  have hm : q ∈ L4R9ListCore.xorPositions C := L4R9ListCore.mem_xorPositions C hq hfq
  have hm' : q' ∈ (L4R9ListCore.xorPositions C).erase q :=
    (List.mem_erase_of_ne (Ne.symm hqq)).mpr (L4R9ListCore.mem_xorPositions C hq' hfq')
  have hxnd : (L4R9ListCore.xorPositions C).Nodup := by
    unfold L4R9ListCore.xorPositions
    exact List.nodup_range.sublist List.filter_sublist
  let base := ((L4R9ListCore.xorPositions C).erase q).erase q'
  have hbnd : base.Nodup := (hxnd.erase q).erase q'
  have hbmem : ∀ k ∈ base, k < C.length ∧ ∃ s, (C.getD k GATE_DEFAULT).fn = .xorLike s :=
    fun k hk => KnuthSix.xor_of_mem_xorPositions
      (List.mem_of_mem_erase (List.mem_of_mem_erase hk))
  let ports : List Wire := Wire.inp v :: base.map Wire.gate
  have hcover : KnuthPortChart.Covers C ports := by
    intro gd hgd a b cc hfn w hw hp
    obtain ⟨t, ht, hget⟩ := exists_index_of_mem hgd
    rw [← hget] at hfn hw
    rcases hp with ⟨i, rfl⟩ | ⟨k, s'', hk, rfl, hfk⟩
    · rw [hport t ht a b cc hfn i hw]
      exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      apply List.mem_map_of_mem
      have hkq : k ≠ q := fun he => hh ⟨t, ht, a, b, cc, hfn, by rw [← he]; exact hw⟩
      have hkq' : k ≠ q' := fun he => hh' ⟨t, ht, a, b, cc, hfn, by rw [← he]; exact hw⟩
      exact (List.mem_erase_of_ne hkq').mpr ((List.mem_erase_of_ne hkq).mpr
        (L4R9ListCore.mem_xorPositions C hk hfk))
  have hpos : 0 < ((L4R9ListCore.xorPositions C).erase q).length := List.length_pos_of_mem hm'
  have hplen : ports.length = Xcount C - 1 := by
    have h1 := List.length_erase_of_mem hm'
    have h2 := List.length_erase_of_mem hm
    rw [L4R9ListCore.xorPositions_length] at h2
    simp only [ports, base, List.length_cons, List.length_map]
    omega
  have hrank := KnuthShift.ports_rank 6 r (by omega) hδ C hwf (by omega) hmin.computes ports hcover
  have hA : Acount C ≤ 5 := by omega
  have hnd : ports.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, KnuthPortChart.nodup_map_on _ hbnd Wire.gate
      (fun _ _ _ _ h => Wire.gate.inj h)⟩
    intro hmem
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hmem
    cases hk
  have hports : ∀ w ∈ ports, KnuthShift.IsPort C w := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl ⟨v, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
      obtain ⟨hkl, s'', hf⟩ := hbmem k hk
      exact Or.inr ⟨k, s'', hkl, rfl, hf⟩
  obtain ⟨g, hg, hfirst⟩ := KnuthSix.exists_first_and (C := C) (by omega)
  obtain ⟨i, j, hi, hj⟩ := KnuthSix.first_and_inputs r hδ hmin hlen hA (by omega) hnd hcover
    hports hg hfirst
  obtain ⟨hgl, a, b, cc, hfg⟩ := hg
  exact hnoAND g hgl a b cc i j hfg hi hj

/-- **An XOR first gate** at six inputs tops a private chain `q → G`, branches
and is read by an AND gate (`first_xor` with six-input bounds). -/
theorem first_xor6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) (hone : OneNonfeeding C)
    {G : Nat} (hG : G < C.length) (hnot : ¬ PrivXor C G) (hfirst : ∀ k, k < G → PrivXor C k)
    {sG : Bool} (hfG : (C.getD G GATE_DEFAULT).fn = .xorLike sG) :
    ∃ q a b c, ChainAt C q G a b c ∧ 2 ≤ gateOutDeg C G ∧ AndRead C G := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
  have hnd := no_duplicate_operand_of_lengthMinimal hmin hprof hG
  rw [← getD_ops hG] at hnd
  have hdeg1 : gateOutDeg C G ≠ 1 := fun h => hnot ⟨⟨sG, hfG⟩, h⟩
  have branch : ∀ z, z < 6 →
      (∀ x y : Nat → Bool, (∀ i, i ≠ z → x i = y i) →
        (runCircuitAux x [] C).getD G false = (runCircuitAux y [] C).getD G false) →
      2 ≤ gateOutDeg C G := by
    intro z hz hval
    by_cases hGl : G + 1 < C.length
    · have := gates_live_of_lengthMinimal hmin G hGl
      omega
    · exfalso
      have hGe : C.length - 1 = G := by omega
      apply output_depends6 hmin.computes hz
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
    obtain ⟨hwl, hwr⟩ := wire_cases6 r hmin hkl
    obtain ⟨a, hla, _⟩ : ∃ a, (C.getD k GATE_DEFAULT).lhs = .inp a ∧ a < 6 := by
      rcases hwl with h | ⟨k', h⟩
      · exact h
      · exact (no_gate k' (Or.inl h)).elim
    obtain ⟨b, hrb, _⟩ : ∃ b, (C.getD k GATE_DEFAULT).rhs = .inp b ∧ b < 6 := by
      rcases hwr with h | ⟨k', h⟩
      · exact h
      · exact (no_gate k' (Or.inr h)).elim
    have hch : ChainAt C k G a b c := ⟨hkl, hG, ⟨sk, hfk⟩, hla, hrb, ⟨sG, hfG⟩, hkc, honly⟩
    refine ⟨k, a, b, c, hch, ?_, ?_⟩
    · obtain ⟨z, hz, hza, hzb, hzc⟩ := exists_avoid a b c
      apply branch z (by omega)
      intro x y hxy
      have hkr : KnuthMixedReaders.ReadsPair (C.getD k GATE_DEFAULT) a b := Or.inl ⟨hla, hrb⟩
      rw [gate_value hwf hG x, gate_value hwf hG y, hfG]
      rcases hkc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [getWire] <;>
        rw [xor_value hwf hkl hfk hkr x, xor_value hwf hkl hfk hkr y, hxy a (Ne.symm hza),
          hxy b (Ne.symm hzb), hxy c (Ne.symm hzc)]
    · apply Classical.byContradiction
      intro hnG
      exact hone k G hkl hG (by omega) sk sG hfk hfG hnk hnG
  obtain ⟨hwl, hwr⟩ := wire_cases6 r hmin hG
  rcases hwl with ⟨i, hl, hi⟩ | ⟨k, hl⟩ <;> rcases hwr with ⟨j, hr, hj⟩ | ⟨k', hr⟩
  · exfalso
    have hij : i ≠ j := fun h => hnd (by rw [hl, hr, h])
    have hpriv := KnuthSix.input_xor_private (by omega) hmin (KnuthSix.six_no_menu r hδ hlen) hG
      hi hj hij hfG (Or.inl ⟨hl, hr⟩)
    obtain ⟨z, hz, hzi, hzj, -⟩ := exists_avoid i j i
    have h2 := branch z (by omega) (fun x y hxy => by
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

/-- **The mixed fixation at input 5** as an exact remainder: `mv` is private
with reader `tv`, its blocking bit is the expensive one, and fixing input 5
there deletes exactly `sv, mv, tv` (`mixedFixAt_exists`, with the remainder
in the form `ExactRem`). -/
theorem mixedRem_exists6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    (hdeg : inpOutDeg C 5 = 2) {sv mv : Nat} (hsv : sv < C.length) (hmv : mv < C.length)
    {s : Bool} (hfs : (C.getD sv GATE_DEFAULT).fn = .xorLike s)
    (hrs : refsInpB (C.getD sv GATE_DEFAULT) 5 = true) {a b cc : Bool}
    (hfm : (C.getD mv GATE_DEFAULT).fn = .andLike a b cc)
    (hrm : refsInpB (C.getD mv GATE_DEFAULT) 5 = true) :
    ∃ tv bb d π, tv < C.length ∧ refsGateB (C.getD tv GATE_DEFAULT) mv = true ∧
      KnuthSix.ExactRem C bb [sv, mv, tv] d π := by
  have hwf := hmin.wf
  have hno := KnuthSix.six_no_menu r hδ hlen
  have hget := getD_eq_get_of_lt C mv hmv GATE_DEFAULT
  have hfm' : (C.get ⟨mv, hmv⟩).fn = .andLike a b cc := by rw [← hget]; exact hfm
  have hrm' : (C.get ⟨mv, hmv⟩).lhs = .inp 5 ∨ (C.get ⟨mv, hmv⟩).rhs = .inp 5 := by
    rw [← hget]
    exact reads_of_refsInpB hrm
  have hmv1 : gateOutDeg C mv = 1 :=
    KnuthMixedReaders.and_reader_private_at (m := 5) (by omega) hmin hno 5 (by omega)
      (by omega) mv hmv a b cc hfm' hrm'
  obtain ⟨tv, htv, htr⟩ := exists_reader_of_pos (by omega : 0 < gateOutDeg C mv)
  obtain ⟨bb, hbb⟩ : ∃ bb, ((C.get ⟨mv, hmv⟩).lhs = .inp 5 ∧ bb = a) ∨
      ((C.get ⟨mv, hmv⟩).rhs = .inp 5 ∧ bb = b) := by
    rcases hrm' with h | h
    · exact ⟨a, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨b, Or.inr ⟨h, rfl⟩⟩
  have hthr : fixThr 6 r bb = 4 := by
    have hd : knuthDelta 6 r = 0 := by simp [knuthDelta, hδ]
    have h34 : fixThr 6 r bb = 3 ∨ fixThr 6 r bb = 4 := by
      unfold fixThr
      rw [hd]
      split <;> omega
    rcases h34 with h3 | h4
    · exact (hno (KnuthBlockedReaders.blocked_two_readers_witness (m := 5) (by omega) hmin
        (by omega) mv hmv a b cc bb hfm' hbb (by show fixThr 6 r bb ≤ 3; omega))).elim
    · exact h4
  have hconst := blocked_const hwf mv hmv a b cc hfm'
    (by rcases hbb with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl ⟨h, trivial⟩; exact Or.inr h) bb hbb
  have hwf1 := WFFrom_fixInput 0 5 bb C hwf
  have htvi : refsInpB (C.getD tv GATE_DEFAULT) 5 = false :=
    KnuthBlockedReaders.private_reader_no_shared_input hmin htv hmv1 htr hrm
  have hmt : mv < tv := gate_operand_lt hwf htv (reads_of_refsGateB htr)
  have hsm : sv ≠ mv := by
    intro he
    rw [he, hfm] at hfs
    cases hfs
  have hst : sv ≠ tv := by
    intro he
    rw [he, htvi] at hrs
    cases hrs
  have hnd : [sv, mv, tv].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]
    omega
  have hcomp0 : ∀ x, circuitOutput (fixInput 5 bb C) x = MOD 3 (r + 2 * bn bb) 5 x := by
    intro x
    rw [circuitOutput_fixInput, hmin.computes, MOD_fixLast]
  obtain ⟨_, d, π, hR⟩ := KnuthSix.exactRem_of_intermediate r hδ hmin hlen bb hthr hwf1 hcomp0
    (by rw [fixInput_length]) (S := [sv, mv, tv])
    (fun q hq _ => KnuthSix.fix5_getD bb hq)
    (fun p hp k hk => by
      have hpl : p < C.length := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        omega
      rwa [KnuthSix.fix5_getD bb hpl, KnuthMenuLemmas.refsGateB_fixInputGate] at hk)
    hnd (by simp) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨hsv, localDegen_fixInput bb hwf hsv (reads_of_refsInpB hrs)⟩
      · exact ⟨hmv, localDegen_fixInput bb hwf hmv (reads_of_refsInpB hrm)⟩
      · refine ⟨htv, localDegen_of_reads_const hwf1 (by rw [fixInput_length]; exact htv) cc
          hconst ?_⟩
        rw [KnuthSix.fix5_getD bb htv]
        rcases reads_of_refsGateB htr with h | h
        · left
          show fixInputWire 5 bb _ = _
          rw [h]
          rfl
        · right
          show fixInputWire 5 bb _ = _
          rw [h]
          rfl)
  exact ⟨tv, bb, d, π, htv, htr, hR⟩

/-- **F2 at the mixed fixation**: a private chain has input 5 among its leaves. -/
theorem mixed_chain_at5 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    (hdeg : inpOutDeg C 5 = 2) {sv mv : Nat} (hsv : sv < C.length) (hmv : mv < C.length)
    {s : Bool} (hfs : (C.getD sv GATE_DEFAULT).fn = .xorLike s)
    (hrs : refsInpB (C.getD sv GATE_DEFAULT) 5 = true) {a0 b0 c0 : Bool}
    (hfm : (C.getD mv GATE_DEFAULT).fn = .andLike a0 b0 c0)
    (hrm : refsInpB (C.getD mv GATE_DEFAULT) 5 = true)
    {q p a b c : Nat} (hch : ChainAt C q p a b c) : a = 5 ∨ b = 5 ∨ c = 5 := by
  obtain ⟨tv, bb, d, π, _, htr, hR⟩ :=
    mixedRem_exists6 r hδ hmin hlen hdeg hsv hmv hfs hrs hfm hrm
  apply Classical.byContradiction
  intro hne
  have ha : a ≠ 5 := fun e => hne (Or.inl e)
  have hb : b ≠ 5 := fun e => hne (Or.inr (Or.inl e))
  have hc : c ≠ 5 := fun e => hne (Or.inr (Or.inr e))
  obtain ⟨_, _, ⟨sq, hfq⟩, hlq, hrq, ⟨sp, hfp⟩, hpq, _⟩ := id hch
  have hq5 : refsInpB (C.getD q GATE_DEFAULT) 5 = false := by
    unfold refsInpB
    rw [hlq, hrq]
    simp [ha, hb]
  have hp5 : refsInpB (C.getD p GATE_DEFAULT) 5 = false := by
    unfold refsInpB
    rcases hpq with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr] <;> simp [hc]
  have hqm : q ≠ mv := fun he => by rw [he, hfm] at hfq; cases hfq
  have hpm : p ≠ mv := fun he => by rw [he, hfm] at hfp; cases hfp
  have hqs : q ≠ sv := fun he => by rw [he, hrs] at hq5; cases hq5
  have hps : p ≠ sv := fun he => by rw [he, hrs] at hp5; cases hp5
  have hqt : q ≠ tv := by
    intro he
    rw [← he] at htr
    rcases reads_of_refsGateB htr with h | h
    · rw [hlq] at h
      cases h
    · rw [hrq] at h
      cases h
  have hpt : p ≠ tv := by
    intro he
    rw [← he] at htr
    rcases reads_of_refsGateB htr with h | h <;> rcases hpq with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl] at h
      injection h with h
      exact hqm h
    · rw [hl] at h
      cases h
    · rw [hr] at h
      cases h
    · rw [hr] at h
      injection h with h
      exact hqm h
  have hnot : ∀ t, t ≠ sv → t ≠ mv → t ≠ tv → t ∉ [sv, mv, tv] := by
    intro t h1 h2 h3
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h1, h2, h3⟩
  exact hR.no_chain hch (hnot q hqs hqm hqt) (hnot p hps hpm hpt) ha hb hc

/-- **The mixed input is a leaf** of every private chain (`mixed_chain_at5`
after moving `v` onto input 5). -/
theorem mixed_chain6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {v : Nat} (hv : v < 6) (hdeg : inpOutDeg C v = 2) {sv mv : Nat} (hsv : sv < C.length)
    (hmv : mv < C.length) {s : Bool} (hfs : (C.getD sv GATE_DEFAULT).fn = .xorLike s)
    (hrs : refsInpB (C.getD sv GATE_DEFAULT) v = true) {a0 b0 c0 : Bool}
    (hfm : (C.getD mv GATE_DEFAULT).fn = .andLike a0 b0 c0)
    (hrm : refsInpB (C.getD mv GATE_DEFAULT) v = true)
    {q p a b c : Nat} (hch : ChainAt C q p a b c) : a = v ∨ b = v ∨ c = v := by
  let σ := swapIdx v 5
  have hren : Renamed C (relabel σ C) σ := ⟨relabel_length σ C, fun t ht => relabel_getD σ ht⟩
  have dmin : LengthMinimalFor (MOD 3 r 6) (relabel σ C) :=
    lengthMinimalFor_of_same_length hmin (WFFrom_relabel σ 0 C hmin.wf)
      (computes_swap r 6 v 5 hv (by omega) C hmin.computes) (relabel_length σ C)
  have hinp : ∀ t, t < C.length →
      refsInpB ((relabel σ C).getD t GATE_DEFAULT) 5 = refsInpB (C.getD t GATE_DEFAULT) v :=
    fun t ht => by rw [relabel_getD σ ht, KnuthMixedGeneral.refsInpB_relabel_swap_to]
  have h := mixed_chain_at5 r hδ dmin (by rw [hren.len]; exact hlen)
    (by rw [inpOutDeg_swap]; exact hdeg) (by rw [hren.len]; exact hsv)
    (by rw [hren.len]; exact hmv) (by rw [hren.fn hsv]; exact hfs) (by rw [hinp sv hsv]; exact hrs)
    (by rw [hren.fn hmv]; exact hfm) (by rw [hinp mv hmv]; exact hrm) (hren.chainAt hch)
  have hσ : ∀ t, σ t = 5 → t = v := fun t ht => (swapIdx_eq_right v 5 t).mp ht
  rcases h with h | h | h
  · exact Or.inl (hσ a h)
  · exact Or.inr (Or.inl (hσ b h))
  · exact Or.inr (Or.inr (hσ c h))

/-- **The merged chain** on the leaves `3, 4, 5`: with `x₄ = x₅` the root is
`x₃ ⊕ k`. -/
theorem chain_merged_value3 {D : Circuit} (hwf : WFFrom 0 D) {q p a b c : Nat}
    (hch : ChainAt D q p a b c) (ha : a = 3 ∨ a = 4 ∨ a = 5) (hb : b = 3 ∨ b = 4 ∨ b = 5)
    (hc : c = 3 ∨ c = 4 ∨ c = 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ k, ∀ w : Nat → Bool, w 4 = w 5 →
      (runCircuitAux w [] D).getD p false = xor (w 3) k := by
  obtain ⟨hq, hp, ⟨sq, hfq⟩, hlq, hrq, ⟨sp, hfp⟩, hpq, _⟩ := hch
  have hval : ∀ w : Nat → Bool, (runCircuitAux w [] D).getD p false =
      xor (xor (xor (xor (w a) (w b)) sq) (w c)) sp := by
    intro w
    have hqv := xor_value hwf hq hfq (Or.inl ⟨hlq, hrq⟩) w
    rw [gate_value hwf hp w, hfp]
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [getWire] <;> rw [hqv]
    · rfl
    · show xor (xor (w c) _) sp = _
      rw [Bool.xor_comm (w c)]
  refine ⟨xor sq sp, fun w h45 => ?_⟩
  rw [hval w]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | (rw [h45]; cases w 3 <;> cases w 5 <;> cases sq <;> cases sp <;> rfl)

/-- A branching private two-gate parity whose merged value is a signed copy of
input 3 is impossible beside an AND reader of input 3: in the merged optimum
input 3 has degree at least three and two AND readers (`ten_three_two_at`). -/
theorem merge_branch_false6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {q p mv : Nat} (hp : p < C.length) (hqp : q < p)
    (hqx : ∃ s, (C.getD q GATE_DEFAULT).fn = .xorLike s)
    (hpx : ∃ s, (C.getD p GATE_DEFAULT).fn = .xorLike s)
    (hqonly : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) q = true → t = p)
    (hbranch : 2 ≤ gateOutDeg C p) (hfeed : AndRead C p)
    (hmv : mv < C.length) (hmA : isAndFn (C.getD mv GATE_DEFAULT).fn = true)
    (hmi : refsInpB (C.getD mv GATE_DEFAULT) 3 = true)
    (s : Bool) (hval : ∀ x, (runCircuitAux x [] (mergeLast 5 C)).getD p false = xor (x 3) s) :
    False := by
  have hxq : isAndFn (C.getD q GATE_DEFAULT).fn = false := by
    obtain ⟨sq, hfq⟩ := hqx
    rw [hfq]
    rfl
  have hxp : isAndFn (C.getD p GATE_DEFAULT).fn = false := by
    obtain ⟨sp, hfp⟩ := hpx
    rw [hfp]
    rfl
  have hmq : mv ≠ q := fun he => by rw [he, hxq] at hmA; cases hmA
  have hmp : mv ≠ p := fun he => by rw [he, hxp] at hmA; cases hmA
  obtain ⟨t1, ht1, hr1⟩ := exists_reader_of_pos (by omega : 0 < gateOutDeg C p)
  obtain ⟨t2, ht2, hr2, ht21⟩ := KnuthDoubleBlocked.other_reader_of_branch (h := t1) hbranch
  obtain ⟨d, π, hdmin, hd10, him⟩ := merge_image6 r hδ hmin hlen hqp
    (by have := gate_operand_lt hmin.wf ht1 (reads_of_refsGateB hr1); omega) hqonly s hval
  have hmD := him.lt mv hmv hmq hmp
  have hnotread : refsGateB (C.getD mv GATE_DEFAULT) p ≠ true := by
    intro hr
    have hdup := no_duplicate_operand_of_lengthMinimal hdmin (MOD3_profile (r + 1) 5 (by omega)) hmD
    rw [← getD_ops hmD] at hdup
    rcases reads_of_refsInpB hmi with hli | hri <;> rcases reads_of_refsGateB hr with hlg | hrg
    · rw [hli] at hlg
      cases hlg
    · exact hdup ((him.lhs_input mv hmv hmq hmp hli).trans
        (him.rhs_root mv hmv hmq hmp hrg).symm)
    · exact hdup ((him.lhs_root mv hmv hmq hmp hlg).trans
        (him.rhs_input mv hmv hmq hmp hri).symm)
    · rw [hri] at hrg
      cases hrg
  have hmt1 : mv ≠ t1 := fun he => hnotread (he ▸ hr1)
  have hmt2 : mv ≠ t2 := fun he => hnotread (he ▸ hr2)
  have mread : refsInpB (d.getD (π mv) GATE_DEFAULT) 3 = true := by
    apply refsInpB_of_reads
    rcases reads_of_refsInpB hmi with h | h
    · exact Or.inl (him.lhs_input mv hmv hmq hmp h)
    · exact Or.inr (him.rhs_input mv hmv hmq hmp h)
  have pread : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) p = true →
      t ≠ q ∧ t ≠ p ∧ π t < d.length ∧ refsInpB (d.getD (π t) GATE_DEFAULT) 3 = true := by
    intro t ht hr
    have hpt := gate_operand_lt hmin.wf ht (reads_of_refsGateB hr)
    have htq : t ≠ q := by omega
    have htp : t ≠ p := by omega
    refine ⟨htq, htp, him.lt t ht htq htp, refsInpB_of_reads ?_⟩
    rcases reads_of_refsGateB hr with h | h
    · exact Or.inl (him.lhs_root t ht htq htp h)
    · exact Or.inr (him.rhs_root t ht htq htp h)
  obtain ⟨ht1q, ht1p, ht1D, ht1i⟩ := pread t1 ht1 hr1
  obtain ⟨ht2q, ht2p, ht2D, ht2i⟩ := pread t2 ht2 hr2
  have hdeg : 3 ≤ inpOutDeg d 3 := degree_of_three hmD ht1D ht2D
    (fun he => hmt1 (him.inj mv t1 hmv ht1 hmq hmp ht1q ht1p he))
    (fun he => hmt2 (him.inj mv t2 hmv ht2 hmq hmp ht2q ht2p he))
    (fun he => ht21 ((him.inj t1 t2 ht1 ht2 ht1q ht1p ht2q ht2p he).symm))
    mread ht1i ht2i
  obtain ⟨H, hH, aH, bH, cH, hfH, hrH⟩ := hfeed
  obtain ⟨hHq, hHp, hHD, hHi⟩ := pread H hH (refs_of_reads hrH)
  have hmH : mv ≠ H := fun he => hnotread (he ▸ refs_of_reads hrH)
  exact ten_three_two_at hdmin (by omega) (by omega) hdeg hmD hHD
    (fun he => hmH (him.inj mv H hmv hH hmq hmp hHq hHp he))
    ((him.kind mv hmv hmq hmp).trans hmA)
    (by rw [him.kind H hH hHq hHp, hfH]; rfl) mread hHi

/-- **The merged chain** on the leaves `3, 4, 5` beside an AND reader of input
3: merged, `G` is a signed copy of `x₃`, and `merge_branch_false6` applies. -/
theorem merged_chain_false6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {D : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) D) (hlen : D.length ≤ 12) {q G a b c mv : Nat}
    (hch : ChainAt D q G a b c) (ha : a = 3 ∨ a = 4 ∨ a = 5) (hb : b = 3 ∨ b = 4 ∨ b = 5)
    (hc : c = 3 ∨ c = 4 ∨ c = 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hbr : 2 ≤ gateOutDeg D G) (hfeed : AndRead D G) (hmv : mv < D.length)
    (hmA : isAndFn (D.getD mv GATE_DEFAULT).fn = true)
    (hmi : refsInpB (D.getD mv GATE_DEFAULT) 3 = true) : False := by
  obtain ⟨k, hk⟩ := chain_merged_value3 hmin.wf hch ha hb hc hab hac hbc
  obtain ⟨_, hG, hqx, _, _, hGx, hGq, hqonly⟩ := hch
  have hqG : q < G := by
    apply gate_operand_lt hmin.wf hG
    rcases hGq with ⟨h, _⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  refine merge_branch_false6 r hδ hmin hlen hG hqG hqx hGx hqonly hbr hfeed hmv hmA hmi k
    (fun x => ?_)
  have hrun : runCircuitAux x [] (mergeLast 5 D) =
      runCircuitAux (fun t => flipAt 4 x (mergeMap (4 + 1) t)) [] D := run_mergeLast 4 x D
  have h45 : flipAt 4 x (mergeMap (4 + 1) 4) = flipAt 4 x (mergeMap (4 + 1) 5) := by
    simp [flipAt, mergeMap]
  rw [hrun, hk _ h45]
  show xor (flipAt 4 x (mergeMap (4 + 1) 3)) k = _
  simp [flipAt, mergeMap]

/-- **Three inputs into place** at six inputs: `a ↦ 4`, `b ↦ 5`, `v ↦ 3`. -/
theorem exists_renamed6 {r : Nat} {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C)
    {a b v : Nat} (ha : a < 6) (hb : b < 6) (hv : v < 6) (hab : a ≠ b) (hav : a ≠ v)
    (hbv : b ≠ v) :
    ∃ σ D, LengthMinimalFor (MOD 3 r 6) D ∧ Renamed C D σ ∧ σ a = 4 ∧ σ b = 5 ∧ σ v = 3 := by
  obtain ⟨σ, D, dmin, dlen, _, h4, h5, h3, dget⟩ :=
    KnuthPairRestrict.exists_triple_last (k := 3) hmin ha hb hv hab hav hbv
  refine ⟨σ, D, dmin, ⟨dlen, fun p hp => ?_⟩, h4, h5, h3⟩
  rw [getD_eq_get_of_lt D p (by omega), getD_eq_get_of_lt C p hp, dget p hp (by omega)]

/-- **An XOR first gate** is impossible at six inputs: it tops a branching,
AND-read chain whose leaves include the mixed input `v`. Move `v` onto input 3
and the other two leaves onto 4, 5, and apply `merged_chain_false6`. -/
theorem xor_first_false6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {v mv : Nat} (hv : v < 6) (hmv : mv < C.length)
    (hmA : isAndFn (C.getD mv GATE_DEFAULT).fn = true)
    (hrm : refsInpB (C.getD mv GATE_DEFAULT) v = true)
    {q G a b c : Nat} (hch : ChainAt C q G a b c) (hleaf : a = v ∨ b = v ∨ c = v)
    (hbr : 2 ≤ gateOutDeg C G) (hfeed : AndRead C G) : False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
  obtain ⟨hq, hG, ⟨sq, hfq⟩, hlq, hrq, ⟨sG, hfG⟩, hGq, _⟩ := id hch
  have hopsq := no_extra_input_operand_of_lengthMinimal hmin hprof hq
  have hopsG := no_extra_input_operand_of_lengthMinimal hmin hprof hG
  have hndq := no_duplicate_operand_of_lengthMinimal hmin hprof hq
  rw [← getD_ops hq] at hopsq hndq
  rw [← getD_ops hG] at hopsG
  have ha : a < 6 := hopsq.1 a hlq
  have hb : b < 6 := hopsq.2 b hrq
  have hc : c < 6 := by
    rcases hGq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hopsG.2 c h
    · exact hopsG.1 c h
  have hab : a ≠ b := fun h => hndq (by rw [hlq, hrq, h])
  have hGv : ∀ x, (runCircuitAux x [] C).getD G false =
      xor (xor (xor (xor (x a) (x b)) sq) (x c)) sG := by
    intro x
    have hqv := xor_value hwf hq hfq (Or.inl ⟨hlq, hrq⟩) x
    rw [gate_value hwf hG x, hfG]
    rcases hGq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [getWire] <;> rw [hqv]
    · rfl
    · show xor (xor (x c) _) sG = _
      rw [Bool.xor_comm (x c)]
  have hca : c ≠ a := by
    intro he
    apply no_DegenAllX_of_lengthMinimal hmin hprof hG
    refine Or.inr ⟨.inp b, xor sq sG, (fun k hk => by cases hk), (fun hk => by cases hk),
      fun x => ?_⟩
    rw [hGv x, he]
    show _ = xor (x b) (xor sq sG)
    cases x a <;> cases x b <;> cases sq <;> cases sG <;> rfl
  have hcb : c ≠ b := by
    intro he
    apply no_DegenAllX_of_lengthMinimal hmin hprof hG
    refine Or.inr ⟨.inp a, xor sq sG, (fun k hk => by cases hk), (fun hk => by cases hk),
      fun x => ?_⟩
    rw [hGv x, he]
    show _ = xor (x a) (xor sq sG)
    cases x a <;> cases x b <;> cases sq <;> cases sG <;> rfl
  have go : ∀ u1 u2, u1 < 6 → u2 < 6 → u1 ≠ u2 → u1 ≠ v → u2 ≠ v →
      (∀ σ : Nat → Nat, σ u1 = 4 → σ u2 = 5 → σ v = 3 →
        (σ a = 3 ∨ σ a = 4 ∨ σ a = 5) ∧ (σ b = 3 ∨ σ b = 4 ∨ σ b = 5) ∧
        (σ c = 3 ∨ σ c = 4 ∨ σ c = 5) ∧ σ a ≠ σ b ∧ σ a ≠ σ c ∧ σ b ≠ σ c) → False := by
    intro u1 u2 h1 h2 h12 h1v h2v himg
    obtain ⟨σ, D, dmin, hren, hσ1, hσ2, hσv⟩ := exists_renamed6 hmin h1 h2 hv h12 h1v h2v
    obtain ⟨ia, ib, ic, iab, iac, ibc⟩ := himg σ hσ1 hσ2 hσv
    exact merged_chain_false6 r hδ dmin (by rw [hren.len]; exact hlen) (hren.chainAt hch) ia ib
      ic iab iac ibc (by rw [hren.outDeg]; exact hbr) (hren.andRead hfeed)
      (by rw [hren.len]; exact hmv) (by rw [hren.fn hmv]; exact hmA)
      (by rw [← hσv]; exact hren.refsInp hmv hrm)
  rcases hleaf with h | h | h
  · refine go b c hb hc (Ne.symm hcb) (fun he => hab (h.trans he.symm))
      (fun he => hca (he.trans h.symm)) (fun σ h1 h2 hσv => ?_)
    have e : σ a = 3 := by rw [h]; exact hσv
    exact ⟨Or.inl e, Or.inr (Or.inl h1), Or.inr (Or.inr h2), by omega, by omega, by omega⟩
  · refine go a c ha hc (Ne.symm hca) (fun he => hab (he.trans h.symm))
      (fun he => hcb (he.trans h.symm)) (fun σ h1 h2 hσv => ?_)
    have e : σ b = 3 := by rw [h]; exact hσv
    exact ⟨Or.inr (Or.inl h1), Or.inl e, Or.inr (Or.inr h2), by omega, by omega, by omega⟩
  · refine go a b ha hb hab (fun he => hca (h.trans he.symm))
      (fun he => hcb (h.trans he.symm)) (fun σ h1 h2 hσv => ?_)
    have e : σ c = 3 := by rw [h]; exact hσv
    exact ⟨Or.inr (Or.inl h1), Or.inr (Or.inr h2), Or.inl e, by omega, by omega, by omega⟩

/-- `MOD₃^{6,r}` takes the value 1 with any three inputs fixed: two further
inputs carry weights `w, w + 1, w + 2`. -/
theorem MOD6_true_three_fixed (r : Nat) {c d e : Nat} (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) (vc vd ve : Bool) :
    ∃ x : Nat → Bool, x c = vc ∧ x d = vd ∧ x e = ve ∧ MOD 3 r 6 x = true := by
  obtain ⟨a, ha, havoid⟩ := KnuthOncePlus.exists_outside_list 6 [c, d, e] (by simp)
  obtain ⟨b, hb, hbavoid⟩ := KnuthOncePlus.exists_outside_list 6 [c, d, e, a] (by simp)
  have hac : a ≠ c := by intro he; exact havoid (by simp [he])
  have had : a ≠ d := by intro he; exact havoid (by simp [he])
  have hae : a ≠ e := by intro he; exact havoid (by simp [he])
  have hbc : b ≠ c := by intro he; exact hbavoid (by simp [he])
  have hbd : b ≠ d := by intro he; exact hbavoid (by simp [he])
  have hbe : b ≠ e := by intro he; exact hbavoid (by simp [he])
  have hba : b ≠ a := by intro he; exact hbavoid (by simp [he])
  let base := upd (upd (upd (fun _ => false) c vc) d vd) e ve
  obtain ⟨va, vb, hmod⟩ := KnuthOnceAnd.MOD3_two_flat_nonzero 6 r a b ha hb hba.symm base
  refine ⟨upd (upd base b vb) a va, ?_, ?_, ?_, hmod⟩
  · simp [upd, base, Ne.symm hac, Ne.symm hbc, hcd, hce]
  · simp [upd, base, Ne.symm had, Ne.symm hbd, hde]
  · simp [upd, base, Ne.symm hae, Ne.symm hbe]

/-- **Blocked by a gate on three inputs** (`input_blocker_false` with three
fixed inputs). -/
theorem input_blocker3_false6 (r : Nat) {C : Circuit} (hwf : WFFrom 0 C)
    (hcomp : ∀ x, circuitOutput C x = MOD 3 r 6 x) (z : Nat) (hz : z < 6) (S : Nat → Prop)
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
    (hSu : ¬ S u) (hlast : ¬ S (C.length - 1)) {c d e : Nat} (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) (vc vd ve : Bool)
    (hval : ∀ x, x c = vc → x d = vd → x e = ve → (runCircuitAux x [] C).getD u false = bb) :
    False := by
  obtain ⟨x, hxc, hxd, hxe, hmod⟩ := MOD6_true_three_fixed r hcd hce hde vc vd ve
  have h0 := KnuthOutputGuard.chain_blocked_zero 6 r C hwf hcomp z hz S M hM a b cc bb hfn
    (.gate u) hbb hin hS (fun h => Wire.noConfusion h) (fun k hk => by cases hk; exact hSu)
    hlast x (hval x hxc hxd hxe)
  rw [hmod] at h0
  cases h0

/-- **Pair fixation with a dead subtree** at six inputs (`fix_pair_dead` with
the pair `4, 5`): `x₅ = 1, x₄ = 0` gives `Q` the value blocking `H`; `H` and
`Dead` are constified, and `Q`, the readers `Rd` and the exit degenerate. Six
deletions meet `K(6,r) - K(4,r+2) = 6`. -/
theorem fix_pair_dead6 (r : Nat) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hno : ¬ MenuWitness 6 r C) {Q H : Nat}
    (hQ : Q < C.length) {sQ : Bool} (hfQ : (C.getD Q GATE_DEFAULT).fn = .xorLike sQ)
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) 4 5)
    (hH : H < C.length) {α β γ : Bool} (hfH : (C.getD H GATE_DEFAULT).fn = .andLike α β γ)
    (hHQ : (C.getD H GATE_DEFAULT).lhs = .gate Q ∨ (C.getD H GATE_DEFAULT).rhs = .gate Q)
    (Dead : List Nat) (hDlt : ∀ p ∈ Dead, p < H)
    (hDread : ∀ p ∈ Dead, ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) p = true →
      t = H ∨ t ∈ Dead)
    (Rd : List Nat) (hRd : ∀ q ∈ Rd, q < C.length ∧
      (((C.getD q GATE_DEFAULT).lhs = .inp 4 ∨ (C.getD q GATE_DEFAULT).rhs = .inp 4) ∨
        ((C.getD q GATE_DEFAULT).lhs = .inp 5 ∨ (C.getD q GATE_DEFAULT).rhs = .inp 5)))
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
    refine KnuthMixedReaders.input_xor_reader_not_blocked (k := 4) (by omega) hmin hno
      (i := 4) (j := 5) (by omega) (by omega) (by omega) hQ sQ
      (by rw [← getD_ops hQ]; exact hfQ) (by rw [← getD_ops hQ]; exact hQr) H hH α β γ
      (by rw [← getD_ops hH]; exact hfH) ?_
    rw [← getD_ops hH]
    rcases hbb with ⟨h, hb⟩ | ⟨h, hb⟩
    · exact Or.inl ⟨h, he.trans hb⟩
    · exact Or.inr ⟨h, he.trans hb⟩
  let c1 := KnuthPairRestrict.fix2 4 true false C
  have hwf1 : WFFrom 0 c1 := KnuthPairRestrict.WFFrom_fix2 4 true false C hwf
  have hlen1 : c1.length = C.length := KnuthPairRestrict.fix2_length 4 true false C
  have e4 : fixInputWire 4 false (fixInputWire 5 true (.inp 4)) = .const false := by
    simp [fixInputWire]
  have e5 : fixInputWire 4 false (fixInputWire 5 true (.inp 5)) = .const true := by
    simp [fixInputWire]
  have hvQ : ∀ x, (runCircuitAux x [] c1).getD Q false = bb := by
    intro x
    rw [gate_value hwf1 (by omega) x, KnuthSix.fix2_getD true false hQ]
    show evalGate (C.getD Q GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 4 false (fixInputWire 5 true (C.getD Q GATE_DEFAULT).lhs)))
      (getWire x _ (fixInputWire 4 false (fixInputWire 5 true (C.getD Q GATE_DEFAULT).rhs))) = _
    rw [hfQ]
    revert hsb
    rcases hQr with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr, e4, e5] <;>
      cases sQ <;> cases bb <;> intro hsb <;> first | rfl | exact absurd rfl hsb
  have hvH : ∀ x, (runCircuitAux x [] c1).getD H false = γ := by
    intro x
    rw [gate_value hwf1 (by omega) x, KnuthSix.fix2_getD true false hH]
    show evalGate (C.getD H GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 4 false (fixInputWire 5 true (C.getD H GATE_DEFAULT).lhs)))
      (getWire x _ (fixInputWire 4 false (fixInputWire 5 true (C.getD H GATE_DEFAULT).rhs))) = _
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
  have hHlast : H + 1 < C.length := KnuthSix.fix2_const_not_last hmin true false hH hvH
  obtain ⟨E, k', hHk', hk'E, hE, hEk', ⟨v', hv'⟩, hE4, hE5⟩ :=
    KnuthSix.exit_of_const2 hmin true false C.length H (by omega) hH ⟨γ, hvH⟩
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
      rw [KnuthSix.fix2_refsGateB true false hqC] at hq'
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
  have hQ4 : refsInpB (C.getD Q GATE_DEFAULT) 4 = true := refsInpB_of_reads hQr.reads_left
  have hQE : Q ≠ E := fun he => by rw [he, hE4] at hQ4; cases hQ4
  have hRdE : ∀ q ∈ Rd, q ≠ E := by
    intro q hq he
    obtain ⟨_, hqr⟩ := hRd q hq
    rw [he] at hqr
    rcases hqr with h | h
    · have := refsInpB_of_reads h
      rw [hE4] at this
      cases this
    · have := refsInpB_of_reads h
      rw [hE5] at this
      cases this
  have hK : knuthK (4 + 2) r ≤ 6 + knuthK 4 (r + 2 * bn true + 2 * bn false) := by
    have e1 : bn true = 1 := rfl
    have e0 : bn false = 0 := rfl
    rw [e1, e0]
    unfold knuthK knuthDelta
    split <;> split <;> omega
  refine hno (KnuthPairRestrict.fix2_constify_witness (k := 4) (by omega) hwf hmin.computes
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
          (KnuthSix.fix2_const_operand true false hQ (Or.inl rfl) hQr.reads_left)⟩
      · obtain ⟨hql, hqr⟩ := hRd q h'
        refine ⟨hql, KnuthConstify.constify_degen_const val hwf1 (by omega)
          (hnP q (List.mem_cons_of_mem _ h')) ?_⟩
        rcases hqr with h4 | h5
        · exact KnuthSix.fix2_const_operand true false hql (Or.inl rfl) h4
        · exact KnuthSix.fix2_const_operand true false hql (Or.inr rfl) h5
    · rw [List.mem_singleton] at h
      rw [h]
      refine ⟨hE, constify_degen_reads_const hwf1 hP (by omega) hkeep hv' (by omega)
        (hHnot E (by omega)) ?_⟩
      have := KnuthSix.fix2_refsGateB true false hE k'
      rw [hEk'] at this
      rw [← getD_eq_get_of_lt c1 E (by omega)]
      exact reads_of_refsGateB this
  · simp only [List.length_cons, List.length_append, List.length_nil]
    omega

/-- A non-feeding private XOR up to the first gate reads two inputs. -/
theorem nonfeeding_inputs6 (r : Nat) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hone : OneNonfeeding C) {G Q : Nat} (hfirst : ∀ k, k < G → PrivXor C k) (hQ : Q < C.length)
    (hQG : Q ≤ G) {sQ : Bool} (hfQ : (C.getD Q GATE_DEFAULT).fn = .xorLike sQ)
    (hnQ : ¬ AndRead C Q) :
    ∃ c d, KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) c d ∧ c < 6 ∧ d < 6 ∧ c ≠ d := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
  have hnd := no_duplicate_operand_of_lengthMinimal hmin hprof hQ
  rw [← getD_ops hQ] at hnd
  have no_gate : ∀ k, ((C.getD Q GATE_DEFAULT).lhs = .gate k ∨
      (C.getD Q GATE_DEFAULT).rhs = .gate k) → False := by
    intro k hk
    obtain ⟨hkQ, ⟨sk, hfk⟩, honly⟩ := operand_first hwf hfirst hQ hQG hk
    exact hone Q k hQ (by omega) (by omega) sQ sk hfQ hfk hnQ
      (not_andRead_of_xor_reader hfQ honly)
  obtain ⟨hwl, hwr⟩ := wire_cases6 r hmin hQ
  rcases hwl with ⟨c, hl, hc⟩ | ⟨k, hl⟩
  · rcases hwr with ⟨d, hr, hd⟩ | ⟨k, hr⟩
    · exact ⟨c, d, Or.inl ⟨hl, hr⟩, hc, hd, fun h => hnd (by rw [hl, hr, h])⟩
    · exact (no_gate k (Or.inr hr)).elim
  · exact (no_gate k (Or.inl hl)).elim

/-- **Gate operands of the first gate** at six inputs: an input XOR, or an XOR
of an input and a non-feeding input XOR read only by it. -/
theorem xor_shape6 (r : Nat) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (hone : OneNonfeeding C) {G k : Nat} (hfirst : ∀ k, k < G → PrivXor C k)
    (hk : k < C.length) (hkG : k < G) {sk : Bool}
    (hfk : (C.getD k GATE_DEFAULT).fn = .xorLike sk) :
    (∃ a b, KnuthMixedReaders.ReadsPair (C.getD k GATE_DEFAULT) a b ∧ a < 6 ∧ b < 6 ∧ a ≠ b) ∨
    (∃ Q e c d, (((C.getD k GATE_DEFAULT).lhs = .gate Q ∧ (C.getD k GATE_DEFAULT).rhs = .inp e) ∨
        ((C.getD k GATE_DEFAULT).lhs = .inp e ∧ (C.getD k GATE_DEFAULT).rhs = .gate Q)) ∧
      e < 6 ∧ Q < C.length ∧ (∃ s, (C.getD Q GATE_DEFAULT).fn = .xorLike s) ∧
      (∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = k) ∧
      ¬ AndRead C Q ∧ KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) c d ∧
      c < 6 ∧ d < 6 ∧ c ≠ d) := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
  have hnd := no_duplicate_operand_of_lengthMinimal hmin hprof hk
  rw [← getD_ops hk] at hnd
  have sub : ∀ Q, ((C.getD k GATE_DEFAULT).lhs = .gate Q ∨
      (C.getD k GATE_DEFAULT).rhs = .gate Q) →
      Q < C.length ∧ (∃ s, (C.getD Q GATE_DEFAULT).fn = .xorLike s) ∧
      (∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) Q = true → t = k) ∧
      ¬ AndRead C Q ∧ ∃ c d, KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) c d ∧
        c < 6 ∧ d < 6 ∧ c ≠ d := by
    intro Q hQ
    obtain ⟨hQk, ⟨sQ, hfQ⟩, honly⟩ := operand_first hwf hfirst hk (by omega) hQ
    have hnQ := not_andRead_of_xor_reader hfk honly
    exact ⟨by omega, ⟨sQ, hfQ⟩, honly, hnQ,
      nonfeeding_inputs6 r hmin hone hfirst (by omega) (by omega) hfQ hnQ⟩
  obtain ⟨hwl, hwr⟩ := wire_cases6 r hmin hk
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

/-- Trees on two and three leaves under one AND gate `G` at six inputs (`Pair23`
with six-input bounds). -/
structure Pair23Six (C : Circuit) (G L R Q a b c d e : Nat) : Prop where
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
  ha : a < 6
  hb : b < 6
  hc : c < 6
  hd : d < 6
  he : e < 6
  hab : a ≠ b
  hcd : c ≠ d

/-- **Two shared leaves** at six inputs (`shared_two_false`): if `R = L ⊕ x_f ⊕ k`,
the AND over `L, R` is one AND on `L` and `x_f`, and `R, Q` die. -/
theorem shared_two_false6 (r : Nat) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C)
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
  have hcomp' : ∀ x, circuitOutput (L4R3ReplaceGateAt.replaceGateAt G G' C) x = MOD 3 r 6 x := by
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
    (MOD3_not_const _ 6 (by omega)) (MOD3_not_proj _ 6 (by omega)) hwf' hcomp' [R, Q]
    (fun _ => false) hP
    (fun p0 hp0 => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp0; omega)
    (by omega) (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) []
    (by simp; omega) (fun q0 hq0 => by simp at hq0)
  have := hmin.minimal d hdwf hdcomp
  simp only [List.length_cons, List.length_nil] at hdlen
  omega

/-- **Trees on two and three leaves under one AND** at six inputs
(`pair23_false`). A leaf of `L` outside the leaves of `R` is read twice
(`input_blocker3_false6`), and fixing the pair of `L` deletes `G`, `R`, `Q`,
`L`, the leaf's second reader and an exit (`fix_pair_dead6`). Otherwise
`R = L ⊕ x_f` up to a constant (`shared_two_false6`). -/
theorem pair23_false6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) {G L R Q a b c d e : Nat}
    (h : Pair23Six C G L R Q a b c d e) : False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
  have hno := KnuthSix.six_no_menu r hδ hlen
  have hK : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  have hstr := KnuthGeneral.counterexample_structure_ih (n := 6) (r := r) (by omega) (by omega)
    KnuthGeneral.kBelow_six hmin (by omega)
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
  · obtain ⟨ℓ, ℓ', hℓ, hℓ', hℓℓ', hLr, hℓc, hℓd, hℓe⟩ : ∃ ℓ ℓ', ℓ < 6 ∧ ℓ' < 6 ∧ ℓ ≠ ℓ' ∧
        KnuthMixedReaders.ReadsPair (C.getD L GATE_DEFAULT) ℓ' ℓ ∧ ℓ ≠ c ∧ ℓ ≠ d ∧ ℓ ≠ e := by
      rcases hout with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact ⟨a, b, h.ha, h.hb, h.hab, h.readsL.symm, h1, h2, h3⟩
      · exact ⟨b, a, h.hb, h.ha, Ne.symm h.hab, h.readsL, h1, h2, h3⟩
    -- The leaf `ℓ` is read twice: read once, it would be blocked by `R`.
    have hℓ2 : inpOutDeg C ℓ = 2 := by
      rcases hstr.2.2.2.2.1 ℓ hℓ with h1 | h2
      · exfalso
        obtain ⟨bb, hbb⟩ : ∃ bb, ((C.getD G GATE_DEFAULT).lhs = .gate R ∧ bb = α) ∨
            ((C.getD G GATE_DEFAULT).rhs = .gate R ∧ bb = β) := by
          rcases h.opsG with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ⟨β, Or.inr ⟨h2, rfl⟩⟩
          · exact ⟨α, Or.inl ⟨h1, rfl⟩⟩
        refine input_blocker3_false6 r hwf hmin.computes ℓ hℓ (fun q => q = L) G h.hG α β γ bb
          hfG R hbb (fun q hq hread => ?_) (fun q s hq hs hread => ?_)
          (fun he' => hLR (Eq.symm he')) (by show ¬ (C.length - 1 = L); omega)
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
    obtain ⟨σ, D, dmin, dlen, dback, hσ4, hσ5, dget⟩ :=
      KnuthMixedReaders.exists_pair_last (k := 4) hmin (by omega : ℓ' < 4 + 2)
        (by omega : ℓ < 4 + 2) (Ne.symm hℓℓ')
    have hσ5' : σ ℓ = 5 := hσ5
    have hgetD : ∀ p, p < C.length →
        D.getD p GATE_DEFAULT = relabelGate σ (C.getD p GATE_DEFAULT) := by
      intro p hp
      rw [getD_eq_get_of_lt D p (by omega), getD_eq_get_of_lt C p hp, dget p hp (by omega)]
    refine fix_pair_dead6 r dmin (fun hw => hno (dback hw)) (Q := L) (H := G) (by omega)
      (by rw [hgetD L h.hL]; exact hfL) ?_ (by omega) (by rw [hgetD G h.hG]; exact hfG) ?_
      [R, Q] ?_ ?_ [S] ?_ ?_ (by simp)
    · rw [hgetD L h.hL]
      have := hLr.relabel σ
      rwa [hσ4, hσ5'] at this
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
      exact KnuthMixedReaders.relabel_reads_inp hσ5' hSr
    · exact nodup_five (by omega) (by omega) (by omega) hGS (by omega) (Ne.symm hLR) hRS
        (Ne.symm hLQ) hQS (Ne.symm hSL)
  · have hpairs : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
      rintro (⟨hac, hbd⟩ | ⟨had, hbc⟩)
      · refine KnuthSix.six_pair_readers_false r hδ C hmin hlen h.hc h.hd h.hcd h.hL
          h.hQ hLQ ?_ (by rw [← getD_ops h.hQ]; exact h.readsQ)
        rw [← getD_ops h.hL, ← hac, ← hbd]
        exact h.readsL
      · refine KnuthSix.six_pair_readers_false r hδ C hmin hlen h.hc h.hd h.hcd h.hL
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
    exact shared_two_false6 r hmin h.hG hfG h.opsG hLG hRG hQR hLR hLQ h.onlyR h.onlyQ hRv'

/-- **An AND first gate** is impossible at six inputs: an input operand makes it
`mv`, whose gate operand is shared (`and_reader_operand_shared`); two input
XORs are `no_intersecting_pair`, `no_disjoint_pair`; an input XOR and a chain
is `pair23_false6`. -/
theorem first_and6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) (hnoAND : NoInputAnd C)
    (hone : OneNonfeeding C) {v mv : Nat} (hv : v < 6) (hdegv : inpOutDeg C v = 2)
    (hport : ∀ g i, g < C.length → ∀ a b cc : Bool,
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      ((C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) →
      i = v ∧ g = mv)
    {G : Nat} (hG : G < C.length) (hfirst : ∀ k, k < G → PrivXor C k) {α β γ : Bool}
    (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ) : False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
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
    have hne := KnuthDeadOperand.and_reader_operand_shared (m := 5) (by omega) hmin
      (KnuthSix.six_no_menu r hδ hlen) v (by omega) (by omega) G hG α β γ
      (by rw [← getD_ops hG]; exact hfG) (by rw [← getD_ops hG, ← hiv]; exact hi) k (by omega)
      (by rw [← getD_ops hG]; exact hk)
    exact hne (outDeg_eq_one hG (refs_of_reads hk) honly)
  obtain ⟨hwl, hwr⟩ := wire_cases6 r hmin hG
  rcases hwl with ⟨i, hl, _⟩ | ⟨k1, hl⟩ <;> rcases hwr with ⟨j, hr, _⟩ | ⟨k2, hr⟩
  · exact hnoAND G hG α β γ i j hfG hl hr
  · exact input_gate i k2 (Or.inl ⟨hl, hr⟩)
  · exact input_gate j k1 (Or.inr ⟨hl, hr⟩)
  have hk12 : k1 ≠ k2 := fun h => hnd (by rw [hl, hr, h])
  obtain ⟨hk1G, ⟨s1, hf1⟩, honly1⟩ := operand_first hwf hfirst hG (Nat.le_refl G) (Or.inl hl)
  obtain ⟨hk2G, ⟨s2, hf2⟩, honly2⟩ := operand_first hwf hfirst hG (Nat.le_refl G) (Or.inr hr)
  have hk1 : k1 < C.length := by omega
  have hk2 : k2 < C.length := by omega
  rcases xor_shape6 r hmin hone hfirst hk1 hk1G hf1 with
    ⟨a, b, hr1, ha, hb, hab⟩ |
    ⟨Q1, e1, c1, d1, hops1, he1, hQ1, hxQ1, honlyQ1, hnQ1, hrQ1, hc1, hd1, hcd1⟩ <;>
  rcases xor_shape6 r hmin hone hfirst hk2 hk2G hf2 with
    ⟨c, d, hr2, hc, hd, hcd⟩ |
    ⟨Q2, e2, c2, d2, hops2, he2, hQ2, hxQ2, honlyQ2, hnQ2, hrQ2, hc2, hd2, hcd2⟩
  · have hcfg : XorPairUnderAnd C k1 k2 G :=
      ⟨hk1, hk2, hG, ⟨s1, hf1⟩, ⟨s2, hf2⟩, ⟨α, β, γ, hfG⟩, Or.inl ⟨hl, hr⟩, honly1, honly2⟩
    have same_pair : KnuthMixedReaders.ReadsPair (C.getD k2 GATE_DEFAULT) a b → False :=
      fun h' => KnuthSix.six_pair_readers_false r hδ C hmin hlen ha hb hab hk1 hk2 hk12
        (by rw [← getD_ops hk1]; exact hr1) (by rw [← getD_ops hk2]; exact h')
    by_cases hac : a = c
    · subst hac
      by_cases hbd : b = d
      · subst hbd
        exact same_pair hr2
      · exact KnuthSix.no_intersecting_pair r hδ hmin hlen hcfg hr1 hr2 ha hb hd hab hcd hbd
    by_cases had : a = d
    · subst had
      by_cases hbc : b = c
      · subst hbc
        exact same_pair hr2.symm
      · exact KnuthSix.no_intersecting_pair r hδ hmin hlen hcfg hr1 hr2.symm ha hb hc hab hac
          hbc
    by_cases hbc : b = c
    · subst hbc
      exact KnuthSix.no_intersecting_pair r hδ hmin hlen hcfg hr1.symm hr2 hb ha hd
        (Ne.symm hab) hcd had
    by_cases hbd : b = d
    · subst hbd
      exact KnuthSix.no_intersecting_pair r hδ hmin hlen hcfg hr1.symm hr2.symm hb ha hc
        (Ne.symm hab) (Ne.symm hcd) hac
    exact KnuthSix.no_disjoint_pair r hδ hmin hlen hcfg hr1 hr2 ha hb hc hd hab hcd hac had hbc
      hbd
  · exact pair23_false6 r hδ hmin hlen ⟨hG, ⟨α, β, γ, hfG⟩, Or.inl ⟨hl, hr⟩, hk1, ⟨s1, hf1⟩,
      hr1, honly1, hk2, ⟨s2, hf2⟩, hops2, honly2, hQ2, hxQ2, hrQ2, honlyQ2, ha, hb, hc2, hd2,
      he2, hab, hcd2⟩
  · exact pair23_false6 r hδ hmin hlen ⟨hG, ⟨α, β, γ, hfG⟩, Or.inr ⟨hl, hr⟩, hk2, ⟨s2, hf2⟩,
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

theorem branch_Ib6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) (hnoAND : NoInputAnd C)
    {v sv mv : Nat} (hsv : sv < C.length) (hmv : mv < C.length) {s : Bool}
    (hfs : (C.getD sv GATE_DEFAULT).fn = .xorLike s)
    (hrs : (C.getD sv GATE_DEFAULT).lhs = .inp v ∨ (C.getD sv GATE_DEFAULT).rhs = .inp v)
    {a0 b0 c0 : Bool} (hfm : (C.getD mv GATE_DEFAULT).fn = .andLike a0 b0 c0)
    (hrm : (C.getD mv GATE_DEFAULT).lhs = .inp v ∨ (C.getD mv GATE_DEFAULT).rhs = .inp v) :
    False := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
  have hK : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  have hstr := KnuthGeneral.counterexample_structure_ih (n := 6) (r := r) (by omega) (by omega)
    KnuthGeneral.kBelow_six hmin (by omega)
  have h12 : C.length = 12 := hstr.1
  have hopsm := no_extra_input_operand_of_lengthMinimal hmin hprof hmv
  rw [← getD_ops hmv] at hopsm
  have hv : v < 6 := by
    rcases hrm with h | h
    · exact hopsm.1 v h
    · exact hopsm.2 v h
  have hdeg : inpOutDeg C v = 2 := by
    rcases hstr.2.2.2.2.1 v hv with h1 | h2
    · exfalso
      have := KnuthInputAND.only_reader_getD h1 hmv hrm sv hsv (by
        intro he
        rw [he, hfm] at hfs
        cases hfs)
      rw [refsInpB_of_reads hrs] at this
      cases this
    · exact h2
  have hport : ∀ g i, g < C.length → ∀ a b cc : Bool,
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      ((C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) →
      i = v ∧ g = mv :=
    fun g i hg a b cc hfg hgi => and_reads_input6 r hδ hmin hlen hnoAND hv hdeg hsv hmv hfs
      (refsInpB_of_reads hrs) hfm (refsInpB_of_reads hrm) hg hfg hgi
  have hone : OneNonfeeding C := one_nonfeeding6 r hδ hmin hlen hnoAND
    (fun g hg a b cc hfg i hgi => (hport g i hg a b cc hfg hgi).1)
  obtain ⟨G, hG, hnot, hfirst⟩ := exists_first hwf (by omega)
  obtain ⟨fG, hfG⟩ : ∃ f, (C.getD G GATE_DEFAULT).fn = f := ⟨_, rfl⟩
  cases fG with
  | andLike α β γ => exact first_and6 r hδ hmin hlen hnoAND hone hv hdeg hport hG hfirst hfG
  | xorLike sG =>
      obtain ⟨q, a, b, c, hch, hbr, hfeed⟩ := first_xor6 r hδ hmin hlen hone hG hnot hfirst hfG
      exact xor_first_false6 r hδ hmin hlen hv hmv (by rw [hfm]; rfl) (refsInpB_of_reads hrm)
        hch (mixed_chain6 r hδ hmin hlen hv hdeg hsv hmv hfs (refsInpB_of_reads hrs) hfm
          (refsInpB_of_reads hrm) hch) hbr hfeed

end KnuthSixMixed
