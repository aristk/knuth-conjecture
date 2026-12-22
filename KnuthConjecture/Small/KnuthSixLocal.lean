import KnuthConjecture.Small.KnuthF3
import KnuthConjecture.Small.KnuthOnceAnd
import KnuthConjecture.Small.KnuthOncePlus

set_option autoImplicit false
namespace KnuthSix
open KnuthMenu KnuthMenuLemmas KnuthCritTransfer KnuthHeightLemma
open L4GraphReducedMinimal L4ActualGraphCounts

theorem MOD6_true_two_fixed (r : Nat) {c d : Nat} (_hc : c < 6) (_hd : d < 6)
    (hcd : c ≠ d) (vc vd : Bool) :
    ∃ x, x c = vc ∧ x d = vd ∧ MOD 3 r 6 x = true := by
  obtain ⟨a, ha, havoid⟩ := KnuthOncePlus.exists_outside_list 6 [c, d] (by simp)
  obtain ⟨b, hb, hbavoid⟩ := KnuthOncePlus.exists_outside_list 6 [c, d, a] (by simp)
  have hac : a ≠ c := by intro he; exact havoid (by simp [he])
  have had : a ≠ d := by intro he; exact havoid (by simp [he])
  have hbc : b ≠ c := by intro he; exact hbavoid (by simp [he])
  have hbd : b ≠ d := by intro he; exact hbavoid (by simp [he])
  have hba : b ≠ a := by intro he; exact hbavoid (by simp [he])
  let base := upd (upd (fun _ => false) c vc) d vd
  obtain ⟨va, vb, hmod⟩ := KnuthOnceAnd.MOD3_two_flat_nonzero 6 r a b ha hb hba.symm base
  refine ⟨upd (upd base b vb) a va, ?_, ?_, hmod⟩
  · simp [upd, base, Ne.symm hac, Ne.symm hbc, hcd]
  · simp [upd, base, Ne.symm had, Ne.symm hbd]

theorem fix5_getD {C : Circuit} (bb : Bool) {q : Nat} (hq : q < C.length) :
    (fixInput 5 bb C).getD q GATE_DEFAULT =
      fixInputGate 5 bb (C.getD q GATE_DEFAULT) :=
  KnuthF3.fix_getD 5 bb C hq

theorem input_blocker_false (r : Nat) {C : Circuit} (hwf : WFFrom 0 C)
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
    (hSu : ¬ S u) (hlast : ¬ S (C.length - 1)) {c d : Nat} (hc : c < 6) (hd : d < 6)
    (hcd : c ≠ d) (vc vd : Bool)
    (hval : ∀ x, x c = vc → x d = vd → (runCircuitAux x [] C).getD u false = bb) : False := by
  obtain ⟨x, hxc, hxd, hmod⟩ := MOD6_true_two_fixed r hc hd hcd vc vd
  have h0 := KnuthOutputGuard.chain_blocked_zero 6 r C hwf hcomp z hz S M hM a b cc bb hfn
    (.gate u) hbb hin hS (fun h => Wire.noConfusion h) (fun k hk => by cases hk; exact hSu)
    hlast x (hval x hxc hxd)
  rw [hmod] at h0
  cases h0

theorem parity_blocker_false (r : Nat) {C : Circuit} (hwf : WFFrom 0 C)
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
    (hSu : ¬ S u) (hlast : ¬ S (C.length - 1))
    (hu : u < C.length) {s : Bool} (hfu : (C.getD u GATE_DEFAULT).fn = .xorLike s) {c d : Nat}
    (hc : c < 6) (hd : d < 6) (hcd : c ≠ d)
    (hru : KnuthMixedReaders.ReadsPair (C.getD u GATE_DEFAULT) c d) : False :=
  input_blocker_false r hwf hcomp z hz S M hM a b cc bb hfn u hbb hin hS hSu hlast hc hd hcd
    (xor bb s) false (fun x hxc hxd => by
      rw [xor_value hwf hu hfu hru x, hxc, hxd]
      cases bb <;> cases s <;> rfl)

theorem intersect_fix_last (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) {Q R H z b : Nat}
    (hcfg : XorPairUnderAnd C Q R H)
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) z 5)
    (hRr : KnuthMixedReaders.ReadsPair (C.getD R GATE_DEFAULT) z b)
    (hz4 : z ≠ 5) (hb4 : b ≠ 5) (hdeg : 2 ≤ inpOutDeg C 5) : False := by
  have hwf := hmin.wf
  obtain ⟨β0, hβ0⟩ := fixThr_delta_zero 6 r hδ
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
  let c1 := fixInput 5 β0 C
  have hwf1 : WFFrom 0 c1 := WFFrom_fixInput 0 5 β0 C hwf
  have hlen1 : c1.length = C.length := fixInput_length 5 β0 C
  have hcomp1 : ∀ x, circuitOutput c1 x = MOD 3 (r + 2 * bn β0) 5 x := by
    intro x
    rw [circuitOutput_fixInput, hmin.computes, MOD_fixLast]
  have hvQ : ∀ x, (runCircuitAux x [] c1).getD Q false = xor (x z) (xor β0 sQ) := by
    intro x
    rw [gate_value hwf1 (by rw [hlen1]; exact hQ) x, fix5_getD β0 hQ]
    show evalGate (C.getD Q GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 5 β0 (C.getD Q GATE_DEFAULT).lhs))
      (getWire x _ (fixInputWire 5 β0 (C.getD Q GATE_DEFAULT).rhs)) = _
    rw [hfQ]
    rcases hQr with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]
      simp only [fixInputWire, hz4, ite_false, ite_true, getWire, evalGate, Bool.xor_assoc]
    · rw [hl, hr]
      simp only [fixInputWire, hz4, ite_false, ite_true, getWire, evalGate]
      cases x z <;> cases β0 <;> cases sQ <;> rfl
  have hvR : ∀ x, (runCircuitAux x [] c1).getD R false = xor (xor (x z) (x b)) sR := by
    intro x
    rw [gate_value hwf1 (by rw [hlen1]; exact hR) x, fix5_getD β0 hR]
    show evalGate (C.getD R GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 5 β0 (C.getD R GATE_DEFAULT).lhs))
      (getWire x _ (fixInputWire 5 β0 (C.getD R GATE_DEFAULT).rhs)) = _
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
    rw [fix5_getD β0 hH]
    rcases hcfg.ops with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · refine ⟨.andLike (xor (xor β0 sQ) α) (!(xor (xor (xor β0 sQ) α) (xor sR β))) γ,
        fun x => ?_⟩
      show _ = evalGate (C.getD H GATE_DEFAULT).fn
        (getWire x _ (fixInputWire 5 β0 (C.getD H GATE_DEFAULT).lhs))
        (getWire x _ (fixInputWire 5 β0 (C.getD H GATE_DEFAULT).rhs))
      rw [hfH, hl, hr]
      show _ = evalGate (.andLike α β γ) ((runCircuitAux x [] c1).getD Q false)
        ((runCircuitAux x [] c1).getD R false)
      rw [hvQ x, hvR x, and_shear']
    · refine ⟨.andLike (xor (xor β0 sQ) β) (!(xor (xor (xor β0 sQ) β) (xor sR α))) γ,
        fun x => ?_⟩
      show _ = evalGate (C.getD H GATE_DEFAULT).fn
        (getWire x _ (fixInputWire 5 β0 (C.getD H GATE_DEFAULT).lhs))
        (getWire x _ (fixInputWire 5 β0 (C.getD H GATE_DEFAULT).rhs))
      rw [hfH, hl, hr]
      show _ = evalGate (.andLike α β γ) ((runCircuitAux x [] c1).getD R false)
        ((runCircuitAux x [] c1).getD Q false)
      rw [hvQ x, hvR x, evalGate_and_swap α β γ, and_shear']
  let H' : GateDef := { fn := φ', lhs := .inp z, rhs := .inp b }
  let c2 := L4R3ReplaceGateAt.replaceGateAt H H' c1
  have hlen2 : c2.length = C.length := by
    rw [L4R3ReplaceGateAt.replaceGateAt_length, hlen1]
  have hwf2 : WFFrom 0 c2 := L4R3ReplaceGateAt.WF_replaceGateAt c1 hwf1 H H' trivial trivial
  have hcomp2 : ∀ x, circuitOutput c2 x = MOD 3 (r + 2 * bn β0) 5 x := by
    intro x
    rw [L4R3ReplaceGateAt.circuitOutput_replaceGateAt c1 hwf1 H (by omega) H' trivial trivial
      (fun y => hφ' y) x, hcomp1]
  have hget2 : ∀ t, t < C.length → t ≠ H →
      c2.getD t GATE_DEFAULT = fixInputGate 5 β0 (C.getD t GATE_DEFAULT) := by
    intro t ht htH
    rw [replaceGateAt_getD c1 H H' t (by omega), ite_eq_right htH, fix5_getD β0 ht]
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
      rw [← KnuthMenuLemmas.refsGateB_fixInputGate 5 β0 _ p]
      rcases hread with h | h
      · exact KnuthCritical.refsGateB_of_lhs h
      · exact KnuthCritical.refsGateB_of_rhs h
  -- The other reader `q4` of input 5.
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
    (MOD3_not_const _ 5 (by omega)) (MOD3_not_proj _ 5 (by omega)) hwf2 hcomp2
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
      · exact Or.inl ⟨β0, by show fixInputWire 5 β0 _ = _; rw [h]; simp [fixInputWire]⟩
      · exact Or.inr ⟨β0, by show fixInputWire 5 β0 _ = _; rw [h]; simp [fixInputWire]⟩)
  have hK := knuthK_fix 5 r β0 (by omega)
  have hK6 : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  simp only [Nat.reduceAdd] at hK
  rw [hβ0, hK6] at hK
  have hlow := KnuthFiveExact.kLower_five (r + 2 * bn β0) d' hd'wf hd'comp
  simp only [List.length_cons, List.length_nil] at hd'len
  omega

theorem leaf_once_false (r : Nat) {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C)
    {Q R H a e c d : Nat} (hcfg : XorPairUnderAnd C Q R H)
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a e)
    (hRr : KnuthMixedReaders.ReadsPair (C.getD R GATE_DEFAULT) c d)
    (ha : a < 6) (hc : c < 6) (hd : d < 6) (hcd : c ≠ d) (hRQ : R ≠ Q)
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

theorem no_intersecting_pair (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) {Q R H z a b : Nat}
    (hcfg : XorPairUnderAnd C Q R H)
    (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) z a)
    (hRr : KnuthMixedReaders.ReadsPair (C.getD R GATE_DEFAULT) z b)
    (hz : z < 6) (ha : a < 6) (hb : b < 6) (hza : z ≠ a) (hzb : z ≠ b) (hab : a ≠ b) : False := by
  have hwf := hmin.wf
  by_cases ha2 : 2 ≤ inpOutDeg C a
  · let σ := swapIdx a 5
    have hwf' : WFFrom 0 (relabel σ C) := WFFrom_relabel σ 0 C hwf
    have hmin' : LengthMinimalFor (MOD 3 r 6) (relabel σ C) :=
      lengthMinimalFor_of_same_length hmin hwf'
        (computes_swap r 6 a 5 ha (by omega) C hmin.computes) (relabel_length σ C)
    have hσa : σ a = 5 := swapIdx_self a 5
    have hQr' : KnuthMixedReaders.ReadsPair ((relabel σ C).getD Q GATE_DEFAULT) (σ z) 5 := by
      rw [relabel_getD σ hcfg.hQ, ← hσa]
      exact hQr.relabel σ
    have hRr' : KnuthMixedReaders.ReadsPair ((relabel σ C).getD R GATE_DEFAULT) (σ z) (σ b) := by
      rw [relabel_getD σ hcfg.hR]
      exact hRr.relabel σ
    exact intersect_fix_last r hδ hmin' (by rw [relabel_length]; exact hlen) (hcfg.relabel σ)
      hQr' hRr' (fun h => hza ((swapIdx_eq_right a 5 z).mp h))
      (fun h => hab ((swapIdx_eq_right a 5 b).mp h).symm)
      (by rw [inpOutDeg_swap]; exact ha2)
  · have ha1 : inpOutDeg C a = 1 := by
      have := inputs_live_of_lengthMinimal hmin (MOD3_profile r 6 (by omega)) a ha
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

end KnuthSix
