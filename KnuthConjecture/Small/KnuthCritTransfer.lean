import KnuthConjecture.Small.KnuthCritical
import KnuthConjecture.Small.KnuthDeadOperand

set_option autoImplicit false
namespace KnuthCritTransfer
open KnuthMenu KnuthMenuLemmas KnuthShift KnuthShortenTrack KnuthCritical
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- A private three-leaf chain: `Q = x_a ⊕ x_b` is read only by `P = Q ⊕ x_c`. -/
def ChainAt (C : Circuit) (q p a b c : Nat) : Prop :=
  q < C.length ∧ p < C.length ∧
  (∃ s, (C.getD q GATE_DEFAULT).fn = .xorLike s) ∧
  (C.getD q GATE_DEFAULT).lhs = .inp a ∧ (C.getD q GATE_DEFAULT).rhs = .inp b ∧
  (∃ s, (C.getD p GATE_DEFAULT).fn = .xorLike s) ∧
  (((C.getD p GATE_DEFAULT).lhs = .gate q ∧ (C.getD p GATE_DEFAULT).rhs = .inp c) ∨
    ((C.getD p GATE_DEFAULT).lhs = .inp c ∧ (C.getD p GATE_DEFAULT).rhs = .gate q)) ∧
  ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) q = true → t = p

/-- A private pair: `P = Q ⊕ Q'` of two XOR gates, each read only by `P`. -/
def PairAt (C : Circuit) (p q q' : Nat) : Prop :=
  p < C.length ∧ (∃ s, (C.getD p GATE_DEFAULT).fn = .xorLike s) ∧
  (C.getD p GATE_DEFAULT).lhs = .gate q ∧ (C.getD p GATE_DEFAULT).rhs = .gate q' ∧
  (∃ s, (C.getD q GATE_DEFAULT).fn = .xorLike s) ∧
  (∃ s, (C.getD q' GATE_DEFAULT).fn = .xorLike s) ∧
  (∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) q = true → t = p) ∧
  ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) q' = true → t = p

theorem crit_no_chain {D : Circuit} (hD : Crit D) {q p a b c : Nat} : ¬ ChainAt D q p a b c := by
  rintro ⟨_, hp, ⟨s, hfq⟩, hlq, hrq, ⟨s', hfp⟩, hpq, honly⟩
  exact crit_K3_chain hD hp hfq hlq hrq hfp hpq honly

theorem crit_no_pair {D : Circuit} (hD : Crit D) {p q q' : Nat} : ¬ PairAt D p q q' := by
  rintro ⟨hp, ⟨s, hfp⟩, hl, hr, ⟨sq, hfq⟩, ⟨sq', hfq'⟩, honly, honly'⟩
  exact crit_K3_pair hD hp hfp hl hr hfq hfq' honly honly'

theorem fix4_getD {C : Circuit} (bb : Bool) {q : Nat} (hq : q < C.length) :
    (fixInput 4 bb C).getD q GATE_DEFAULT = fixInputGate 4 bb (C.getD q GATE_DEFAULT) :=
  getD_map_gate _ C hq

theorem reads_of_refsGateB {gd : GateDef} {k : Nat} (h : refsGateB gd k = true) :
    gd.lhs = .gate k ∨ gd.rhs = .gate k := by
  simpa [refsGateB] using h

theorem reads_of_refsInpB {gd : GateDef} {i : Nat} (h : refsInpB gd i = true) :
    gd.lhs = .inp i ∨ gd.rhs = .inp i := by
  simpa [refsInpB] using h

theorem refsInpB_of_reads {gd : GateDef} {i : Nat} (h : gd.lhs = .inp i ∨ gd.rhs = .inp i) :
    refsInpB gd i = true := by
  unfold refsInpB
  rcases h with h | h <;> rw [h] <;> simp

theorem xor_of_isAndFn {fn : GateFn} (h : isAndFn fn = false) : ∃ s, fn = .xorLike s := by
  cases fn with
  | xorLike s => exact ⟨s, rfl⟩
  | andLike a b c => cases h

theorem and_of_isAndFn {fn : GateFn} (h : isAndFn fn = true) : ∃ a b c, fn = .andLike a b c := by
  cases fn with
  | xorLike s => cases h
  | andLike a b c => exact ⟨a, b, c, rfl⟩

theorem kindB_of_xor {g : GateDef} {s : Bool} (h : g.fn = .xorLike s) (b : Bool) :
    kindB b g = !b := by
  unfold kindB
  rw [h]
  cases b <;> rfl

theorem kindB_of_and {g : GateDef} {a b' c : Bool} (h : g.fn = .andLike a b' c) (b : Bool) :
    kindB b g = b := by
  unfold kindB
  rw [h]
  cases b <;> rfl

theorem kin_cons (b : Bool) (c : Circuit) (p : Nat) (l : List Nat) :
    kin b c (p :: l) = (if kindB b (c.getD p GATE_DEFAULT) then 1 else 0) + kin b c l := by
  unfold kin
  cases hP : kindB b (c.getD p GATE_DEFAULT)
  · rw [filter_cons_false (fun q => kindB b (c.getD q GATE_DEFAULT)) _ hP,
      ite_eq_right Bool.false_ne_true]
    omega
  · rw [filter_cons_true (fun q => kindB b (c.getD q GATE_DEFAULT)) _ hP, ite_eq_left rfl,
      List.length_cons]
    omega

theorem gateOutDeg_fixInput (C : Circuit) (bb : Bool) (k : Nat) :
    gateOutDeg (fixInput 4 bb C) k = gateOutDeg C k := by
  rw [← gateReaders_length, ← gateReaders_length]
  exact congrArg List.length (gateReaders_map C k _ (fun gd => refsGateB_fixInputGate 4 bb gd k))

theorem kin_eq_of_mem_iff (b : Bool) (c : Circuit) {l l' : List Nat} (hl : l.Nodup)
    (hl' : l'.Nodup) (hmem : ∀ q, q ∈ l ↔ q ∈ l') : kin b c l = kin b c l' := by
  have key : ∀ l l' : List Nat, l.Nodup → (∀ q, q ∈ l → q ∈ l') → kin b c l ≤ kin b c l' := by
    intro l l' hl hsub
    exact L4R9ListCore.nodup_subset_length_le _ _ (hl.filter _) (fun q hq => by
      obtain ⟨hq, hk⟩ := List.mem_filter.mp hq
      exact List.mem_filter.mpr ⟨hsub q hq, hk⟩)
  exact Nat.le_antisymm (key l l' hl (fun q hq => (hmem q).mp hq))
    (key l' l hl' (fun q hq => (hmem q).mpr hq))

/-- Two circuits agreeing in kind outside `S` have equal kind counts outside `S`. -/
theorem kcount_add_kin {c c' : Circuit} (b : Bool) (hlen : c'.length = c.length)
    {S : List Nat} (hnd : S.Nodup) (hS : ∀ q ∈ S, q < c.length)
    (hkind : ∀ q, q < c.length → q ∉ S →
      isAndFn (c'.getD q GATE_DEFAULT).fn = isAndFn (c.getD q GATE_DEFAULT).fn) :
    kcount b c' + kin b c S = kcount b c + kin b c' S := by
  have hsplit : ∀ e : Circuit, e.length = c.length →
      kcount b e = kin b e S +
        kin b e ((List.range c.length).filter (fun q => !decide (q ∈ S))) := by
    intro e he
    show kin b e (List.range e.length) = _
    rw [he, kin_split b e (fun q => decide (q ∈ S)) (List.range c.length),
      kin_eq_of_mem_iff b e (List.nodup_range.filter _) hnd (fun q => by
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hS q h, h⟩⟩)]
  rw [hsplit c' hlen, hsplit c rfl, kin_congr b (c := c) (c' := c')
    (S := (List.range c.length).filter (fun q => !decide (q ∈ S))) (fun q hq => by
      obtain ⟨hq, hn⟩ := List.mem_filter.mp hq
      exact hkind q (List.mem_range.mp hq) (by simpa using hn))]
  omega

/-- A shortening of `c0` is one of `c` if both agree on the survivors and a
deleted position of `c0` reads no gate that the same position of `c` does not
read. -/
theorem graphTracked_congr {c0 c d : Circuit} {S : List Nat} {π : Nat → Nat}
    (h : GraphTracked c0 S d π) (hlen : c0.length = c.length)
    (hsame : ∀ q, q < c.length → q ∉ S → c0.getD q GATE_DEFAULT = c.getD q GATE_DEFAULT)
    (hrefs : ∀ p ∈ S, ∀ k, refsGateB (c0.getD p GATE_DEFAULT) k = true →
      refsGateB (c.getD p GATE_DEFAULT) k = true) :
    GraphTracked c S d π := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun q hq hqS => h1 q (by omega) hqS,
    fun q q' hqS hq'S hlt hq' => h2 q q' hqS hq'S hlt (by omega),
    fun q hq hqS => by rw [← hsame q hq hqS]; exact h3 q (by omega) hqS,
    fun q k hq hqS hkS => by rw [← hsame q hq hqS]; exact h4 q k (by omega) hqS hkS,
    fun k hk hkS hno => ?_⟩
  have hno0 : ∀ p ∈ S, refsGateB (c0.getD p GATE_DEFAULT) k = false := by
    intro p hp
    cases hr : refsGateB (c0.getD p GATE_DEFAULT) k
    · rfl
    · have := hno p hp
      rw [hrefs p hp k hr] at this
      cases this
  rw [h5 k (by omega) hkS hno0]
  unfold gateOutDeg
  rw [hlen]
  congr 1
  apply List.filter_congr
  intro q hq
  by_cases hqS : q ∈ S
  · rw [hno0 q hqS, hno q hqS]
  · rw [hsame q (List.mem_range.mp hq) hqS]

/-- **Critical remainder.** Fixing input 4 of `C` at `bb` and deleting the
positions `S` leaves the critical circuit `d`; `π` maps the survivors
(`GraphTracked`), and the kinds are counted exactly. -/
structure CritRemainder (C : Circuit) (bb : Bool) (S : List Nat) (d : Circuit)
    (π : Nat → Nat) : Prop where
  wfC : WFFrom 0 C
  S_lt : ∀ q ∈ S, q < C.length
  crit : Crit d
  graph : GraphTracked (fixInput 4 bb C) S d π
  acount : Acount d + kin true C S = Acount C
  xcount : Xcount d + kin false C S = Xcount C

/-- **Critical remainder through an intermediate circuit.** The shortening may
run on a circuit `c0` for the fixed target whose survivors are the fixed gates
of `C` and whose deleted positions read no gate their originals do not (for
example `constify` of positions in `S`). At threshold 4, three positions of `S`
`LocalDegen` in `c0` are deleted exactly and leave a critical remainder. -/
theorem critRemainder_of_intermediate (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) (bb : Bool)
    (hthr : fixThr 5 r bb = 4) {c0 : Circuit} (hwf0 : WFFrom 0 c0)
    (hcomp0 : ∀ x, circuitOutput c0 x = MOD 3 (r + 2 * bn bb) 4 x)
    (hlen0 : c0.length = C.length) {S : List Nat}
    (hsame : ∀ q, q < C.length → q ∉ S →
      c0.getD q GATE_DEFAULT = fixInputGate 4 bb (C.getD q GATE_DEFAULT))
    (hrefs : ∀ p ∈ S, ∀ k, refsGateB (c0.getD p GATE_DEFAULT) k = true →
      refsGateB (C.getD p GATE_DEFAULT) k = true)
    (hnd : S.Nodup) (hS3 : 3 ≤ S.length) (hS : ∀ q ∈ S, q < C.length ∧ LocalDegen c0 q) :
    S.length = 3 ∧ ∃ d π, CritRemainder C bb S d π := by
  have hC9 := (KnuthFiveLower.nine_gate_slack r C hmin hlen).1
  obtain ⟨d, hdwf, hdcomp, hdlen, _, _, hexact⟩ :=
    shorten_graph_exact (MOD3_not_const _ 4 (by omega)) (MOD3_not_proj _ 4 (by omega))
      hwf0 hcomp0 hnd (fun q hq => ⟨by rw [hlen0]; exact (hS q hq).1, (hS q hq).2⟩)
  have hK5 : knuthK 5 r = 10 := by simp [knuthK, knuthDelta, hδ]
  have hK : knuthK 4 (r + 2 * bn bb) + 4 = 10 := by
    have h := knuthK_fix 4 r bb (by omega)
    simp only [Nat.reduceAdd] at h
    rw [hthr, hK5] at h
    exact h
  have hlow := kLower_four (r + 2 * bn bb) d hdwf hdcomp
  rw [hlen0] at hdlen
  have hd6 : d.length = 6 := by omega
  have hS3' : S.length = 3 := by omega
  obtain ⟨hA', hX', π, hG⟩ := hexact (by rw [hlen0]; omega)
  have hres : (r + 2 * bn bb) % 3 = 2 := by
    have h6 : knuthK 4 (r + 2 * bn bb) = 6 := by omega
    rw [knuthK_four] at h6
    split at h6 <;> omega
  have hSlt : ∀ q ∈ S, q < C.length := fun q hq => (hS q hq).1
  have hcnt := fun b => kcount_add_kin b hlen0 hnd hSlt (fun q hq hqS => by
    rw [hsame q hq hqS]
    rfl)
  refine ⟨hS3', d, π, ⟨hmin.wf, hSlt,
    ⟨hdwf, fun x => by rw [hdcomp, MOD_mod_residue, hres], hd6⟩,
    graphTracked_congr hG (by rw [hlen0, fixInput_length])
      (fun q hq hqS => by
        rw [fixInput_length] at hq
        rw [hsame q hq hqS, fix4_getD bb hq])
      (fun p hp k hk => by
        rw [fix4_getD bb (hSlt p hp), KnuthMenuLemmas.refsGateB_fixInputGate]
        exact hrefs p hp k hk), ?_, ?_⟩⟩
  · have h1 := hcnt true
    rw [kcount_true, kcount_true] at h1
    omega
  · have h1 := hcnt false
    rw [kcount_false, kcount_false] at h1
    omega

/-- In the nine-gate counterexample, a fixation of input 4 at the bit with
threshold 4 that makes three positions `LocalDegen` deletes exactly these and
leaves a critical remainder. -/
theorem critRemainder_exists (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) (bb : Bool)
    (hthr : fixThr 5 r bb = 4) {S : List Nat} (hnd : S.Nodup) (hS3 : 3 ≤ S.length)
    (hS : ∀ q ∈ S, q < C.length ∧ LocalDegen (fixInput 4 bb C) q) :
    S.length = 3 ∧ ∃ d π, CritRemainder C bb S d π :=
  critRemainder_of_intermediate r hδ hmin hlen bb hthr (WFFrom_fixInput 0 4 bb C hmin.wf)
    (fun x => by rw [circuitOutput_fixInput, hmin.computes, MOD_fixLast])
    (fixInput_length 4 bb C) (fun q hq _ => fix4_getD bb hq)
    (fun p hp k hk => by
      rwa [fix4_getD bb (hS p hp).1, KnuthMenuLemmas.refsGateB_fixInputGate] at hk)
    hnd hS3 hS

namespace CritRemainder
variable {C : Circuit} {bb : Bool} {S : List Nat} {d : Circuit} {π : Nat → Nat}

theorem lt (h : CritRemainder C bb S d π) {q : Nat} (hq : q < C.length) (hqS : q ∉ S) :
    π q < d.length :=
  h.graph.1 q (by rw [fixInput_length]; exact hq) hqS

theorem mono (h : CritRemainder C bb S d π) {q q' : Nat} (hqS : q ∉ S) (hq'S : q' ∉ S)
    (hlt : q < q') (hq' : q' < C.length) : π q < π q' :=
  h.graph.2.1 q q' hqS hq'S hlt (by rw [fixInput_length]; exact hq')

theorem inj (h : CritRemainder C bb S d π) {q q' : Nat} (hq : q < C.length)
    (hq' : q' < C.length) (hqS : q ∉ S) (hq'S : q' ∉ S) (he : π q = π q') : q = q' := by
  rcases Nat.lt_trichotomy q q' with hlt | heq | hgt
  · have := h.mono hqS hq'S hlt hq'
    omega
  · exact heq
  · have := h.mono hq'S hqS hgt hq
    omega

theorem survives (h : CritRemainder C bb S d π) {q : Nat} (hq : q < C.length) (hqS : q ∉ S) :
    Survives (fixInputGate 4 bb (C.getD q GATE_DEFAULT)) (d.getD (π q) GATE_DEFAULT) := by
  have := h.graph.2.2.1 q (by rw [fixInput_length]; exact hq) hqS
  rwa [fix4_getD bb hq] at this

/-- A survivor keeps its kind. -/
theorem kind (h : CritRemainder C bb S d π) {q : Nat} (hq : q < C.length) (hqS : q ∉ S) :
    isAndFn (d.getD (π q) GATE_DEFAULT).fn = isAndFn (C.getD q GATE_DEFAULT).fn :=
  (h.survives hq hqS).1

theorem xor_at (h : CritRemainder C bb S d π) {q : Nat} (hq : q < C.length) (hqS : q ∉ S)
    {s : Bool} (hfq : (C.getD q GATE_DEFAULT).fn = .xorLike s) :
    ∃ s', (d.getD (π q) GATE_DEFAULT).fn = .xorLike s' := by
  have hk := h.kind hq hqS
  rw [hfq] at hk
  exact xor_of_isAndFn hk

theorem and_at (h : CritRemainder C bb S d π) {q : Nat} (hq : q < C.length) (hqS : q ∉ S)
    {a b cc : Bool} (hfq : (C.getD q GATE_DEFAULT).fn = .andLike a b cc) :
    ∃ a' b' c', (d.getD (π q) GATE_DEFAULT).fn = .andLike a' b' c' := by
  have hk := h.kind hq hqS
  rw [hfq] at hk
  exact and_of_isAndFn hk

theorem inp_lhs (h : CritRemainder C bb S d π) {q : Nat} (hq : q < C.length) (hqS : q ∉ S)
    {i : Nat} (hi : i ≠ 4) (hl : (C.getD q GATE_DEFAULT).lhs = .inp i) :
    (d.getD (π q) GATE_DEFAULT).lhs = .inp i := by
  apply (h.survives hq hqS).2.1 i
  show fixInputWire 4 bb (C.getD q GATE_DEFAULT).lhs = .inp i
  rw [hl]
  simp [fixInputWire, hi]

theorem inp_rhs (h : CritRemainder C bb S d π) {q : Nat} (hq : q < C.length) (hqS : q ∉ S)
    {i : Nat} (hi : i ≠ 4) (hr : (C.getD q GATE_DEFAULT).rhs = .inp i) :
    (d.getD (π q) GATE_DEFAULT).rhs = .inp i := by
  apply (h.survives hq hqS).2.2 i
  show fixInputWire 4 bb (C.getD q GATE_DEFAULT).rhs = .inp i
  rw [hr]
  simp [fixInputWire, hi]

theorem gate_lhs (h : CritRemainder C bb S d π) {q k : Nat} (hq : q < C.length) (hqS : q ∉ S)
    (hkS : k ∉ S) (hl : (C.getD q GATE_DEFAULT).lhs = .gate k) :
    (d.getD (π q) GATE_DEFAULT).lhs = .gate (π k) := by
  have := (h.graph.2.2.2.1 q k (by rw [fixInput_length]; exact hq) hqS hkS).1
  rw [fix4_getD bb hq] at this
  exact this (by show fixInputWire 4 bb _ = _; rw [hl]; rfl)

theorem gate_rhs (h : CritRemainder C bb S d π) {q k : Nat} (hq : q < C.length) (hqS : q ∉ S)
    (hkS : k ∉ S) (hr : (C.getD q GATE_DEFAULT).rhs = .gate k) :
    (d.getD (π q) GATE_DEFAULT).rhs = .gate (π k) := by
  have := (h.graph.2.2.2.1 q k (by rw [fixInput_length]; exact hq) hqS hkS).2
  rw [fix4_getD bb hq] at this
  exact this (by show fixInputWire 4 bb _ = _; rw [hr]; rfl)

theorem refs (h : CritRemainder C bb S d π) {q k : Nat} (hq : q < C.length) (hqS : q ∉ S)
    (hkS : k ∉ S) (hr : refsGateB (C.getD q GATE_DEFAULT) k = true) :
    refsGateB (d.getD (π q) GATE_DEFAULT) (π k) = true := by
  rcases reads_of_refsGateB hr with hl | hr'
  · exact KnuthCritical.refsGateB_of_lhs (h.gate_lhs hq hqS hkS hl)
  · exact KnuthCritical.refsGateB_of_rhs (h.gate_rhs hq hqS hkS hr')

/-- A survivor read by no deleted position keeps its number of readers. -/
theorem outDeg (h : CritRemainder C bb S d π) {k : Nat} (hk : k < C.length) (hkS : k ∉ S)
    (hno : ∀ p ∈ S, refsGateB (C.getD p GATE_DEFAULT) k = false) :
    gateOutDeg d (π k) = gateOutDeg C k := by
  rw [h.graph.2.2.2.2 k (by rw [fixInput_length]; exact hk) hkS (fun p hp => by
    rw [fix4_getD bb (h.S_lt p hp), KnuthMenuLemmas.refsGateB_fixInputGate]
    exact hno p hp), gateOutDeg_fixInput]

/-- **Readers of an image.** If no deleted position reads `k`, every reader of
`π k` in `d` is the image of a reader of `k` in `C`: the readers of `k` map
injectively into those of `π k`, and there are equally many. -/
theorem reader_image (h : CritRemainder C bb S d π) {k : Nat} (hk : k < C.length)
    (hkS : k ∉ S) (hno : ∀ p ∈ S, refsGateB (C.getD p GATE_DEFAULT) k = false)
    {t' : Nat} (ht' : t' < d.length)
    (hread : refsGateB (d.getD t' GATE_DEFAULT) (π k) = true) :
    ∃ t, t < C.length ∧ t ∉ S ∧ t' = π t ∧ refsGateB (C.getD t GATE_DEFAULT) k = true := by
  apply Classical.byContradiction
  intro hne
  have hsurv : ∀ t ∈ gateReaders C k,
      t < C.length ∧ t ∉ S ∧ refsGateB (C.getD t GATE_DEFAULT) k = true := by
    intro t ht
    obtain ⟨htl, hr⟩ := List.mem_filter.mp ht
    refine ⟨List.mem_range.mp htl, fun htS => ?_, hr⟩
    rw [hno t htS] at hr
    cases hr
  have hsub : ∀ z ∈ t' :: (gateReaders C k).map π, z ∈ gateReaders d (π k) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr ht', hread⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
      obtain ⟨htl, htS, hr⟩ := hsurv t ht
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (h.lt htl htS), h.refs htl htS hkS hr⟩
  have hnd : (t' :: (gateReaders C k).map π).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hz
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
      obtain ⟨htl, htS, hr⟩ := hsurv t ht
      exact hne ⟨t, htl, htS, rfl, hr⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem (R := fun a b : Nat => a ≠ b) _
        (List.nodup_range.filter _)
      intro x y hx hy hxy hπ
      exact hxy (h.inj (hsurv x hx).1 (hsurv y hy).1 (hsurv x hx).2.1 (hsurv y hy).2.1 hπ)
  have hle := L4R9ListCore.nodup_subset_length_le _ _ hnd hsub
  rw [List.length_cons, List.length_map, gateReaders_length, gateReaders_length,
    h.outDeg hk hkS hno] at hle
  omega

/-- A gate read only by the survivor `p` has image read only by `π p`. -/
theorem only_reader_image (h : CritRemainder C bb S d π) {q p : Nat} (hq : q < C.length)
    (hqS : q ∉ S) (hpS : p ∉ S)
    (honly : ∀ t, t < C.length → refsGateB (C.getD t GATE_DEFAULT) q = true → t = p) :
    ∀ t', t' < d.length → refsGateB (d.getD t' GATE_DEFAULT) (π q) = true → t' = π p := by
  intro t' ht' hr
  have hno : ∀ s ∈ S, refsGateB (C.getD s GATE_DEFAULT) q = false := by
    intro s hs
    cases hsq : refsGateB (C.getD s GATE_DEFAULT) q
    · rfl
    · have := honly s (h.S_lt s hs) hsq
      subst this
      exact absurd hs hpS
  obtain ⟨t, ht, _, rfl, hrt⟩ := h.reader_image hq hqS hno ht' hr
  rw [honly t ht hrt]

/-- A survivor fed by no AND gate, and read by no deleted position, keeps this
in `d`. -/
theorem not_andRead (h : CritRemainder C bb S d π) {q : Nat} (hq : q < C.length)
    (hqS : q ∉ S) (hno : ∀ p ∈ S, refsGateB (C.getD p GATE_DEFAULT) q = false)
    (hh : ¬ AndRead C q) : ¬ AndRead d (π q) := by
  rintro ⟨t', ht', a, b, cc, hft', hread'⟩
  obtain ⟨t, ht, htS, rfl, hrt⟩ := h.reader_image hq hqS hno ht' (by
    rcases hread' with hr | hr
    · exact KnuthCritical.refsGateB_of_lhs hr
    · exact KnuthCritical.refsGateB_of_rhs hr)
  have hk := h.kind ht htS
  rw [hft'] at hk
  obtain ⟨a', b', c', hft⟩ := and_of_isAndFn hk.symm
  exact hh ⟨t, ht, a', b', c', hft, reads_of_refsGateB hrt⟩

/-- **K2 transferred.** -/
theorem counts (h : CritRemainder C bb S d π) :
    Acount C = 2 + kin true C S ∧ Xcount C = 4 + kin false C S := by
  have hK2 := crit_K2 h.crit
  have hA := h.acount
  have hX := h.xcount
  omega

/-- **K1 transferred.** A surviving AND gate reads no input other than 4. -/
theorem no_and_input (h : CritRemainder C bb S d π) {g : Nat} (hg : g < C.length)
    (hgS : g ∉ S) {a b cc : Bool} (hfg : (C.getD g GATE_DEFAULT).fn = .andLike a b cc)
    {i : Nat} (hi : i ≠ 4)
    (hread : (C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) :
    False := by
  obtain ⟨a', b', c', hfd⟩ := h.and_at hg hgS hfg
  have hgd := h.lt hg hgS
  rcases hread with hl | hr
  · obtain ⟨k, hk', _⟩ := crit_and_operand h.crit hgd hfd (Or.inl (h.inp_lhs hg hgS hi hl))
    cases hk'
  · obtain ⟨k, hk', _⟩ := crit_and_operand h.crit hgd hfd (Or.inr (h.inp_rhs hg hgS hi hr))
    cases hk'

/-- **K3 transferred, chain.** -/
theorem no_chain (h : CritRemainder C bb S d π) {q p a b c : Nat} (hch : ChainAt C q p a b c)
    (hqS : q ∉ S) (hpS : p ∉ S) (ha : a ≠ 4) (hb : b ≠ 4) (hc : c ≠ 4) : False := by
  obtain ⟨hq, hp, ⟨s, hfq⟩, hlq, hrq, ⟨s', hfp⟩, hpq, honly⟩ := hch
  refine crit_no_chain h.crit (q := π q) (p := π p) (a := a) (b := b) (c := c)
    ⟨h.lt hq hqS, h.lt hp hpS, h.xor_at hq hqS hfq, h.inp_lhs hq hqS ha hlq,
      h.inp_rhs hq hqS hb hrq, h.xor_at hp hpS hfp, ?_,
      h.only_reader_image hq hqS hpS honly⟩
  rcases hpq with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact Or.inl ⟨h.gate_lhs hp hpS hqS hl, h.inp_rhs hp hpS hc hr⟩
  · exact Or.inr ⟨h.inp_lhs hp hpS hc hl, h.gate_rhs hp hpS hqS hr⟩

/-- **K3 transferred, pair.** -/
theorem no_pair (h : CritRemainder C bb S d π) {p q q' : Nat} (hpr : PairAt C p q q')
    (hpS : p ∉ S) (hqS : q ∉ S) (hq'S : q' ∉ S) : False := by
  obtain ⟨hp, ⟨s, hfp⟩, hl, hr, ⟨sq, hfq⟩, ⟨sq', hfq'⟩, honly, honly'⟩ := hpr
  have hq : q < C.length := by
    have := gate_operand_lt h.wfC hp (Or.inl hl)
    omega
  have hq' : q' < C.length := by
    have := gate_operand_lt h.wfC hp (Or.inr hr)
    omega
  exact crit_no_pair h.crit (p := π p) (q := π q) (q' := π q')
    ⟨h.lt hp hpS, h.xor_at hp hpS hfp, h.gate_lhs hp hpS hqS hl, h.gate_rhs hp hpS hq'S hr,
      h.xor_at hq hqS hfq, h.xor_at hq' hq'S hfq', h.only_reader_image hq hqS hpS honly,
      h.only_reader_image hq' hq'S hpS honly'⟩

/-- **K3 transferred, hidden gates.** Two XOR survivors fed to no AND gate and
read by no deleted position are impossible. -/
theorem no_two_hidden (h : CritRemainder C bb S d π) {q q' : Nat} (hq : q < C.length)
    (hq' : q' < C.length) (hqq' : q ≠ q') (hqS : q ∉ S) (hq'S : q' ∉ S) {s s' : Bool}
    (hfq : (C.getD q GATE_DEFAULT).fn = .xorLike s)
    (hfq' : (C.getD q' GATE_DEFAULT).fn = .xorLike s')
    (hno : ∀ p ∈ S, refsGateB (C.getD p GATE_DEFAULT) q = false)
    (hno' : ∀ p ∈ S, refsGateB (C.getD p GATE_DEFAULT) q' = false)
    (hh : ¬ AndRead C q) (hh' : ¬ AndRead C q') : False := by
  obtain ⟨t, ht⟩ := h.xor_at hq hqS hfq
  obtain ⟨t', ht'⟩ := h.xor_at hq' hq'S hfq'
  exact crit_two_hidden h.crit (h.lt hq hqS) (h.lt hq' hq'S)
    (fun he => hqq' (h.inj hq hq' hqS hq'S he)) ht ht'
    (h.not_andRead hq hqS hno hh) (h.not_andRead hq' hq'S hno' hh')

end CritRemainder

/-- **Case (I) at input 4.** The XOR `sv` and the AND `mv` read input 4, the
AND `tv` is the only reader of `mv`, and fixing input 4 at the blocking bit
`bb` of `mv` deletes exactly `sv, mv, tv`, leaving the critical remainder `d`.
Then `A = 4` and `X = 5`. -/
structure MixedFix (C : Circuit) (sv mv tv : Nat) (bb : Bool) (d : Circuit)
    (π : Nat → Nat) : Prop where
  sv_lt : sv < C.length
  mv_lt : mv < C.length
  tv_lt : tv < C.length
  sv_xor : ∃ s, (C.getD sv GATE_DEFAULT).fn = .xorLike s
  mv_and : ∃ a b cc, (C.getD mv GATE_DEFAULT).fn = .andLike a b cc
  tv_and : ∃ a b cc, (C.getD tv GATE_DEFAULT).fn = .andLike a b cc
  sv_reads : refsInpB (C.getD sv GATE_DEFAULT) 4 = true
  mv_reads : refsInpB (C.getD mv GATE_DEFAULT) 4 = true
  readers : ∀ q, q < C.length → refsInpB (C.getD q GATE_DEFAULT) 4 = true → q = sv ∨ q = mv
  tv_reads : refsGateB (C.getD tv GATE_DEFAULT) mv = true
  tv_only : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) mv = true → q = tv
  rem : CritRemainder C bb [sv, mv, tv] d π
  acount : Acount C = 4
  xcount : Xcount C = 5

theorem mixedFix_exists (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9)
    (hdeg : inpOutDeg C 4 = 2) {sv mv : Nat} (hsv : sv < C.length) (hmv : mv < C.length)
    {s : Bool} (hfs : (C.getD sv GATE_DEFAULT).fn = .xorLike s)
    (hrs : refsInpB (C.getD sv GATE_DEFAULT) 4 = true) {a b cc : Bool}
    (hfm : (C.getD mv GATE_DEFAULT).fn = .andLike a b cc)
    (hrm : refsInpB (C.getD mv GATE_DEFAULT) 4 = true) :
    ∃ tv bb d π, MixedFix C sv mv tv bb d π := by
  have hsm : sv ≠ mv := by
    intro he
    rw [he, hfm] at hfs
    cases hfs
  -- The readers of input 4 are `sv` and `mv`.
  have hreaders : ∀ q, q < C.length → refsInpB (C.getD q GATE_DEFAULT) 4 = true →
      q = sv ∨ q = mv := by
    intro q hq hr
    apply Classical.byContradiction
    intro hne
    have hsub := L4R9ListCore.nodup_subset_length_le [q, sv, mv] (inpReaders C 4)
      (by simp; omega) (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact List.mem_filter.mpr ⟨List.mem_range.mpr hq, hr⟩
        · exact List.mem_filter.mpr ⟨List.mem_range.mpr hsv, hrs⟩
        · exact List.mem_filter.mpr ⟨List.mem_range.mpr hmv, hrm⟩)
    rw [inpReaders_length] at hsub
    simp at hsub
    omega
  -- `mv` is private; `tv` is its reader.
  have hget := getD_eq_get_of_lt C mv hmv GATE_DEFAULT
  have hfm' : (C.get ⟨mv, hmv⟩).fn = .andLike a b cc := by rw [← hget]; exact hfm
  have hrm' : (C.get ⟨mv, hmv⟩).lhs = .inp 4 ∨ (C.get ⟨mv, hmv⟩).rhs = .inp 4 := by
    rw [← hget]
    exact reads_of_refsInpB hrm
  have hmv1 : gateOutDeg C mv = 1 :=
    KnuthMixedReaders.five_and_reader_private r hδ C hmin hlen 4 (by omega) (by omega) mv hmv
      a b cc hfm' hrm'
  obtain ⟨tv, htv, htr⟩ := exists_reader_of_pos (by omega : 0 < gateOutDeg C mv)
  have htonly := only_reader (Nat.le_of_eq hmv1) htv htr
  -- The blocking bit of `mv` is the expensive one.
  obtain ⟨bb, hbb⟩ : ∃ bb, ((C.get ⟨mv, hmv⟩).lhs = .inp 4 ∧ bb = a) ∨
      ((C.get ⟨mv, hmv⟩).rhs = .inp 4 ∧ bb = b) := by
    rcases hrm' with h | h
    · exact ⟨a, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨b, Or.inr ⟨h, rfl⟩⟩
  have hthr : fixThr 5 r bb = 4 := by
    have h34 : fixThr 5 r bb = 3 ∨ fixThr 5 r bb = 4 := by
      have hd : knuthDelta 5 r = 0 := by simp [knuthDelta, hδ]
      unfold fixThr
      rw [hd]
      split <;> omega
    rcases h34 with h3 | h4
    · exact (KnuthFiveLower.blocked_repeated_input_false r hδ C hmin hlen 4 (by omega)
        (by omega) mv hmv a b cc bb hfm' hbb h3).elim
    · exact h4
  have hconst := blocked_const hmin.wf mv hmv a b cc hfm'
    (by rcases hbb with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl ⟨h, trivial⟩; exact Or.inr h) bb hbb
  have hwf1 := WFFrom_fixInput 0 4 bb C hmin.wf
  -- `tv` does not read input 4, so the three positions are distinct.
  have htv4 : refsInpB (C.getD tv GATE_DEFAULT) 4 = false :=
    KnuthBlockedReaders.private_reader_no_shared_input hmin htv hmv1 htr hrm
  have hmt : mv < tv := gate_operand_lt hmin.wf htv (reads_of_refsGateB htr)
  have hst : sv ≠ tv := by
    intro he
    rw [he, htv4] at hrs
    cases hrs
  have hnd : [sv, mv, tv].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]
    omega
  have hS : ∀ q ∈ [sv, mv, tv], q < C.length ∧ LocalDegen (fixInput 4 bb C) q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨hsv, localDegen_fixInput bb hmin.wf hsv (reads_of_refsInpB hrs)⟩
    · exact ⟨hmv, localDegen_fixInput bb hmin.wf hmv (reads_of_refsInpB hrm)⟩
    · refine ⟨htv, localDegen_of_reads_const hwf1 (by rw [fixInput_length]; exact htv) cc
        hconst ?_⟩
      rw [fix4_getD bb htv]
      rcases reads_of_refsGateB htr with h | h
      · left
        show fixInputWire 4 bb _ = _
        rw [h]
        rfl
      · right
        show fixInputWire 4 bb _ = _
        rw [h]
        rfl
  obtain ⟨_, d, π, hR⟩ := critRemainder_exists r hδ hmin hlen bb hthr hnd (by simp) hS
  obtain ⟨hA, hX⟩ := hR.counts
  have hA4 := (KnuthFiveLower.counterexample_structure r hδ C hmin hlen).2.2.1
  rw [kin_cons, kin_cons, kin_cons, kindB_of_xor hfs, kindB_of_and hfm] at hA hX
  obtain ⟨ft, hft⟩ : ∃ f, (C.getD tv GATE_DEFAULT).fn = f := ⟨_, rfl⟩
  cases ft with
  | xorLike st =>
      rw [kindB_of_xor hft] at hA
      simp [kin] at hA
      omega
  | andLike at' bt ct =>
      rw [kindB_of_and hft] at hA hX
      simp [kin] at hA hX
      exact ⟨tv, bb, d, π, hsv, hmv, htv, ⟨s, hfs⟩, ⟨a, b, cc, hfm⟩, ⟨at', bt, ct, hft⟩, hrs, hrm,
        hreaders, htr, htonly, hR, by omega, by omega⟩

namespace MixedFix
variable {C : Circuit} {sv mv tv : Nat} {bb : Bool} {d : Circuit} {π : Nat → Nat}

theorem not_mem_of_xor (h : MixedFix C sv mv tv bb d π) {q : Nat} {s : Bool}
    (hfq : (C.getD q GATE_DEFAULT).fn = .xorLike s) (hq : q ≠ sv) : q ∉ [sv, mv, tv] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl)
  · exact hq rfl
  · obtain ⟨a, b, c, hm⟩ := h.mv_and
    rw [hm] at hfq
    cases hfq
  · obtain ⟨a, b, c, ht⟩ := h.tv_and
    rw [ht] at hfq
    cases hfq

theorem ne_sv_of_not_reads (h : MixedFix C sv mv tv bb d π) {q : Nat}
    (h4 : refsInpB (C.getD q GATE_DEFAULT) 4 = false) : q ≠ sv := by
  rintro rfl
  rw [h.sv_reads] at h4
  cases h4

/-- **K1 in `C`.** Every AND gate reading a primary input is `mv` or `tv`. -/
theorem and_input (h : MixedFix C sv mv tv bb d π) {g : Nat} (hg : g < C.length)
    {a b cc : Bool} (hfg : (C.getD g GATE_DEFAULT).fn = .andLike a b cc) {i : Nat}
    (hread : (C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) :
    g = mv ∨ g = tv := by
  by_cases hi : i = 4
  · subst hi
    rcases h.readers g hg (refsInpB_of_reads hread) with hgs | hgm
    · obtain ⟨s, hs⟩ := h.sv_xor
      rw [← hgs, hfg] at hs
      cases hs
    · exact Or.inl hgm
  · by_cases hgS : g ∈ [sv, mv, tv]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgS
      rcases hgS with hgs | hgm | hgt
      · obtain ⟨s, hs⟩ := h.sv_xor
        rw [← hgs, hfg] at hs
        cases hs
      · exact Or.inl hgm
      · exact Or.inr hgt
    · exact (h.rem.no_and_input hg hgS hfg hi hread).elim

/-- **K3 in `C`, three leaves.** A private chain has input 4 among its leaves. -/
theorem chain (h : MixedFix C sv mv tv bb d π) {q p a b c : Nat} (hch : ChainAt C q p a b c) :
    a = 4 ∨ b = 4 ∨ c = 4 := by
  apply Classical.byContradiction
  intro hne
  have ha : a ≠ 4 := fun e => hne (Or.inl e)
  have hb : b ≠ 4 := fun e => hne (Or.inr (Or.inl e))
  have hc : c ≠ 4 := fun e => hne (Or.inr (Or.inr e))
  obtain ⟨_, _, ⟨s, hfq⟩, hlq, hrq, ⟨s', hfp⟩, hpq, _⟩ := id hch
  have hq4 : refsInpB (C.getD q GATE_DEFAULT) 4 = false := by
    unfold refsInpB
    rw [hlq, hrq]
    simp [ha, hb]
  have hp4 : refsInpB (C.getD p GATE_DEFAULT) 4 = false := by
    unfold refsInpB
    rcases hpq with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr] <;> simp [hc]
  exact h.rem.no_chain hch (h.not_mem_of_xor hfq (h.ne_sv_of_not_reads hq4))
    (h.not_mem_of_xor hfp (h.ne_sv_of_not_reads hp4)) ha hb hc

/-- **K3 in `C`, four leaves.** A private pair contains `sv`. -/
theorem pair (h : MixedFix C sv mv tv bb d π) {p q q' : Nat} (hpr : PairAt C p q q') :
    q = sv ∨ q' = sv := by
  apply Classical.byContradiction
  intro hne
  have hq : q ≠ sv := fun e => hne (Or.inl e)
  have hq' : q' ≠ sv := fun e => hne (Or.inr e)
  obtain ⟨_, ⟨s, hfp⟩, hl, hr, ⟨sq, hfq⟩, ⟨sq', hfq'⟩, _, _⟩ := id hpr
  have hp4 : refsInpB (C.getD p GATE_DEFAULT) 4 = false := by
    unfold refsInpB
    rw [hl, hr]
    simp
  exact h.rem.no_pair hpr (h.not_mem_of_xor hfp (h.ne_sv_of_not_reads hp4))
    (h.not_mem_of_xor hfq hq) (h.not_mem_of_xor hfq' hq')

/-- **K3 in `C`, hidden gates.** Two XOR gates other than `sv`, fed to no AND
gate and not read by `sv`, are impossible. -/
theorem two_hidden (h : MixedFix C sv mv tv bb d π) {q q' : Nat} (hq : q < C.length)
    (hq' : q' < C.length) (hqq' : q ≠ q') {s s' : Bool}
    (hfq : (C.getD q GATE_DEFAULT).fn = .xorLike s)
    (hfq' : (C.getD q' GATE_DEFAULT).fn = .xorLike s') (hqs : q ≠ sv) (hq's : q' ≠ sv)
    (hsq : refsGateB (C.getD sv GATE_DEFAULT) q = false)
    (hsq' : refsGateB (C.getD sv GATE_DEFAULT) q' = false)
    (hh : ¬ AndRead C q) (hh' : ¬ AndRead C q') : False := by
  have hno : ∀ k, ¬ AndRead C k → refsGateB (C.getD sv GATE_DEFAULT) k = false →
      ∀ p ∈ [sv, mv, tv], refsGateB (C.getD p GATE_DEFAULT) k = false := by
    intro k hk hsk p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hsk
    · cases hr : refsGateB (C.getD p GATE_DEFAULT) k
      · rfl
      · obtain ⟨a, b, c, hm⟩ := h.mv_and
        exact (hk ⟨p, h.mv_lt, a, b, c, hm, reads_of_refsGateB hr⟩).elim
    · cases hr : refsGateB (C.getD p GATE_DEFAULT) k
      · rfl
      · obtain ⟨a, b, c, ht⟩ := h.tv_and
        exact (hk ⟨p, h.tv_lt, a, b, c, ht, reads_of_refsGateB hr⟩).elim
  exact h.rem.no_two_hidden hq hq' hqq' (h.not_mem_of_xor hfq hqs) (h.not_mem_of_xor hfq' hq's)
    hfq hfq' (hno q hh hsq) (hno q' hh' hsq') hh hh'

end MixedFix

theorem relabel_getD (σ : Nat → Nat) {C : Circuit} {q : Nat} (hq : q < C.length) :
    (relabel σ C).getD q GATE_DEFAULT = relabelGate σ (C.getD q GATE_DEFAULT) :=
  getD_map_gate _ C hq

theorem relabelWire_gate_iff (σ : Nat → Nat) (w : Wire) (k : Nat) :
    relabelWire σ w = .gate k ↔ w = .gate k := by
  cases w with
  | inp i => exact ⟨fun h => Wire.noConfusion h, fun h => Wire.noConfusion h⟩
  | gate j => exact Iff.rfl
  | const b => exact Iff.rfl

theorem relabel_refsGateB (σ : Nat → Nat) {C : Circuit} {q : Nat} (hq : q < C.length)
    (k : Nat) :
    refsGateB ((relabel σ C).getD q GATE_DEFAULT) k = refsGateB (C.getD q GATE_DEFAULT) k := by
  rw [relabel_getD σ hq, refsGateB_relabelGate]

theorem refsInpB_relabel_swap (v : Nat) (gd : GateDef) :
    refsInpB (relabelGate (swapIdx v 4) gd) 4 = refsInpB gd v := by
  have hw : ∀ w : Wire, (relabelWire (swapIdx v 4) w == Wire.inp 4) = (w == Wire.inp v) := by
    intro w
    cases w with
    | inp j =>
        simp only [relabelWire]
        by_cases h : j = v
        · simp [h, (swapIdx_eq_right v 4 v).2 rfl]
        · have : swapIdx v 4 j ≠ 4 := fun he => h ((swapIdx_eq_right v 4 j).1 he)
          rw [Bool.eq_iff_iff]
          simp [beq_iff_eq, h, this]
    | gate q => rfl
    | const b => rfl
  simp only [refsInpB, relabelGate, hw]

theorem chainAt_relabel (σ : Nat → Nat) {C : Circuit} {q p a b c : Nat}
    (h : ChainAt C q p a b c) : ChainAt (relabel σ C) q p (σ a) (σ b) (σ c) := by
  obtain ⟨hq, hp, ⟨s, hfq⟩, hlq, hrq, ⟨s', hfp⟩, hpq, honly⟩ := h
  refine ⟨by rw [relabel_length]; exact hq, by rw [relabel_length]; exact hp,
    ⟨s, by rw [relabel_getD σ hq]; exact hfq⟩, ?_, ?_, ⟨s', by rw [relabel_getD σ hp]; exact hfp⟩,
    ?_, ?_⟩
  · rw [relabel_getD σ hq]
    show relabelWire σ _ = _
    rw [hlq]
    rfl
  · rw [relabel_getD σ hq]
    show relabelWire σ _ = _
    rw [hrq]
    rfl
  · rw [relabel_getD σ hp]
    rcases hpq with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · refine Or.inl ⟨?_, ?_⟩
      · show relabelWire σ _ = _
        rw [hl]
        rfl
      · show relabelWire σ _ = _
        rw [hr]
        rfl
    · refine Or.inr ⟨?_, ?_⟩
      · show relabelWire σ _ = _
        rw [hl]
        rfl
      · show relabelWire σ _ = _
        rw [hr]
        rfl
  · intro t ht hr
    rw [relabel_length] at ht
    rw [relabel_refsGateB σ ht] at hr
    exact honly t ht hr

theorem pairAt_relabel (σ : Nat → Nat) {C : Circuit} (hwf : WFFrom 0 C) {p q q' : Nat}
    (h : PairAt C p q q') : PairAt (relabel σ C) p q q' := by
  obtain ⟨hp, ⟨s, hfp⟩, hl, hr, ⟨sq, hfq⟩, ⟨sq', hfq'⟩, honly, honly'⟩ := h
  have hq : q < C.length := by
    have := gate_operand_lt hwf hp (Or.inl hl)
    omega
  have hq' : q' < C.length := by
    have := gate_operand_lt hwf hp (Or.inr hr)
    omega
  refine ⟨by rw [relabel_length]; exact hp, ⟨s, by rw [relabel_getD σ hp]; exact hfp⟩, ?_, ?_,
    ⟨sq, by rw [relabel_getD σ hq]; exact hfq⟩, ⟨sq', by rw [relabel_getD σ hq']; exact hfq'⟩,
    ?_, ?_⟩
  · rw [relabel_getD σ hp]
    show relabelWire σ _ = _
    rw [hl]
    rfl
  · rw [relabel_getD σ hp]
    show relabelWire σ _ = _
    rw [hr]
    rfl
  · intro t ht hrt
    rw [relabel_length] at ht
    rw [relabel_refsGateB σ ht] at hrt
    exact honly t ht hrt
  · intro t ht hrt
    rw [relabel_length] at ht
    rw [relabel_refsGateB σ ht] at hrt
    exact honly' t ht hrt

theorem andRead_of_relabel (σ : Nat → Nat) {C : Circuit} {k : Nat}
    (h : AndRead (relabel σ C) k) : AndRead C k := by
  obtain ⟨t, ht, a, b, cc, hft, hread⟩ := h
  rw [relabel_length] at ht
  rw [relabel_getD σ ht] at hft hread
  refine ⟨t, ht, a, b, cc, hft, ?_⟩
  rcases hread with hl | hr
  · exact Or.inl ((relabelWire_gate_iff σ _ k).1 hl)
  · exact Or.inr ((relabelWire_gate_iff σ _ k).1 hr)

/-- **Case (I) at input `v`**, stated for `C` itself: `v` is read by the XOR
`sv` and the AND `mv`; the only reader `tv` of `mv` is an AND gate; `A = 4`,
`X = 5`; every AND gate with a primary argument is `mv` or `tv` (K1); a private
chain has `v` as a leaf, a private pair contains `sv`, and no two XOR gates
other than `sv` are fed to no AND gate and unread by `sv` (K3). -/
structure MixedAt (C : Circuit) (v sv mv tv : Nat) : Prop where
  tv_lt : tv < C.length
  tv_and : ∃ a b cc, (C.getD tv GATE_DEFAULT).fn = .andLike a b cc
  tv_reads : refsGateB (C.getD tv GATE_DEFAULT) mv = true
  tv_only : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) mv = true → q = tv
  acount : Acount C = 4
  xcount : Xcount C = 5
  and_input : ∀ g, g < C.length → ∀ a b cc : Bool,
    (C.getD g GATE_DEFAULT).fn = .andLike a b cc → ∀ i,
    ((C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) →
    g = mv ∨ g = tv
  chain : ∀ q p a b c, ChainAt C q p a b c → a = v ∨ b = v ∨ c = v
  pair : ∀ p q q', PairAt C p q q' → q = sv ∨ q' = sv
  two_hidden : ∀ q q' : Nat, ∀ s s' : Bool, q < C.length → q' < C.length → q ≠ q' →
    (C.getD q GATE_DEFAULT).fn = .xorLike s → (C.getD q' GATE_DEFAULT).fn = .xorLike s' →
    q ≠ sv → q' ≠ sv → refsGateB (C.getD sv GATE_DEFAULT) q = false →
    refsGateB (C.getD sv GATE_DEFAULT) q' = false → ¬ AndRead C q → ¬ AndRead C q' → False

theorem mixedAt_exists (r : Nat) (hδ : (5 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 5) C) (hlen : C.length ≤ 9) {v : Nat} (hv : v < 5)
    (hdeg : inpOutDeg C v = 2) {sv mv : Nat} (hsv : sv < C.length) (hmv : mv < C.length)
    {s : Bool} (hfs : (C.getD sv GATE_DEFAULT).fn = .xorLike s)
    (hrs : refsInpB (C.getD sv GATE_DEFAULT) v = true) {a b cc : Bool}
    (hfm : (C.getD mv GATE_DEFAULT).fn = .andLike a b cc)
    (hrm : refsInpB (C.getD mv GATE_DEFAULT) v = true) :
    ∃ tv, MixedAt C v sv mv tv := by
  have hlen' : (relabel (swapIdx v 4) C).length = C.length := relabel_length _ C
  have hwf' : WFFrom 0 (relabel (swapIdx v 4) C) := WFFrom_relabel _ 0 C hmin.wf
  have hcomp' : ∀ x, circuitOutput (relabel (swapIdx v 4) C) x = MOD 3 r 5 x :=
    computes_swap r 5 v 4 hv (by omega) C hmin.computes
  have hmin' : LengthMinimalFor (MOD 3 r 5) (relabel (swapIdx v 4) C) :=
    lengthMinimalFor_of_same_length hmin hwf' hcomp' hlen'
  have hfn : ∀ q, q < C.length →
      ((relabel (swapIdx v 4) C).getD q GATE_DEFAULT).fn = (C.getD q GATE_DEFAULT).fn :=
    fun q hq => by rw [relabel_getD _ hq]; rfl
  have hinp : ∀ q, q < C.length →
      refsInpB ((relabel (swapIdx v 4) C).getD q GATE_DEFAULT) 4 =
        refsInpB (C.getD q GATE_DEFAULT) v :=
    fun q hq => by rw [relabel_getD _ hq, refsInpB_relabel_swap]
  obtain ⟨tv, bb, d, π, h⟩ := mixedFix_exists r hδ hmin' (by omega)
    (by rw [inpOutDeg_swap]; exact hdeg) (by omega : sv < _) (by omega : mv < _)
    (by rw [hfn sv hsv]; exact hfs) (by rw [hinp sv hsv]; exact hrs)
    (by rw [hfn mv hmv]; exact hfm) (by rw [hinp mv hmv]; exact hrm)
  have htv : tv < C.length := by have := h.tv_lt; omega
  refine ⟨tv, ⟨htv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨a', b', c', hft⟩ := h.tv_and
    exact ⟨a', b', c', by rw [← hfn tv htv]; exact hft⟩
  · rw [← relabel_refsGateB _ htv]
    exact h.tv_reads
  · intro q hq hr
    exact h.tv_only q (by omega) (by rw [relabel_refsGateB _ hq]; exact hr)
  · rw [← Acount_relabel (swapIdx v 4) C]
    exact h.acount
  · have h1 := Xcount_Acount_length C
    have h2 := Xcount_Acount_length (relabel (swapIdx v 4) C)
    rw [Acount_relabel, hlen', h.xcount] at h2
    omega
  · intro g hg a' b' c' hfg i hread
    refine h.and_input (by omega : g < _) (by rw [hfn g hg]; exact hfg) (i := swapIdx v 4 i) ?_
    rw [relabel_getD _ hg]
    rcases hread with hl | hr
    · left
      show relabelWire _ _ = _
      rw [hl]
      rfl
    · right
      show relabelWire _ _ = _
      rw [hr]
      rfl
  · intro q p a' b' c' hch
    rcases h.chain (chainAt_relabel (swapIdx v 4) hch) with e | e | e
    · exact Or.inl ((swapIdx_eq_right v 4 a').1 e)
    · exact Or.inr (Or.inl ((swapIdx_eq_right v 4 b').1 e))
    · exact Or.inr (Or.inr ((swapIdx_eq_right v 4 c').1 e))
  · intro p q q' hpr
    exact h.pair (pairAt_relabel (swapIdx v 4) hmin.wf hpr)
  · intro q q' s₁ s₂ hq hq' hqq' hfq hfq' hqs hq's hsq hsq' hh hh'
    exact h.two_hidden (by omega : q < _) (by omega : q' < _) hqq'
      (by rw [hfn q hq]; exact hfq) (by rw [hfn q' hq']; exact hfq') hqs hq's
      (by rw [relabel_refsGateB _ hsv]; exact hsq) (by rw [relabel_refsGateB _ hsv]; exact hsq')
      (fun hr => hh (andRead_of_relabel _ hr)) (fun hr => hh' (andRead_of_relabel _ hr))

end KnuthCritTransfer
