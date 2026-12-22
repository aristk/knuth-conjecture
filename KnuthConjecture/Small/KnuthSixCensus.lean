import KnuthConjecture.Small.KnuthSixInputAnd

set_option autoImplicit false
namespace KnuthSixProfile
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma KnuthInputAndBranch
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- On the subcube `v i = b`, the gate `q` equals an earlier wire up to a constant (a
constant wire gives a constant gate). -/
def DegenOn (C : Circuit) (i : Nat) (b : Bool) (q : Nat) : Prop :=
  ∃ (w : Wire) (s : Bool), (∀ k, w = .gate k → k < q) ∧ (∀ j, w = .inp j → j ≠ i) ∧
    ∀ v : Nat → Bool, v i = b →
      (runCircuitAux v [] C).getD q false = xor (getWire v (runCircuitAux v [] C) w) s

theorem run_fix_relabel (C : Circuit) (i : Nat) (b : Bool) (v : Nat → Bool) :
    runCircuitAux v [] (fixInput 5 b (relabel (swapIdx i 5) C)) =
      runCircuitAux (fun m => upd v 5 b (swapIdx i 5 m)) [] C := by
  rw [runCircuitAux_fixInput, runCircuitAux_relabel]

theorem degenAllX_of_degenOn {C : Circuit} {i : Nat} {b : Bool} {q : Nat}
    (h : DegenOn C i b q) : DegenAllX (fixInput 5 b (relabel (swapIdx i 5) C)) q := by
  obtain ⟨w, s, hwlt, hwi, hval⟩ := h
  have hpt : ∀ v : Nat → Bool, (fun m => upd v 5 b (swapIdx i 5 m)) i = b := by
    intro v
    show upd v 5 b (swapIdx i 5 i) = b
    rw [swapIdx_self]
    simp [upd]
  cases w with
  | const c =>
      left
      refine ⟨xor c s, fun v => ?_⟩
      rw [run_fix_relabel, hval _ (hpt v)]
      rfl
  | gate k =>
      right
      have hkq : k < q := hwlt k rfl
      have h1 : ∀ k', Wire.gate k = .gate k' → k' ≤ q := by
        intro k' hk'
        cases hk'
        omega
      have h2 : Wire.gate k ≠ .gate q := by
        intro he
        cases he
        omega
      refine ⟨.gate k, s, h1, h2, fun v => ?_⟩
      rw [run_fix_relabel, hval _ (hpt v)]
      rfl
  | inp j =>
      right
      have hj : j ≠ i := hwi j rfl
      have hσ : swapIdx i 5 j ≠ 5 := fun he => hj ((swapIdx_eq_right i 5 j).mp he)
      have h1 : ∀ k', Wire.inp (swapIdx i 5 j) = .gate k' → k' ≤ q := by
        intro k' hk'
        cases hk'
      have h2 : Wire.inp (swapIdx i 5 j) ≠ .gate q := by
        intro he
        cases he
      refine ⟨.inp (swapIdx i 5 j), s, h1, h2, fun v => ?_⟩
      rw [run_fix_relabel, hval _ (hpt v)]
      show xor (upd v 5 b (swapIdx i 5 j)) s = xor (v (swapIdx i 5 j)) s
      simp [upd, hσ]

/-- **Fixing any input.** Positions degenerate on the subcube `x_i = b`, as many as the
fixation threshold, are a menu witness after moving `i` last. -/
theorem fix_on_false6 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) {i : Nat} (hi : i < 6)
    (b : Bool) (S : List Nat) (hnd : S.Nodup) (hthr : fixThr 6 r b ≤ S.length)
    (hS : ∀ q ∈ S, q < C.length ∧ DegenOn C i b q) : False := by
  obtain ⟨dmin, dback⟩ := KnuthPairRestrict.relabel_step hmin hi (by omega : 5 < 6)
  apply KnuthSix.six_no_menu r hδ hlen
  apply dback
  exact fix_degen_witness (m := 5) (by omega) dmin.wf dmin.computes b S hnd
    (fun q hq => ⟨by rw [relabel_length]; exact (hS q hq).1, degenAllX_of_degenOn (hS q hq).2⟩)
    hthr

/-- A gate with one operand fixed is constant or a copy of the other operand. -/
theorem eval_left_fixed (fn : GateFn) (b : Bool) :
    (∃ c, ∀ u, evalGate fn b u = c) ∨ (∃ s, ∀ u, evalGate fn b u = xor u s) := by
  cases fn with
  | xorLike s => exact Or.inr ⟨xor b s, fun u => by cases b <;> cases s <;> cases u <;> rfl⟩
  | andLike α β γ =>
      cases h : xor b α
      · exact Or.inl ⟨γ, fun u => by simp [evalGate, h]⟩
      · exact Or.inr ⟨xor β γ, fun u => by
          simp only [evalGate, h, Bool.true_and]
          cases u <;> cases β <;> cases γ <;> rfl⟩

theorem eval_right_fixed (fn : GateFn) (b : Bool) :
    (∃ c, ∀ u, evalGate fn u b = c) ∨ (∃ s, ∀ u, evalGate fn u b = xor u s) := by
  cases fn with
  | xorLike s => exact Or.inr ⟨xor b s, fun u => by cases b <;> cases s <;> cases u <;> rfl⟩
  | andLike α β γ =>
      cases h : xor b β
      · exact Or.inl ⟨γ, fun u => by simp [evalGate, h]⟩
      · exact Or.inr ⟨xor α γ, fun u => by
          simp only [evalGate, h, Bool.and_true]
          cases u <;> cases α <;> cases γ <;> rfl⟩

theorem degenOn_const {C : Circuit} {i : Nat} {b : Bool} {q : Nat} (c : Bool)
    (h : ∀ v : Nat → Bool, v i = b → (runCircuitAux v [] C).getD q false = c) :
    DegenOn C i b q :=
  ⟨.const c, false, fun _ hk => Wire.noConfusion hk, fun _ hj => Wire.noConfusion hj,
    fun v hv => by rw [h v hv]; cases c <;> rfl⟩

/-- A gate reading the fixed input degenerates. -/
theorem degenOn_reads {C : Circuit} (hwf : WFFrom 0 C) {i : Nat} (b : Bool) {q : Nat}
    (hq : q < C.length)
    (hread : (C.getD q GATE_DEFAULT).lhs = .inp i ∨ (C.getD q GATE_DEFAULT).rhs = .inp i) :
    DegenOn C i b q := by
  have hlt : ∀ w : Wire, (w = (C.getD q GATE_DEFAULT).lhs ∨ w = (C.getD q GATE_DEFAULT).rhs) →
      ∀ k, w = .gate k → k < q := by
    intro w hw k hk
    rw [hk] at hw
    apply gate_operand_lt hwf hq
    rcases hw with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  rcases hread with hl | hr
  · obtain ⟨w, hw⟩ : ∃ w, (C.getD q GATE_DEFAULT).rhs = w := ⟨_, rfl⟩
    have hv : ∀ v : Nat → Bool, v i = b → (runCircuitAux v [] C).getD q false =
        evalGate (C.getD q GATE_DEFAULT).fn b (getWire v (runCircuitAux v [] C) w) := by
      intro v hv
      rw [gate_value hwf hq, hl, hw]
      simp only [getWire, hv]
    by_cases hwi : ∃ j, w = .inp j ∧ j = i
    · obtain ⟨j, rfl, rfl⟩ := hwi
      exact degenOn_const (evalGate (C.getD q GATE_DEFAULT).fn b b) (fun v h => by
        rw [hv v h]
        simp only [getWire, h])
    · have hwi' : ∀ j, w = .inp j → j ≠ i := fun j hj he => hwi ⟨j, hj, he⟩
      rcases eval_left_fixed (C.getD q GATE_DEFAULT).fn b with ⟨c, hc⟩ | ⟨s, hs⟩
      · exact degenOn_const c (fun v h => by rw [hv v h, hc])
      · exact ⟨w, s, hlt w (Or.inr hw.symm), hwi', fun v h => by rw [hv v h, hs]⟩
  · obtain ⟨w, hw⟩ : ∃ w, (C.getD q GATE_DEFAULT).lhs = w := ⟨_, rfl⟩
    have hv : ∀ v : Nat → Bool, v i = b → (runCircuitAux v [] C).getD q false =
        evalGate (C.getD q GATE_DEFAULT).fn (getWire v (runCircuitAux v [] C) w) b := by
      intro v hv
      rw [gate_value hwf hq, hr, hw]
      simp only [getWire, hv]
    by_cases hwi : ∃ j, w = .inp j ∧ j = i
    · obtain ⟨j, rfl, rfl⟩ := hwi
      exact degenOn_const (evalGate (C.getD q GATE_DEFAULT).fn b b) (fun v h => by
        rw [hv v h]
        simp only [getWire, h])
    · have hwi' : ∀ j, w = .inp j → j ≠ i := fun j hj he => hwi ⟨j, hj, he⟩
      rcases eval_right_fixed (C.getD q GATE_DEFAULT).fn b with ⟨c, hc⟩ | ⟨s, hs⟩
      · exact degenOn_const c (fun v h => by rw [hv v h, hc])
      · exact ⟨w, s, hlt w (Or.inl hw.symm), hwi', fun v h => by rw [hv v h, hs]⟩

end KnuthSixProfile
namespace KnuthSixCut
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack L4GraphReducedMinimal L4ActualGraphCounts
open KnuthHeightLemma

/-- The copy of input `u`. -/
def copyGate (u : Nat) : GateDef := { fn := .xorLike false, lhs := .inp u, rhs := .const false }

/-- The cut map: input `u` takes the value of position `t`. -/
def cutMap (c : Circuit) (u t : Nat) (x : Nat → Bool) : Nat → Bool :=
  upd x u ((runCircuitAux x [] c).getD t false)

/-- The cut circuit: position `t` becomes a copy of input `u`. -/
def cutCircuit (c : Circuit) (u t : Nat) : Circuit :=
  L4R3ReplaceGateAt.replaceGateAt t (copyGate u) c

theorem cutCircuit_length (c : Circuit) (u t : Nat) : (cutCircuit c u t).length = c.length :=
  L4R3ReplaceGateAt.replaceGateAt_length _ _ _

theorem cutCircuit_wf {c : Circuit} (hwf : WFFrom 0 c) (u t : Nat) :
    WFFrom 0 (cutCircuit c u t) :=
  L4R3ReplaceGateAt.WF_replaceGateAt c hwf t (copyGate u) trivial trivial

theorem cutCircuit_getD (c : Circuit) (u t : Nat) {q : Nat} (hq : q < c.length) :
    (cutCircuit c u t).getD q GATE_DEFAULT =
      if q = t then copyGate u else c.getD q GATE_DEFAULT :=
  KnuthHeightLemma.replaceGateAt_getD c t (copyGate u) q hq

theorem upd_self (x : Nat → Bool) (u : Nat) : upd x u (x u) = x := by
  funext k
  unfold upd
  split
  · next h => rw [h]
  · rfl

/-- On the cut map, `t` takes the value of input `u`. -/
theorem cutMap_t {c : Circuit} {u t : Nat}
    (hflip : ∀ x, (runCircuitAux (upd x u (!x u)) [] c).getD t false =
      !(runCircuitAux x [] c).getD t false) (x : Nat → Bool) :
    (runCircuitAux (cutMap c u t x) [] c).getD t false = x u := by
  unfold cutMap
  cases hv : (runCircuitAux x [] c).getD t false <;> cases hxu : x u
  · have he : upd x u false = x := by rw [← hxu]; exact upd_self x u
    rw [he, hv]
  · have he : upd x u false = upd x u (!x u) := by rw [hxu]; rfl
    rw [he, hflip, hv]
    rfl
  · have he : upd x u true = upd x u (!x u) := by rw [hxu]; rfl
    rw [he, hflip, hv]
    rfl
  · have he : upd x u true = x := by rw [← hxu]; exact upd_self x u
    rw [he, hv]

/-- **Values after the cut.** Outside `P` the cut circuit at `x` agrees with `c` at the
cut map of `x`. -/
theorem cut_values {c : Circuit} (hwf : WFFrom 0 c) {u t : Nat}
    (P : List Nat)
    (hreadu : ∀ q, q < c.length →
      ((c.getD q GATE_DEFAULT).lhs = .inp u ∨ (c.getD q GATE_DEFAULT).rhs = .inp u) →
        q ∈ P ∨ q = t)
    (hreadP : ∀ p ∈ P, ∀ q, q < c.length →
      ((c.getD q GATE_DEFAULT).lhs = .gate p ∨ (c.getD q GATE_DEFAULT).rhs = .gate p) →
        q ∈ P ∨ q = t)
    (hflip : ∀ x, (runCircuitAux (upd x u (!x u)) [] c).getD t false =
      !(runCircuitAux x [] c).getD t false) (x : Nat → Bool) :
    ∀ q, q < c.length → q ∉ P →
      (runCircuitAux x [] (cutCircuit c u t)).getD q false =
        (runCircuitAux (cutMap c u t x) [] c).getD q false := by
  have hwf' := cutCircuit_wf hwf u t
  have hlen' := cutCircuit_length c u t
  intro q
  induction q using Nat.strongRecOn with
  | _ q ih =>
    intro hq hqP
    rw [gate_value hwf' (by rw [hlen']; exact hq), cutCircuit_getD c u t hq]
    by_cases hqt : q = t
    · rw [ite_eq_left hqt, hqt, cutMap_t hflip x]
      show xor (xor (x u) false) false = x u
      cases x u <;> rfl
    · rw [ite_eq_right hqt, gate_value hwf hq]
      have hw : ∀ w : Wire, (w = (c.getD q GATE_DEFAULT).lhs ∨ w = (c.getD q GATE_DEFAULT).rhs) →
          getWire x (runCircuitAux x [] (cutCircuit c u t)) w =
            getWire (cutMap c u t x) (runCircuitAux (cutMap c u t x) [] c) w := by
        intro w hw
        cases w with
        | inp i =>
            have hiu : i ≠ u := by
              intro he
              rw [he] at hw
              rcases hreadu q hq (by
                rcases hw with h | h
                · exact Or.inl h.symm
                · exact Or.inr h.symm) with h | h
              · exact hqP h
              · exact hqt h
            show x i = upd x u _ i
            simp [upd, hiu]
        | const b => rfl
        | gate k =>
            have hkq : k < q := gate_operand_lt hwf hq (by
              rcases hw with h | h
              · exact Or.inl h.symm
              · exact Or.inr h.symm)
            have hkP : k ∉ P := by
              intro hk
              rcases hreadP k hk q hq (by
                rcases hw with h | h
                · exact Or.inl h.symm
                · exact Or.inr h.symm) with h | h
              · exact hqP h
              · exact hqt h
            exact ih k hkq (by omega) hkP
      rw [hw _ (Or.inl rfl), hw _ (Or.inr rfl)]

theorem cut_output {c : Circuit} (hwf : WFFrom 0 c) (hpos : 0 < c.length) {u t : Nat}
    (P : List Nat) (hlast : c.length - 1 ∉ P)
    (hreadu : ∀ q, q < c.length →
      ((c.getD q GATE_DEFAULT).lhs = .inp u ∨ (c.getD q GATE_DEFAULT).rhs = .inp u) →
        q ∈ P ∨ q = t)
    (hreadP : ∀ p ∈ P, ∀ q, q < c.length →
      ((c.getD q GATE_DEFAULT).lhs = .gate p ∨ (c.getD q GATE_DEFAULT).rhs = .gate p) →
        q ∈ P ∨ q = t)
    (hflip : ∀ x, (runCircuitAux (upd x u (!x u)) [] c).getD t false =
      !(runCircuitAux x [] c).getD t false) (x : Nat → Bool) :
    circuitOutput (cutCircuit c u t) x = circuitOutput c (cutMap c u t x) := by
  rw [output_eq_getD_last _ x (by rw [cutCircuit_length]; exact hpos),
    output_eq_getD_last c _ hpos, cutCircuit_length]
  exact cut_values hwf P hreadu hreadP hflip x _ (by omega) hlast

/-- After the cut, `P` is dead. -/
theorem cut_admissible {c : Circuit} {u t : Nat} (P : List Nat)
    (hreadP : ∀ p ∈ P, ∀ q, q < c.length →
      ((c.getD q GATE_DEFAULT).lhs = .gate p ∨ (c.getD q GATE_DEFAULT).rhs = .gate p) →
        q ∈ P ∨ q = t) :
    KnuthConstify.Admissible P (fun _ => false) (cutCircuit c u t) := by
  intro p hp
  right
  intro q hq hread
  have hq' : q < c.length := by rw [cutCircuit_length] at hq; exact hq
  rw [← getD_eq_get_of_lt _ q hq GATE_DEFAULT, cutCircuit_getD c u t hq'] at hread
  by_cases hqt : q = t
  · rw [ite_eq_left hqt] at hread
    rcases hread with h | h <;> cases h
  · rw [ite_eq_right hqt] at hread
    rcases hreadP p hp q hq' hread with h | h
    · exact h
    · exact absurd h hqt

theorem constify_getD (P : List Nat) (val : Nat → Bool) (c : Circuit) {q : Nat}
    (hq : q < c.length) :
    (KnuthConstify.constify P val c).getD q GATE_DEFAULT =
      if q ∈ P then KnuthConstify.constGate (val q) else c.getD q GATE_DEFAULT := by
  rw [getD_eq_get_of_lt _ q (by simpa using hq) GATE_DEFAULT, KnuthConstify.constify_get P val c hq,
    getD_eq_get_of_lt c q hq GATE_DEFAULT]

/-- The cut and the constification of `P` lose the AND gates of `P`. -/
theorem cut_acount {c : Circuit} {u t : Nat} (ht : t < c.length) (P : List Nat)
    (hnd : P.Nodup) (hPlt : ∀ p ∈ P, p < c.length) (htP : t ∉ P) :
    Acount (KnuthConstify.constify P (fun _ => false) (cutCircuit c u t)) + kin true c P ≤
      Acount c := by
  have hlen : (KnuthConstify.constify P (fun _ => false) (cutCircuit c u t)).length = c.length := by
    rw [KnuthConstify.constify_length, cutCircuit_length]
  have hnd' : (t :: P).Nodup := List.nodup_cons.mpr ⟨htP, hnd⟩
  have hS : ∀ q ∈ t :: P, q < c.length := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ht
    · exact hPlt q hq
  have hget : ∀ q, q < c.length →
      (KnuthConstify.constify P (fun _ => false) (cutCircuit c u t)).getD q GATE_DEFAULT =
        if q ∈ P then KnuthConstify.constGate false else
          if q = t then copyGate u else c.getD q GATE_DEFAULT := by
    intro q hq
    rw [constify_getD P _ _ (by rw [cutCircuit_length]; exact hq), cutCircuit_getD c u t hq]
  have hkind : ∀ q, q < c.length → q ∉ t :: P →
      isAndFn ((KnuthConstify.constify P (fun _ => false) (cutCircuit c u t)).getD q
        GATE_DEFAULT).fn = isAndFn (c.getD q GATE_DEFAULT).fn := by
    intro q hq hqS
    have hqt : q ≠ t := fun h => hqS (List.mem_cons.mpr (Or.inl h))
    have hqP : q ∉ P := fun h => hqS (List.mem_cons_of_mem _ h)
    rw [hget q hq, ite_eq_right hqP, ite_eq_right hqt]
  have h := KnuthCritTransfer.kcount_add_kin true hlen hnd' hS hkind
  rw [kcount_true, kcount_true] at h
  have h0 : kin true (KnuthConstify.constify P (fun _ => false) (cutCircuit c u t)) (t :: P) = 0 := by
    unfold kin
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    intro q hq
    rw [hget q (hS q hq)]
    by_cases hqP : q ∈ P
    · rw [ite_eq_left hqP]
      decide
    · have hqt : q = t := by
        rcases List.mem_cons.mp hq with h | h
        · exact h
        · exact absurd h hqP
      rw [ite_eq_right hqP, ite_eq_left hqt]
      simp [kindB, copyGate, isAndFn]
  have h1 : kin true c P ≤ kin true c (t :: P) := by
    rw [KnuthCritTransfer.kin_cons]
    omega
  omega

/-- **Top coefficient under a cut** of the last coordinate: if `val` flips with `x_m`,
replacing `x_m` by `val x` keeps the top coefficient. -/
theorem topCoeff_cut (F : (Nat → Bool) → Bool) (m : Nat) (val : (Nat → Bool) → Bool)
    (hflip : ∀ x, val (upd x m (!x m)) = !val x) :
    topCoeff (fun x => F (upd x m (val x))) (m + 1) = topCoeff F (m + 1) := by
  show xor (topCoeff (fun x => F (upd (updAt x m true) m (val (updAt x m true)))) m)
      (topCoeff (fun x => F (upd (updAt x m false) m (val (updAt x m false)))) m) =
    xor (topCoeff (fun x => F (updAt x m true)) m) (topCoeff (fun x => F (updAt x m false)) m)
  rw [← topCoeff_xor, ← topCoeff_xor]
  congr 1
  funext x
  have h1 : updAt x m true = upd (updAt x m false) m (!(updAt x m false m)) := by
    funext k
    by_cases hk : k = m <;> simp [upd, updAt, hk]
  have hv : val (updAt x m true) = !val (updAt x m false) := by
    rw [h1]
    exact hflip _
  have e : ∀ b w : Bool, upd (updAt x m b) m w = updAt x m w := by
    intro b w
    funext k
    by_cases hk : k = m <;> simp [upd, updAt, hk]
  rw [hv, e, e]
  cases val (updAt x m false)
  · rfl
  · exact Bool.xor_comm _ _

theorem cut_core (r m : Nat) (htop : TR r (m + 1) = true) {c : Circuit} (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (m + 1) x) {t : Nat} (ht : t < c.length)
    (P : List Nat) (hnd : P.Nodup) (hPlt : ∀ p ∈ P, p < c.length) (htP : t ∉ P)
    (hlast : c.length - 1 ∉ P)
    (hreadu : ∀ q, q < c.length →
      ((c.getD q GATE_DEFAULT).lhs = .inp m ∨ (c.getD q GATE_DEFAULT).rhs = .inp m) →
        q ∈ P ∨ q = t)
    (hreadP : ∀ p ∈ P, ∀ q, q < c.length →
      ((c.getD q GATE_DEFAULT).lhs = .gate p ∨ (c.getD q GATE_DEFAULT).rhs = .gate p) →
        q ∈ P ∨ q = t)
    (hflip : ∀ x, (runCircuitAux (upd x m (!x m)) [] c).getD t false =
      !(runCircuitAux x [] c).getD t false) :
    m + kin true c P ≤ Acount c := by
  have hpos : 0 < c.length := by omega
  have hwf1 := cutCircuit_wf hwf m t
  have hwf2 : WFFrom 0 (KnuthConstify.constify P (fun _ => false) (cutCircuit c m t)) :=
    KnuthConstify.WFFrom_constify _ _ _ hwf1
  have hout : circuitOutput (KnuthConstify.constify P (fun _ => false) (cutCircuit c m t)) =
      fun x => MOD 3 r (m + 1) (upd x m ((runCircuitAux x [] c).getD t false)) := by
    funext x
    rw [KnuthConstify.constify_output hwf1 (cut_admissible P hreadP)
      (by rw [cutCircuit_length]; exact hpos) (Or.inl (by rw [cutCircuit_length]; exact hlast)) x,
      cut_output hwf hpos P hlast hreadu hreadP hflip x, hcomp]
    rfl
  have hdeg := circuitOutput_degLE _ _ rfl hwf2
  have htop' : topCoeff (circuitOutput
      (KnuthConstify.constify P (fun _ => false) (cutCircuit c m t))) (m + 1) = true := by
    rw [hout, topCoeff_cut (MOD 3 r (m + 1)) m (fun x => (runCircuitAux x [] c).getD t false)
      hflip]
    exact htop
  have hnot := not_hasDegLE_of_topCoeff _ (m + 1) (by omega) htop'
  have hcnt := cut_acount (u := m) ht P hnd hPlt htP
  apply Classical.byContradiction
  intro hlt
  apply hnot
  apply hasDegLE_mono hdeg
  omega

theorem relabelWire_inp {σ : Nat → Nat} {w : Wire} {j : Nat} (h : relabelWire σ w = .inp j) :
    ∃ i, w = .inp i ∧ σ i = j := by
  cases w with
  | inp i => exact ⟨i, rfl, by injection h⟩
  | gate k => cases h
  | const b => cases h

theorem cut_six (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {c : Circuit} (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r 6 x) {u t : Nat} (hu : u < 6) (ht : t < c.length)
    (P : List Nat) (hnd : P.Nodup) (hPlt : ∀ p ∈ P, p < c.length) (htP : t ∉ P)
    (hlast : c.length - 1 ∉ P)
    (hreadu : ∀ q, q < c.length →
      ((c.getD q GATE_DEFAULT).lhs = .inp u ∨ (c.getD q GATE_DEFAULT).rhs = .inp u) →
        q ∈ P ∨ q = t)
    (hreadP : ∀ p ∈ P, ∀ q, q < c.length →
      ((c.getD q GATE_DEFAULT).lhs = .gate p ∨ (c.getD q GATE_DEFAULT).rhs = .gate p) →
        q ∈ P ∨ q = t)
    (hflip : ∀ x, (runCircuitAux (upd x u (!x u)) [] c).getD t false =
      !(runCircuitAux x [] c).getD t false) :
    5 + kin true c P ≤ Acount c := by
  have htop : TR r 6 = true := by
    rw [KnuthCofactorParity.TR_residue 6 (by omega) r]
    simp [hδ]
  have hσu : swapIdx u 5 u = 5 := swapIdx_self u 5
  have hσ5 : ∀ j, swapIdx u 5 j = 5 → j = u := fun j h => (swapIdx_eq_right u 5 j).mp h
  have hlen1 : (relabel (swapIdx u 5) c).length = c.length := relabel_length _ c
  have hget : ∀ q, q < c.length → (relabel (swapIdx u 5) c).getD q GATE_DEFAULT =
      relabelGate (swapIdx u 5) (c.getD q GATE_DEFAULT) :=
    fun q hq => KnuthCritTransfer.relabel_getD _ hq
  have hinp : ∀ w : Wire, relabelWire (swapIdx u 5) w = .inp 5 → w = .inp u := by
    intro w hw
    obtain ⟨i, rfl, hi⟩ := relabelWire_inp hw
    rw [hσ5 i hi]
  have h := cut_core r 5 htop (WFFrom_relabel _ 0 c hwf)
    (computes_swap r 6 u 5 hu (by omega) c hcomp) (t := t) (by rw [hlen1]; exact ht) P hnd
    (fun p hp => by rw [hlen1]; exact hPlt p hp) htP (by rw [hlen1]; exact hlast)
    (fun q hq hread => by
      rw [hlen1] at hq
      rw [hget q hq] at hread
      apply hreadu q hq
      rcases hread with h1 | h1
      · exact Or.inl (hinp _ h1)
      · exact Or.inr (hinp _ h1))
    (fun p hp q hq hread => by
      rw [hlen1] at hq
      rw [hget q hq] at hread
      apply hreadP p hp q hq
      rcases hread with h1 | h1
      · exact Or.inl ((KnuthCritTransfer.relabelWire_gate_iff _ _ p).mp h1)
      · exact Or.inr ((KnuthCritTransfer.relabelWire_gate_iff _ _ p).mp h1))
    (fun x => by
      rw [runCircuitAux_relabel, runCircuitAux_relabel]
      have he : (fun m => upd x 5 (!x 5) (swapIdx u 5 m)) =
          upd (fun m => x (swapIdx u 5 m)) u (!(x (swapIdx u 5 u))) := by
        funext m
        by_cases hm : m = u
        · rw [hm]
          simp [upd, hσu]
        · have hm5 : swapIdx u 5 m ≠ 5 := fun h => hm (hσ5 m h)
          simp [upd, hm, hm5]
      rw [he]
      exact hflip _)
  rw [Acount_relabel] at h
  have hk : kin true (relabel (swapIdx u 5) c) P = kin true c P :=
    kin_congr true (fun q hq => by rw [hget q (hPlt q hq)]; rfl)
  rw [hk] at h
  exact h

end KnuthSixCut
namespace KnuthSixProfile
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma KnuthInputAndBranch
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

/-- A critical nine-gate remainder of the twelve-gate circuit `c0` after deleting `S`. -/
structure RemAt (c0 : Circuit) (S : List Nat) (d : Circuit) (π : Nat → Nat) : Prop where
  crit : KnuthCritGeneral.CritAt 4 1 d
  len : d.length = 9
  graph : GraphTracked c0 S d π
  acount : Acount d + kin true c0 S = Acount c0
  xcount : Xcount d + kin false c0 S = Xcount c0

/-- **Exact remainder.** A twelve-gate circuit for the expensive cofactor with three
`LocalDegen` positions shortens exactly to a critical nine-gate circuit. -/
theorem remAt_of (r : Nat) (hδ : (6 + r) % 3 ≠ 0) (bb : Bool) (hthr : fixThr 6 r bb = 4)
    {c0 : Circuit} (hwf0 : WFFrom 0 c0)
    (hcomp0 : ∀ x, circuitOutput c0 x = MOD 3 (r + 2 * bn bb) 5 x)
    (hlen0 : c0.length = 12) {S : List Nat} (hnd : S.Nodup) (hS3 : 3 ≤ S.length)
    (hS : ∀ q ∈ S, q < c0.length ∧ LocalDegen c0 q) :
    S.length = 3 ∧ ∃ d π, RemAt c0 S d π := by
  obtain ⟨d, hdwf, hdcomp, hdlen, _, _, hexact⟩ :=
    shorten_graph_exact (MOD3_not_const _ 5 (by omega)) (MOD3_not_proj _ 5 (by omega))
      hwf0 hcomp0 hnd hS
  have hK6 : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  have hK : knuthK 5 (r + 2 * bn bb) + 4 = 13 := by
    have h := knuthK_fix 5 r bb (by omega)
    simp only [Nat.reduceAdd] at h
    rw [hthr, hK6] at h
    exact h
  have hlow := KnuthFiveExact.kLower_five (r + 2 * bn bb) d hdwf hdcomp
  have hd9 : d.length = 9 := by omega
  have hS3' : S.length = 3 := by omega
  obtain ⟨hA', hX', π, hG⟩ := hexact (by omega)
  have hres : (r + 2 * bn bb) % 3 = 1 := by
    have h9 : knuthK 5 (r + 2 * bn bb) = 9 := by omega
    unfold knuthK knuthDelta at h9
    split at h9 <;> omega
  have hK51 : knuthK 5 1 = 9 := rfl
  have hdmin : LengthMinimalFor (MOD 3 1 5) d :=
    ⟨hdwf, fun x => by rw [hdcomp, MOD_mod_residue, hres], fun E hEw hEc => by
      have hb := KnuthFiveExact.kLower_five 1 E hEw hEc
      omega⟩
  exact ⟨hS3', d, π, ⟨by omega, by omega, hdmin, by omega, KnuthMenu.kLower_four⟩, hd9, hG,
    hA', hX'⟩

theorem nodup_map_of_inj {f : Nat → Nat} : ∀ (l : List Nat), l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hnd, hinj => by
      rw [List.map_cons, List.nodup_cons]
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
      refine ⟨fun hm => ?_, nodup_map_of_inj l hl (fun x hx y hy =>
        hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
      have hba : b = a := hinj b (List.mem_cons_of_mem _ hb) a (by simp) hfb
      exact ha (hba ▸ hb)

theorem nodup3_of_map {f : Nat → Nat} {a b c : Nat} (h : [f a, f b, f c].Nodup) :
    [a, b, c].Nodup := by
  obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
  obtain ⟨h3, _⟩ := List.nodup_cons.mp h2
  refine List.nodup_cons.mpr ⟨fun hm => h1 ?_, List.nodup_cons.mpr ⟨fun hm => h3 ?_,
    List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with e | e <;> rw [e] <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rw [hm]

/-- Every gate of the remainder is the image of a survivor. -/
theorem RemAt.surj {c0 : Circuit} {S : List Nat} {d : Circuit} {π : Nat → Nat}
    (h : RemAt c0 S d π) (hlen0 : c0.length = 12) (hS3 : S.length = 3) {w : Nat}
    (hw : w < d.length) : ∃ q, q < c0.length ∧ q ∉ S ∧ π q = w := by
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ q, q < c0.length → q ∉ S → π q ≠ w := fun q hq hqS he => hno ⟨q, hq, hqS, he⟩
  have hLM := filter_length_add (List.range c0.length) (fun q => decide (q ∈ S))
  have hM : ((List.range c0.length).filter (fun q => decide (q ∈ S))).length ≤ S.length :=
    L4R9ListCore.nodup_subset_length_le _ S (List.nodup_range.filter _) (fun q hq => by
      simpa using (List.mem_filter.mp hq).2)
  have hLnd : (((List.range c0.length).filter (fun q => !decide (q ∈ S))).map π).Nodup := by
    apply nodup_map_of_inj _ (List.nodup_range.filter _)
    intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
    have haS : a ∉ S := by simpa using ha2
    have hbS : b ∉ S := by simpa using hb2
    have ha' := List.mem_range.mp ha1
    have hb' := List.mem_range.mp hb1
    rcases Nat.lt_trichotomy a b with hlt | heq | hgt
    · have := h.graph.2.1 a b haS hbS hlt hb'
      omega
    · exact heq
    · have := h.graph.2.1 b a hbS haS hgt ha'
      omega
  have hsub : ∀ a ∈ ((List.range c0.length).filter (fun q => !decide (q ∈ S))).map π,
      a ∈ (List.range d.length).erase w := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq
    have hqS : q ∉ S := by simpa using hq2
    have hq' := List.mem_range.mp hq1
    exact (List.mem_erase_of_ne (hno' q hq' hqS)).mpr (List.mem_range.mpr (h.graph.1 q hq' hqS))
  have hle := L4R9ListCore.nodup_subset_length_le _ _ hLnd hsub
  rw [List.length_map, List.length_erase_of_mem (List.mem_range.mpr hw), List.length_range,
    h.len] at hle
  rw [List.length_range] at hLM
  omega

theorem isAndFn_rewireGate (p : Nat) (z : Wire) (s : Bool) (g : GateDef) :
    isAndFn (rewireGate p z s g).fn = isAndFn g.fn :=
  (survives_rewire p z s g).1

/-- An operand after fixing input 5 at `bb`, reading `Q` for `T` and `V` for `S5`. -/
def sub0 (bb : Bool) (T Q S5 : Nat) (V w : Wire) : Wire :=
  rewireWire S5 V (rewireWire T (.gate Q) (fixInputWire 5 bb w))

/-- The operand `w` becomes an input after the rewiring. -/
def InpAfter (S5 : Nat) (V w : Wire) : Prop :=
  KnuthAnchor.IsInp w ∨ (w = .gate S5 ∧ KnuthAnchor.IsInp V)

/-- An XOR gate that becomes an anchor after the rewiring. -/
def AncAfter (D : Circuit) (S5 : Nat) (V : Wire) (q : Nat) : Prop :=
  (∃ s, (D.getD q GATE_DEFAULT).fn = .xorLike s) ∧
    (InpAfter S5 V (D.getD q GATE_DEFAULT).lhs ↔ ¬ InpAfter S5 V (D.getD q GATE_DEFAULT).rhs)

theorem isInp_sub0 {bb : Bool} {T Q S5 : Nat} {V : Wire} (hQS : Q ≠ S5) (hTS : T ≠ S5)
    {w : Wire} (hw : w ≠ .inp 5) :
    KnuthAnchor.IsInp (sub0 bb T Q S5 V w) ↔ InpAfter S5 V w := by
  unfold InpAfter
  cases w with
  | inp j =>
      have hj : j ≠ 5 := fun h => hw (by rw [h])
      simp [sub0, fixInputWire, hj, rewireWire, KnuthAnchor.IsInp]
  | const b => simp [sub0, fixInputWire, rewireWire, KnuthAnchor.IsInp]
  | gate k =>
      by_cases hkT : k = T
      · subst hkT
        simp [sub0, fixInputWire, rewireWire, hQS, hTS, KnuthAnchor.IsInp]
      · by_cases hkS : k = S5
        · subst hkS
          simp [sub0, fixInputWire, rewireWire, hkT, KnuthAnchor.IsInp]
        · simp [sub0, fixInputWire, rewireWire, hkT, hkS, KnuthAnchor.IsInp]

theorem sub0_good {bb : Bool} {T Q S5 G : Nat} {V : Wire} (hQS : Q ≠ S5) (hQG : Q ≠ G)
    (hQT : Q ≠ T) (hVc : ∀ b, V ≠ .const b)
    (hVS : ∀ k, V = .gate k → k ≠ S5 ∧ k ≠ G ∧ k ≠ T)
    {w : Wire} (hw5 : w ≠ .inp 5) (hwc : ∀ b, w ≠ .const b) (hwG : w ≠ .gate G) :
    (∃ j, sub0 bb T Q S5 V w = .inp j) ∨
      (∃ k, sub0 bb T Q S5 V w = .gate k ∧ k ∉ [S5, G, T]) := by
  cases w with
  | inp j =>
      have hj : j ≠ 5 := fun h => hw5 (by rw [h])
      exact Or.inl ⟨j, by simp [sub0, fixInputWire, hj, rewireWire]⟩
  | const b => exact absurd rfl (hwc b)
  | gate k =>
      by_cases hkT : k = T
      · subst hkT
        exact Or.inr ⟨Q, by simp [sub0, fixInputWire, rewireWire, hQS], by simp [hQS, hQG, hQT]⟩
      · by_cases hkS : k = S5
        · subst hkS
          have he : sub0 bb T Q k V (.gate k) = V := by simp [sub0, fixInputWire, rewireWire, hkT]
          rw [he]
          cases V with
          | inp j => exact Or.inl ⟨j, rfl⟩
          | const b => exact absurd rfl (hVc b)
          | gate k' =>
              obtain ⟨h1, h2, h3⟩ := hVS k' rfl
              exact Or.inr ⟨k', rfl, by simp [h1, h2, h3]⟩
        · have hkG : k ≠ G := fun h => hwG (by rw [h])
          exact Or.inr ⟨k, by simp [sub0, fixInputWire, rewireWire, hkT, hkS],
            by simp [hkS, hkG, hkT]⟩

/-- An input or surviving gate operand keeps its form in the remainder. -/
theorem isInp_lhs_iff {c0 d : Circuit} {S : List Nat} {π : Nat → Nat}
    (hG : GraphTracked c0 S d π) {q : Nat} (hq : q < c0.length) (hqS : q ∉ S)
    (hw : (∃ j, (c0.getD q GATE_DEFAULT).lhs = .inp j) ∨
      (∃ k, (c0.getD q GATE_DEFAULT).lhs = .gate k ∧ k ∉ S)) :
    KnuthAnchor.IsInp (d.getD (π q) GATE_DEFAULT).lhs ↔
      KnuthAnchor.IsInp (c0.getD q GATE_DEFAULT).lhs := by
  rcases hw with ⟨j, hj⟩ | ⟨k, hk, hkS⟩
  · rw [hj, (hG.2.2.1 q hq hqS).2.1 j hj]
  · rw [hk, (hG.2.2.2.1 q k hq hqS hkS).1 hk]
    exact ⟨fun ⟨_, hi⟩ => Wire.noConfusion hi, fun ⟨_, hi⟩ => Wire.noConfusion hi⟩

theorem isInp_rhs_iff {c0 d : Circuit} {S : List Nat} {π : Nat → Nat}
    (hG : GraphTracked c0 S d π) {q : Nat} (hq : q < c0.length) (hqS : q ∉ S)
    (hw : (∃ j, (c0.getD q GATE_DEFAULT).rhs = .inp j) ∨
      (∃ k, (c0.getD q GATE_DEFAULT).rhs = .gate k ∧ k ∉ S)) :
    KnuthAnchor.IsInp (d.getD (π q) GATE_DEFAULT).rhs ↔
      KnuthAnchor.IsInp (c0.getD q GATE_DEFAULT).rhs := by
  rcases hw with ⟨j, hj⟩ | ⟨k, hk, hkS⟩
  · rw [hj, (hG.2.2.1 q hq hqS).2.2 j hj]
  · rw [hk, (hG.2.2.2.1 q k hq hqS hkS).2 hk]
    exact ⟨fun ⟨_, hi⟩ => Wire.noConfusion hi, fun ⟨_, hi⟩ => Wire.noConfusion hi⟩

/-- Input `i` of `D`: the AND gate `G` reads it with blocking bit `bb` and reads no gate, the
other reader `Si = i ⊕ V` is an XOR gate, and the XOR gate `T = Q ⊕ G` alone reads `G`. -/
structure SideAt (D : Circuit) (i G Si T Q : Nat) (V : Wire) (bb : Bool) : Prop where
  hi : i < 6
  hG : G < D.length
  hS : Si < D.length
  hT : T < D.length
  andG : ∃ α β γ, (D.getD G GATE_DEFAULT).fn = .andLike α β γ ∧
    (((D.getD G GATE_DEFAULT).lhs = .inp i ∧ bb = α) ∨
      ((D.getD G GATE_DEFAULT).rhs = .inp i ∧ bb = β))
  gG : ∀ k, refsGateB (D.getD G GATE_DEFAULT) k = false
  xorS : ∃ s, (D.getD Si GATE_DEFAULT).fn = .xorLike s
  opsS : ((D.getD Si GATE_DEFAULT).lhs = .inp i ∧ (D.getD Si GATE_DEFAULT).rhs = V) ∨
    ((D.getD Si GATE_DEFAULT).lhs = V ∧ (D.getD Si GATE_DEFAULT).rhs = .inp i)
  xorT : ∃ s, (D.getD T GATE_DEFAULT).fn = .xorLike s
  opsT : ((D.getD T GATE_DEFAULT).lhs = .gate Q ∧ (D.getD T GATE_DEFAULT).rhs = .gate G) ∨
    ((D.getD T GATE_DEFAULT).lhs = .gate G ∧ (D.getD T GATE_DEFAULT).rhs = .gate Q)
  readers : ∀ q, q < D.length → refsInpB (D.getD q GATE_DEFAULT) i = true → q = G ∨ q = Si
  onlyT : ∀ q, q < D.length → refsGateB (D.getD q GATE_DEFAULT) G = true → q = T
  VT : V ≠ .gate T
  QS : Q ≠ Si

/-- **Census at input 5.** The expensive fixation of input 5 deletes exactly `S5, G, T`; the
remainder is critical, so `A = 5`, `X = 7`; an AND reader of `S5 = 5 ⊕ x_j` would read an input
of the remainder (K1); and an anchor after the rewiring comes with two more. -/
theorem census5 (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {D : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) D) (hlen : D.length ≤ 12)
    {G S5 T Q : Nat} {V : Wire} {bb : Bool} (h : SideAt D 5 G S5 T Q V bb)
    (hthr : fixThr 6 r bb = 4) :
    Acount D = 5 ∧ Xcount D = 7 ∧
    (KnuthAnchor.IsInp V → ∀ q, q < D.length → isAndFn (D.getD q GATE_DEFAULT).fn = true →
      refsGateB (D.getD q GATE_DEFAULT) S5 = true → False) ∧
    (∀ q0, q0 < D.length → q0 ∉ [S5, G, T] → AncAfter D S5 V q0 →
      ∃ q1 q2, q1 < D.length ∧ q1 ∉ [S5, G, T] ∧ AncAfter D S5 V q1 ∧
        q2 < D.length ∧ q2 ∉ [S5, G, T] ∧ AncAfter D S5 V q2 ∧ [q0, q1, q2].Nodup) := by
  have hwf := hmin.wf
  have hprof := MOD3_profile r 6 (by omega)
  have hD12 := KnuthSix.six_length_eq r hδ hmin hlen
  obtain ⟨α, β, γ, hfG, hGr⟩ := h.andG
  obtain ⟨sS0, hfS⟩ := h.xorS
  obtain ⟨sT0, hfT⟩ := h.xorT
  have hGT : G < T := gate_operand_lt hwf h.hT (by
    rcases h.opsT with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr h2
    · exact Or.inl h1)
  have hQT : Q < T := gate_operand_lt hwf h.hT (by
    rcases h.opsT with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2)
  have hSG : S5 ≠ G := fun he => by rw [he, hfG] at hfS; cases hfS
  have hST : S5 ≠ T := by
    intro he
    rw [he] at hfS
    rcases h.opsS with ⟨h1, _⟩ | ⟨_, h2⟩ <;> rcases h.opsT with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [← he] at h3 h4
    · rw [h1] at h3; cases h3
    · rw [h1] at h3; cases h3
    · rw [h2] at h4; cases h4
    · rw [h2] at h4; cases h4
  have hTnd := no_duplicate_operand_of_lengthMinimal hmin hprof h.hT
  rw [← getD_ops h.hT] at hTnd
  have hQG : Q ≠ G := by
    intro he
    apply hTnd
    rcases h.opsT with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, he]
  have hSc := no_const_operand_of_lengthMinimal hmin hprof h.hS
  have hSnd := no_duplicate_operand_of_lengthMinimal hmin hprof h.hS
  rw [← getD_ops h.hS] at hSc hSnd
  have hVc : ∀ b, V ≠ .const b := by
    intro b hb
    rcases h.opsS with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hSc (Or.inr ⟨b, by rw [h2, hb]⟩)
    · exact hSc (Or.inl ⟨b, by rw [h1, hb]⟩)
  have hV5 : V ≠ .inp 5 := by
    intro hv
    apply hSnd
    rcases h.opsS with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, hv]
  have hVlt : ∀ k, V = .gate k → k < S5 := by
    intro k hk
    apply gate_operand_lt hwf h.hS
    rcases h.opsS with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr (h2.trans hk)
    · exact Or.inl (h1.trans hk)
  have hVS : ∀ k, V = .gate k → k ≠ S5 ∧ k ≠ G ∧ k ≠ T := by
    intro k hk
    refine ⟨by have := hVlt k hk; omega, fun hkG => ?_, fun hkT => h.VT (by rw [hk, hkT])⟩
    have hr : refsGateB (D.getD S5 GATE_DEFAULT) G = true := by
      rcases h.opsS with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact KnuthCritical.refsGateB_of_rhs (by rw [h2, hk, hkG])
      · exact KnuthCritical.refsGateB_of_lhs (by rw [h1, hk, hkG])
    exact hST (h.onlyT S5 h.hS hr)
  -- the intermediate circuits
  have hwf1 : WFFrom 0 (fixInput 5 bb D) := WFFrom_fixInput 0 5 bb D hwf
  have hc1 : ∀ q, q < D.length →
      (fixInput 5 bb D).getD q GATE_DEFAULT = fixInputGate 5 bb (D.getD q GATE_DEFAULT) :=
    fun q hq => KnuthSix.fix5_getD bb hq
  have hG1 : G < (fixInput 5 bb D).length := by rw [fixInput_length]; exact h.hG
  have hT1 : T < (fixInput 5 bb D).length := by rw [fixInput_length]; exact h.hT
  have hS1 : S5 < (fixInput 5 bb D).length := by rw [fixInput_length]; exact h.hS
  have hGc : ∀ x, (runCircuitAux x [] (fixInput 5 bb D)).getD G false = γ := by
    intro x
    rw [gate_value hwf1 hG1 x, hc1 G h.hG]
    show evalGate (D.getD G GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 5 bb (D.getD G GATE_DEFAULT).lhs))
      (getWire x _ (fixInputWire 5 bb (D.getD G GATE_DEFAULT).rhs)) = γ
    rcases hGr with ⟨hl, hb⟩ | ⟨hr, hb⟩
    · rw [hfG, hl]
      subst hb
      simp [evalGate, fixInputWire, getWire]
    · rw [hfG, hr]
      subst hb
      simp [evalGate, fixInputWire, getWire]
  have hTc : ∀ x, (runCircuitAux x [] (fixInput 5 bb D)).getD T false =
      xor (getWire x (runCircuitAux x [] (fixInput 5 bb D)) (.gate Q)) (xor γ sT0) := by
    intro x
    rw [gate_value hwf1 hT1 x, hc1 T h.hT]
    show evalGate (D.getD T GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 5 bb (D.getD T GATE_DEFAULT).lhs))
      (getWire x _ (fixInputWire 5 bb (D.getD T GATE_DEFAULT).rhs)) = _
    have hg := hGc x
    rcases h.opsT with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hfT, h1, h2]
      simp only [evalGate, fixInputWire, getWire] at hg ⊢
      rw [hg]
      cases (runCircuitAux x [] (fixInput 5 bb D)).getD Q false <;> cases γ <;> cases sT0 <;> rfl
    · rw [hfT, h1, h2]
      simp only [evalGate, fixInputWire, getWire] at hg ⊢
      rw [hg]
      cases (runCircuitAux x [] (fixInput 5 bb D)).getD Q false <;> cases γ <;> cases sT0 <;> rfl
  have hfixV : fixInputWire 5 bb V = V := by
    cases V with
    | inp j =>
        have hj : j ≠ 5 := fun e => hV5 (by rw [e])
        simp [fixInputWire, hj]
    | gate k => rfl
    | const b => rfl
  have hSv : ∀ x, (runCircuitAux x [] (fixInput 5 bb D)).getD S5 false =
      xor (getWire x (runCircuitAux x [] (fixInput 5 bb D)) V) (xor bb sS0) := by
    intro x
    rw [gate_value hwf1 hS1 x, hc1 S5 h.hS]
    show evalGate (D.getD S5 GATE_DEFAULT).fn
      (getWire x _ (fixInputWire 5 bb (D.getD S5 GATE_DEFAULT).lhs))
      (getWire x _ (fixInputWire 5 bb (D.getD S5 GATE_DEFAULT).rhs)) = _
    rcases h.opsS with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hfS, h1, h2, hfixV]
      show xor (xor bb (getWire x (runCircuitAux x [] (fixInput 5 bb D)) V)) sS0 = _
      rw [Bool.xor_comm bb, Bool.xor_assoc]
    · rw [hfS, h1, h2, hfixV]
      show xor (xor (getWire x (runCircuitAux x [] (fixInput 5 bb D)) V) bb) sS0 = _
      rw [Bool.xor_assoc]
  have hVle : ∀ k, V = .gate k → k ≤ S5 := fun k hk => Nat.le_of_lt (hVlt k hk)
  have hQle : ∀ k, Wire.gate Q = .gate k → k ≤ T := by
    intro k hk
    cases hk
    omega
  have hwf2 : WFFrom 0 (rewireCircuit T (.gate Q) (xor γ sT0) (fixInput 5 bb D)) :=
    WFFrom_rewireCircuit 0 T (.gate Q) _ hQle _ hwf1
  have hwf0 : WFFrom 0 (rewireCircuit S5 V (xor bb sS0)
      (rewireCircuit T (.gate Q) (xor γ sT0) (fixInput 5 bb D))) :=
    WFFrom_rewireCircuit 0 S5 V _ hVle _ hwf2
  have hrun2 : ∀ x, runCircuitAux x [] (fixInput 5 bb D) =
      runCircuitAux x [] (rewireCircuit T (.gate Q) (xor γ sT0) (fixInput 5 bb D)) :=
    fun x => rewireCircuit_correct T (.gate Q) _ x _ hwf1 hT1 hQle (hTc x)
  have hrun0 : ∀ x, runCircuitAux x [] (fixInput 5 bb D) =
      runCircuitAux x [] (rewireCircuit S5 V (xor bb sS0)
        (rewireCircuit T (.gate Q) (xor γ sT0) (fixInput 5 bb D))) := by
    intro x
    rw [hrun2 x]
    exact rewireCircuit_correct S5 V _ x _ hwf2 (by simpa using h.hS) hVle
      (by rw [← hrun2 x]; exact hSv x)
  generalize hc0 : rewireCircuit S5 V (xor bb sS0)
    (rewireCircuit T (.gate Q) (xor γ sT0) (fixInput 5 bb D)) = c0 at hwf0 hrun0
  have hlen0 : c0.length = D.length := by rw [← hc0]; simp
  have hcomp0 : ∀ x, circuitOutput c0 x = MOD 3 (r + 2 * bn bb) 5 x := by
    intro x
    have he : circuitOutput c0 x = circuitOutput (fixInput 5 bb D) x := by
      unfold circuitOutput
      rw [← hrun0 x]
    rw [he, circuitOutput_fixInput, hmin.computes, MOD_fixLast]
  have hget0 : ∀ q, q < D.length → c0.getD q GATE_DEFAULT = rewireGate S5 V (xor bb sS0)
      (rewireGate T (.gate Q) (xor γ sT0) (fixInputGate 5 bb (D.getD q GATE_DEFAULT))) := by
    intro q hq
    rw [← hc0, KnuthAnchor.rewire_getD _ _ _ _ (by simpa using hq),
      KnuthAnchor.rewire_getD _ _ _ _ (by simpa using hq), hc1 q hq]
  have hlhs0 : ∀ q, q < D.length →
      (c0.getD q GATE_DEFAULT).lhs = sub0 bb T Q S5 V (D.getD q GATE_DEFAULT).lhs := by
    intro q hq
    rw [hget0 q hq]
    rfl
  have hrhs0 : ∀ q, q < D.length →
      (c0.getD q GATE_DEFAULT).rhs = sub0 bb T Q S5 V (D.getD q GATE_DEFAULT).rhs := by
    intro q hq
    rw [hget0 q hq]
    rfl
  have hkind0 : ∀ q, q < D.length →
      isAndFn (c0.getD q GATE_DEFAULT).fn = isAndFn (D.getD q GATE_DEFAULT).fn := by
    intro q hq
    rw [hget0 q hq, isAndFn_rewireGate, isAndFn_rewireGate]
    rfl
  have hGv0 : ∀ x, (runCircuitAux x [] c0).getD G false = γ := by
    intro x
    rw [← hrun0 x]
    exact hGc x
  have hTG' : G ≠ T := by omega
  have hGS' : G ≠ S5 := Ne.symm hSG
  have hS0 : ∀ q ∈ [S5, G, T], q < c0.length ∧ LocalDegen c0 q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨by rw [hlen0]; exact h.hS, localDegen_of_const_operand hwf0
        (by rw [hlen0]; exact h.hS) bb ?_⟩
      rcases h.opsS with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl (fun x => by rw [hlhs0 _ h.hS, h1]; rfl)
      · exact Or.inr (fun x => by rw [hrhs0 _ h.hS, h2]; rfl)
    · refine ⟨by rw [hlen0]; exact h.hG, localDegen_of_const_operand hwf0
        (by rw [hlen0]; exact h.hG) bb ?_⟩
      rcases hGr with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl (fun x => by rw [hlhs0 _ h.hG, h1]; rfl)
      · exact Or.inr (fun x => by rw [hrhs0 _ h.hG, h2]; rfl)
    · refine ⟨by rw [hlen0]; exact h.hT, localDegen_of_reads_const hwf0
        (by rw [hlen0]; exact h.hT) γ hGv0 ?_⟩
      rcases h.opsT with ⟨_, h2⟩ | ⟨h1, _⟩
      · right
        rw [hrhs0 _ h.hT, h2]
        simp [sub0, fixInputWire, rewireWire, hTG', hGS']
      · left
        rw [hlhs0 _ h.hT, h1]
        simp [sub0, fixInputWire, rewireWire, hTG', hGS']
  have hnd : [S5, G, T].Nodup := by simp [hSG, hST, hTG']
  obtain ⟨_, d, π, hR⟩ := remAt_of r hδ bb hthr hwf0 hcomp0 (by rw [hlen0, hD12]) hnd
    (by simp) hS0
  -- counts
  have hkc : ∀ b, kcount b c0 = kcount b D := by
    intro b
    have := kcount_add_kin b (c := D) (c' := c0) hlen0 (S := []) List.nodup_nil
      (fun _ h => by simp at h) (fun q hq _ => hkind0 q hq)
    simpa [kin] using this
  have hA0 : Acount c0 = Acount D := by rw [← kcount_true, ← kcount_true, hkc]
  have hX0 : Xcount c0 = Xcount D := by rw [← kcount_false, ← kcount_false, hkc]
  have hkS : kindB true (c0.getD S5 GATE_DEFAULT) = false := by
    unfold kindB
    rw [hkind0 S5 h.hS, hfS]
    rfl
  have hkG : kindB true (c0.getD G GATE_DEFAULT) = true := by
    unfold kindB
    rw [hkind0 G h.hG, hfG]
    rfl
  have hkT : kindB true (c0.getD T GATE_DEFAULT) = false := by
    unfold kindB
    rw [hkind0 T h.hT, hfT]
    rfl
  have hkinT : kin true c0 [S5, G, T] = 1 := by
    unfold kin
    rw [filter_cons_false (fun q => kindB true (c0.getD q GATE_DEFAULT)) _ hkS,
      filter_cons_true (fun q => kindB true (c0.getD q GATE_DEFAULT)) _ hkG,
      filter_cons_false (fun q => kindB true (c0.getD q GATE_DEFAULT)) _ hkT]
    rfl
  have hkinF : kin false c0 [S5, G, T] = 2 := by
    have := kin_add c0 [S5, G, T]
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hAd := hR.acount
  have hXd := hR.xcount
  rw [hkinT, hA0] at hAd
  rw [hkinF, hX0] at hXd
  have hXd5 := KnuthF1.X_ge_five hR.crit
  have hlend := Xcount_Acount_length d
  have hlenD := Xcount_Acount_length D
  have hAge : 5 ≤ Acount D := by
    have := Acount_ge_of_computes_MOD3 D hwf 6 r (by omega)
      (by rw [KnuthCofactorParity.TR_residue 6 (by omega) r]; simp [hδ]) hmin.computes
    omega
  rw [hR.len] at hlend
  have hA5 : Acount D = 5 := by omega
  have hX7 : Xcount D = 7 := by omega
  have hXd' : Xcount d = 5 := by omega
  -- survivors
  have hQT' : Q ≠ T := by omega
  have hsurv : ∀ q, q < D.length → q ∉ [S5, G, T] →
      (KnuthAnchor.IsInp (d.getD (π q) GATE_DEFAULT).lhs ↔
        InpAfter S5 V (D.getD q GATE_DEFAULT).lhs) ∧
      (KnuthAnchor.IsInp (d.getD (π q) GATE_DEFAULT).rhs ↔
        InpAfter S5 V (D.getD q GATE_DEFAULT).rhs) := by
    intro q hq hqS
    have hqS' : q ≠ S5 ∧ q ≠ G ∧ q ≠ T := by simpa using hqS
    have hq0 : q < c0.length := by rw [hlen0]; exact hq
    have hc := no_const_operand_of_lengthMinimal hmin hprof hq
    rw [← getD_ops hq] at hc
    have hl5 : (D.getD q GATE_DEFAULT).lhs ≠ .inp 5 := fun he => by
      rcases h.readers q hq (refsInpB_of_reads (Or.inl he)) with e | e
      · exact hqS'.2.1 e
      · exact hqS'.1 e
    have hr5 : (D.getD q GATE_DEFAULT).rhs ≠ .inp 5 := fun he => by
      rcases h.readers q hq (refsInpB_of_reads (Or.inr he)) with e | e
      · exact hqS'.2.1 e
      · exact hqS'.1 e
    have hlG : (D.getD q GATE_DEFAULT).lhs ≠ .gate G := fun he =>
      hqS'.2.2 (h.onlyT q hq (KnuthCritical.refsGateB_of_lhs he))
    have hrG : (D.getD q GATE_DEFAULT).rhs ≠ .gate G := fun he =>
      hqS'.2.2 (h.onlyT q hq (KnuthCritical.refsGateB_of_rhs he))
    have hlc : ∀ b, (D.getD q GATE_DEFAULT).lhs ≠ .const b := fun b he => hc (Or.inl ⟨b, he⟩)
    have hrc : ∀ b, (D.getD q GATE_DEFAULT).rhs ≠ .const b := fun b he => hc (Or.inr ⟨b, he⟩)
    constructor
    · refine (isInp_lhs_iff hR.graph hq0 hqS (by
        rw [hlhs0 q hq]
        exact sub0_good h.QS hQG hQT' hVc hVS hl5 hlc hlG)).trans ?_
      rw [hlhs0 q hq]
      exact isInp_sub0 h.QS (Ne.symm hST) hl5
    · refine (isInp_rhs_iff hR.graph hq0 hqS (by
        rw [hrhs0 q hq]
        exact sub0_good h.QS hQG hQT' hVc hVS hr5 hrc hrG)).trans ?_
      rw [hrhs0 q hq]
      exact isInp_sub0 h.QS (Ne.symm hST) hr5
  have hkd : ∀ q, q < D.length → q ∉ [S5, G, T] →
      isAndFn (d.getD (π q) GATE_DEFAULT).fn = isAndFn (D.getD q GATE_DEFAULT).fn :=
    fun q hq hqS => ((hR.graph.2.2.1 q (by rw [hlen0]; exact hq) hqS).1).trans (hkind0 q hq)
  have hanc : ∀ q, q < D.length → q ∉ [S5, G, T] →
      (KnuthAnchor.Anchor d (π q) ↔ AncAfter D S5 V q) := by
    intro q hq hqS
    obtain ⟨hl, hr⟩ := hsurv q hq hqS
    have hk := hkd q hq hqS
    have hlt := hR.graph.1 q (by rw [hlen0]; exact hq) hqS
    constructor
    · rintro ⟨_, ⟨s, hs⟩, hiff⟩
      refine ⟨xor_of_isAndFn (by rw [← hk, hs]; rfl), ?_⟩
      rw [← hl, ← hr]
      exact hiff
    · rintro ⟨⟨s, hs⟩, hiff⟩
      refine ⟨hlt, xor_of_isAndFn (by rw [hk, hs]; rfl), ?_⟩
      rw [hl, hr]
      exact hiff
  have hK1 : KnuthAnchor.IsInp V → ∀ q, q < D.length →
      isAndFn (D.getD q GATE_DEFAULT).fn = true →
      refsGateB (D.getD q GATE_DEFAULT) S5 = true → False := by
    rintro ⟨j, hj⟩ q hq hqa hqr
    have hSq : S5 < q := gate_operand_lt hwf hq (reads_of_refsGateB hqr)
    have hqG : q ≠ G := by
      intro he
      rw [he, h.gG] at hqr
      cases hqr
    have hqT : q ≠ T := by
      intro he
      rw [he, hfT] at hqa
      cases hqa
    have hqS5 : q ≠ S5 := by omega
    have hqS : q ∉ [S5, G, T] := by simp [hqS5, hqG, hqT]
    have hq0 : q < c0.length := by rw [hlen0]; exact hq
    obtain ⟨a', b', c', hfd⟩ := and_of_isAndFn ((hkd q hq hqS).trans hqa)
    have hlt := hR.graph.1 q hq0 hqS
    have hsub : sub0 bb T Q S5 V (.gate S5) = .inp j := by
      simp [sub0, fixInputWire, rewireWire, hST, hj]
    rcases reads_of_refsGateB hqr with hl | hr
    · have h0 : (c0.getD q GATE_DEFAULT).lhs = .inp j := by rw [hlhs0 q hq, hl, hsub]
      exact KnuthCritGeneral.CritAt.K1 hR.crit (π q) hlt a' b' c' hfd j
        (Or.inl ((hR.graph.2.2.1 q hq0 hqS).2.1 j h0))
    · have h0 : (c0.getD q GATE_DEFAULT).rhs = .inp j := by rw [hrhs0 q hq, hr, hsub]
      exact KnuthCritGeneral.CritAt.K1 hR.crit (π q) hlt a' b' c' hfd j
        (Or.inr ((hR.graph.2.2.1 q hq0 hqS).2.2 j h0))
  have hthree : ∀ q0, q0 < D.length → q0 ∉ [S5, G, T] → AncAfter D S5 V q0 →
      ∃ q1 q2, q1 < D.length ∧ q1 ∉ [S5, G, T] ∧ AncAfter D S5 V q1 ∧
        q2 < D.length ∧ q2 ∉ [S5, G, T] ∧ AncAfter D S5 V q2 ∧ [q0, q1, q2].Nodup := by
    intro q0 hq0 hq0S ha0
    obtain ⟨w1, w2, hw1, hw2, hnd'⟩ :=
      KnuthAnchor.three_anchors hR.crit hXd' ((hanc q0 hq0 hq0S).mpr ha0)
    obtain ⟨q1, hq1, hq1S, rfl⟩ := hR.surj (by rw [hlen0, hD12]) (by simp) hw1.lt
    obtain ⟨q2, hq2, hq2S, rfl⟩ := hR.surj (by rw [hlen0, hD12]) (by simp) hw2.lt
    rw [hlen0] at hq1 hq2
    exact ⟨q1, q2, hq1, hq1S, (hanc q1 hq1 hq1S).mp hw1, hq2, hq2S, (hanc q2 hq2 hq2S).mp hw2,
      nodup3_of_map hnd'⟩
  exact ⟨hA5, hX7, hK1, hthree⟩

theorem refsInpB_relabel_swapm (v m : Nat) (gd : GateDef) :
    refsInpB (relabelGate (swapIdx v m) gd) m = refsInpB gd v := by
  have hw : ∀ w : Wire, (relabelWire (swapIdx v m) w == Wire.inp m) = (w == Wire.inp v) := by
    intro w
    cases w with
    | inp j =>
        simp only [relabelWire]
        by_cases h : j = v
        · simp [h, (swapIdx_eq_right v m v).2 rfl]
        · have : swapIdx v m j ≠ m := fun he => h ((swapIdx_eq_right v m j).1 he)
          rw [Bool.eq_iff_iff]
          simp [beq_iff_eq, h, this]
    | gate q => rfl
    | const b => rfl
  simp only [refsInpB, relabelGate, hw]

theorem isInp_relabel (σ : Nat → Nat) (w : Wire) :
    KnuthAnchor.IsInp (relabelWire σ w) ↔ KnuthAnchor.IsInp w := by
  cases w with
  | inp j => exact ⟨fun _ => ⟨j, rfl⟩, fun _ => ⟨σ j, rfl⟩⟩
  | gate k => exact ⟨fun ⟨_, h⟩ => Wire.noConfusion h, fun ⟨_, h⟩ => Wire.noConfusion h⟩
  | const b => exact ⟨fun ⟨_, h⟩ => Wire.noConfusion h, fun ⟨_, h⟩ => Wire.noConfusion h⟩

theorem inpAfter_relabel (σ : Nat → Nat) (S5 : Nat) (V w : Wire) :
    InpAfter S5 (relabelWire σ V) (relabelWire σ w) ↔ InpAfter S5 V w := by
  unfold InpAfter
  rw [isInp_relabel, isInp_relabel, relabelWire_gate_iff]

theorem ancAfter_relabel (σ : Nat → Nat) {C : Circuit} {S5 : Nat} {V : Wire} {q : Nat}
    (hq : q < C.length) :
    AncAfter (relabel σ C) S5 (relabelWire σ V) q ↔ AncAfter C S5 V q := by
  unfold AncAfter
  rw [relabel_getD σ hq]
  simp only [relabelGate, inpAfter_relabel]

/-- **Census at any input** (`census5` after moving `i` last). -/
theorem censusAt (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    {i G Si T Q : Nat} {V : Wire} {bb : Bool} (h : SideAt C i G Si T Q V bb)
    (hthr : fixThr 6 r bb = 4) :
    Acount C = 5 ∧ Xcount C = 7 ∧
    (KnuthAnchor.IsInp V → ∀ q, q < C.length → isAndFn (C.getD q GATE_DEFAULT).fn = true →
      refsGateB (C.getD q GATE_DEFAULT) Si = true → False) ∧
    (∀ q0, q0 < C.length → q0 ∉ [Si, G, T] → AncAfter C Si V q0 →
      ∃ q1 q2, q1 < C.length ∧ q1 ∉ [Si, G, T] ∧ AncAfter C Si V q1 ∧
        q2 < C.length ∧ q2 ∉ [Si, G, T] ∧ AncAfter C Si V q2 ∧ [q0, q1, q2].Nodup) := by
  have dmin := (KnuthPairRestrict.relabel_step hmin h.hi (by omega : 5 < 6)).1
  have hget : ∀ q, q < C.length →
      (relabel (swapIdx i 5) C).getD q GATE_DEFAULT =
        relabelGate (swapIdx i 5) (C.getD q GATE_DEFAULT) := fun q hq => relabel_getD _ hq
  have hw5 : relabelWire (swapIdx i 5) (.inp i) = .inp 5 := congrArg Wire.inp (swapIdx_self i 5)
  have h5 : SideAt (relabel (swapIdx i 5) C) 5 G Si T Q (relabelWire (swapIdx i 5) V) bb := by
    obtain ⟨α, β, γ, hfG, hGr⟩ := h.andG
    refine ⟨by omega, by simpa using h.hG, by simpa using h.hS, by simpa using h.hT,
      ⟨α, β, γ, by rw [hget G h.hG]; exact hfG, ?_⟩,
      fun k => by rw [hget G h.hG, refsGateB_relabelGate]; exact h.gG k,
      by rw [hget Si h.hS]; exact h.xorS, ?_, by rw [hget T h.hT]; exact h.xorT, ?_,
      fun q hq hr => h.readers q (by simpa using hq)
        (by rw [hget q (by simpa using hq), refsInpB_relabel_swapm] at hr; exact hr),
      fun q hq hr => h.onlyT q (by simpa using hq)
        (by rw [hget q (by simpa using hq), refsGateB_relabelGate] at hr; exact hr),
      fun he => h.VT ((relabelWire_gate_iff _ V T).mp he), h.QS⟩
    · rw [hget G h.hG]
      rcases hGr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by show relabelWire _ _ = _; rw [h1, hw5], h2⟩
      · exact Or.inr ⟨by show relabelWire _ _ = _; rw [h1, hw5], h2⟩
    · rw [hget Si h.hS]
      rcases h.opsS with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by show relabelWire _ _ = _; rw [h1, hw5],
          by show relabelWire _ _ = _; rw [h2]⟩
      · exact Or.inr ⟨by show relabelWire _ _ = _; rw [h1],
          by show relabelWire _ _ = _; rw [h2, hw5]⟩
    · rw [hget T h.hT]
      rcases h.opsT with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by show relabelWire _ _ = _; rw [h1]; rfl,
          by show relabelWire _ _ = _; rw [h2]; rfl⟩
      · exact Or.inr ⟨by show relabelWire _ _ = _; rw [h1]; rfl,
          by show relabelWire _ _ = _; rw [h2]; rfl⟩
  obtain ⟨hA, hX, hK1, hthree⟩ := census5 r hδ dmin (by simpa using hlen) h5 hthr
  have hAC : Acount C = 5 := by rw [← Acount_relabel (swapIdx i 5) C]; exact hA
  have hXC : Xcount C = 7 := by
    have h1 := Xcount_Acount_length (relabel (swapIdx i 5) C)
    have h2 := Xcount_Acount_length C
    rw [relabel_length, Acount_relabel] at h1
    omega
  refine ⟨hAC, hXC, fun hV q hq hqa hqr => ?_, fun q0 hq0 hq0S ha0 => ?_⟩
  · exact hK1 ((isInp_relabel _ V).mpr hV) q (by simpa using hq)
      (by rw [hget q hq]; exact hqa) (by rw [hget q hq, refsGateB_relabelGate]; exact hqr)
  · obtain ⟨q1, q2, hq1, hq1S, ha1, hq2, hq2S, ha2, hnd⟩ :=
      hthree q0 (by simpa using hq0) hq0S ((ancAfter_relabel _ hq0).mpr ha0)
    rw [relabel_length] at hq1 hq2
    exact ⟨q1, q2, hq1, hq1S, (ancAfter_relabel _ hq1).mp ha1, hq2, hq2S,
      (ancAfter_relabel _ hq2).mp ha2, hnd⟩

end KnuthSixProfile
