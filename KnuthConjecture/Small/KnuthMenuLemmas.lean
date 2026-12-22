import KnuthConjecture.Small.KnuthMenu

set_option autoImplicit false
namespace KnuthMenuLemmas
open KnuthMenu
open L4GraphReducedMinimal

theorem popcountBelow_false (m : Nat) : popcountBelow m (fun _ => false) = 0 := by
  simp [popcountBelow]

/-- Flipping any coordinate below `m` changes `MOD 3 r m` at a suitable point. -/
theorem MOD3_essential (r m j : Nat) (hm : 2 ≤ m) (hj : j < m) :
    ∃ x y : Nat → Bool, (∀ k, k ≠ j → x k = y k) ∧ MOD 3 r m x ≠ MOD 3 r m y := by
  let k : Nat := if j = 0 then 1 else 0
  have hk : k < m := by simp only [k]; split <;> omega
  have hkj : k ≠ j := by simp only [k]; split <;> omega
  let z : Nat → Bool := if r % 3 = 2 then upd (fun _ => false) k true else fun _ => false
  have hzj : z j = false := by
    simp only [z]; split <;> simp [upd, Ne.symm hkj]
  have hPz : popcountBelow m z = if r % 3 = 2 then 1 else 0 := by
    simp only [z]
    split
    · have h := popcountBelow_upd_lt m k hk true (fun _ => false)
      simp only [popcountBelow_false] at h
      simpa using h
    · exact popcountBelow_false m
  refine ⟨upd z j false, upd z j true, fun t ht => by simp [upd, ht], ?_⟩
  have hx : popcountBelow m (upd z j false) = popcountBelow m z := by
    have h := popcountBelow_upd_lt m j hj false z
    simpa [hzj] using h
  have hy : popcountBelow m (upd z j true) = popcountBelow m z + 1 := by
    have h := popcountBelow_upd_lt m j hj true z
    simpa [hzj] using h
  unfold MOD
  rw [hx, hy, hPz]
  intro h
  have h' := of_decide_eq_of_decide_eq h
  split at h' <;> omega
where
  of_decide_eq_of_decide_eq {p q : Prop} [Decidable p] [Decidable q]
      (h : decide p = decide q) : (p ↔ q) := decide_eq_decide.mp h

theorem MOD3_not_const (r m : Nat) (hm : 2 ≤ m) : ∀ b : Bool, ∃ x, MOD 3 r m x ≠ b := by
  intro b
  obtain ⟨x, y, _, hxy⟩ := MOD3_essential r m 0 hm (by omega)
  by_cases hx : MOD 3 r m x = b
  · exact ⟨y, fun hy => hxy (hx.trans hy.symm)⟩
  · exact ⟨x, hx⟩

theorem MOD3_not_proj (r m : Nat) (hm : 2 ≤ m) :
    ∀ (i : Nat) (s : Bool), ∃ x, MOD 3 r m x ≠ xor (x i) s := by
  intro i s
  obtain ⟨j, hj, hij⟩ : ∃ j, j < m ∧ i ≠ j := by
    by_cases hi : i = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  obtain ⟨x, y, hagree, hxy⟩ := MOD3_essential r m j hm hj
  by_cases hx : MOD 3 r m x = xor (x i) s
  · refine ⟨y, fun hy => hxy ?_⟩
    rw [hx, hy, hagree i hij]
  · exact ⟨x, hx⟩

/-- The body of `MenuStep n` for one circuit. -/
def MenuWitness (n r : Nat) (c : Circuit) : Prop :=
  ∃ (m r' : Nat) (d : Circuit), 3 ≤ m ∧ m < n ∧ WFFrom 0 d ∧
    (∀ x, circuitOutput d x = MOD 3 r' m x) ∧
    d.length + knuthK n r ≤ c.length + knuthK m r'

/-- **Core.** After `x_m := b`, any duplicate-free set of degenerate positions
    of size at least `fixThr` is a menu witness. -/
theorem fix_degen_witness {r m : Nat} {c : Circuit} (hm : 3 ≤ m) (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (m + 1) x) (b : Bool)
    (S : List Nat) (hnd : S.Nodup)
    (hS : ∀ q ∈ S, q < c.length ∧ DegenAllX (fixInput m b c) q)
    (hlen : fixThr (m + 1) r b ≤ S.length) : MenuWitness (m + 1) r c := by
  have hwf1 := WFFrom_fixInput 0 m b c hwf
  have hcomp1 : ∀ x, circuitOutput (fixInput m b c) x = MOD 3 (r + 2 * bn b) m x := by
    intro x
    rw [circuitOutput_fixInput, hcomp, MOD_fixLast]
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ :=
    CircuitShortenMany.shorten_many (MOD3_not_const _ m (by omega))
      (MOD3_not_proj _ m (by omega)) c.length (fixInput m b c) S hwf1 hcomp1 hnd
      (fun q hq => ⟨(hS q hq).1, by rw [fixInput_length]; exact (hS q hq).1, (hS q hq).2⟩)
  rw [fixInput_length] at hdlen
  exact menu_fix hm b hcomp d hdwf (fun x => by rw [hdcomp, hcomp1]) (by omega)

/-- Positions of the gates reading input `i`. -/
def inpReaders (c : Circuit) (i : Nat) : List Nat :=
  (List.range c.length).filter (fun q => refsInpB (c.getD q GATE_DEFAULT) i)

theorem inpReaders_length (c : Circuit) (i : Nat) :
    (inpReaders c i).length = inpOutDeg c i := rfl

theorem inpReaders_nodup (c : Circuit) (i : Nat) : (inpReaders c i).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

theorem mem_inpReaders {c : Circuit} {i q : Nat} (h : q ∈ inpReaders c i) :
    ∃ hq : q < c.length,
      (c.get ⟨q, hq⟩).lhs = Wire.inp i ∨ (c.get ⟨q, hq⟩).rhs = Wire.inp i := by
  obtain ⟨hmem, href⟩ := List.mem_filter.1 h
  have hq : q < c.length := List.mem_range.1 hmem
  refine ⟨hq, ?_⟩
  rw [L4ActualGraphCounts.getD_eq_get_of_lt c q hq] at href
  simpa [refsInpB] using href

/-- **An input read by at least `fixThr` gates.** -/
theorem outdeg_witness {r m : Nat} {c : Circuit} (hm : 3 ≤ m) (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (m + 1) x) (b : Bool)
    (hdeg : fixThr (m + 1) r b ≤ inpOutDeg c m) : MenuWitness (m + 1) r c :=
  fix_degen_witness hm hwf hcomp b (inpReaders c m) (inpReaders_nodup c m)
    (fun q hq => by
      obtain ⟨hql, href⟩ := mem_inpReaders hq
      exact ⟨hql, fixInput_degenAllX m b c hwf q hql href⟩)
    (by rw [inpReaders_length]; exact hdeg)

theorem fixThr_delta_one (n r : Nat) (b : Bool) (hδ : (n + r) % 3 = 0) :
    fixThr n r b = 2 := by
  cases b <;> simp [fixThr, knuthDelta, bn, hδ]

theorem fixThr_delta_zero (n r : Nat) (hδ : (n + r) % 3 ≠ 0) :
    ∃ b, fixThr n r b = 3 := by
  have h : (n + r) % 3 = 1 ∨ (n + r) % 3 = 2 := by omega
  rcases h with h | h
  · exact ⟨true, by simp [fixThr, knuthDelta, bn, h]⟩
  · exact ⟨false, by simp [fixThr, knuthDelta, bn, h]⟩

/-- `δ = 1`: an input read twice is a witness. -/
theorem delta_one_outdeg_witness {r m : Nat} {c : Circuit} (hm : 3 ≤ m) (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (m + 1) x) (hδ : (m + 1 + r) % 3 = 0)
    (hdeg : 2 ≤ inpOutDeg c m) : MenuWitness (m + 1) r c :=
  outdeg_witness hm hwf hcomp false (by rw [fixThr_delta_one _ _ _ hδ]; exact hdeg)

/-- `δ = 0`: an input read three times is a witness. -/
theorem delta_zero_outdeg_witness {r m : Nat} {c : Circuit} (hm : 3 ≤ m) (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (m + 1) x) (hδ : (m + 1 + r) % 3 ≠ 0)
    (hdeg : 3 ≤ inpOutDeg c m) : MenuWitness (m + 1) r c := by
  obtain ⟨b, hb⟩ := fixThr_delta_zero _ _ hδ
  exact outdeg_witness hm hwf hcomp b (by rw [hb]; exact hdeg)

/-- Positions of the gates reading gate `g`. -/
def gateReaders (c : Circuit) (g : Nat) : List Nat :=
  (List.range c.length).filter (fun q => refsGateB (c.getD q GATE_DEFAULT) g)

theorem gateReaders_length (c : Circuit) (g : Nat) :
    (gateReaders c g).length = gateOutDeg c g := rfl

theorem mem_gateReaders {c : Circuit} {g q : Nat} (h : q ∈ gateReaders c g) :
    ∃ hq : q < c.length,
      (c.get ⟨q, hq⟩).lhs = Wire.gate g ∨ (c.get ⟨q, hq⟩).rhs = Wire.gate g := by
  obtain ⟨hmem, href⟩ := List.mem_filter.1 h
  have hq : q < c.length := List.mem_range.1 hmem
  refine ⟨hq, ?_⟩
  rw [L4ActualGraphCounts.getD_eq_get_of_lt c q hq] at href
  simpa [refsGateB] using href

/-- `g` together with its readers, duplicate-free (no gate reads itself). -/
theorem cone_nodup {c : Circuit} (hwf : WFFrom 0 c) (g : Nat) :
    (g :: gateReaders c g).Nodup := by
  refine List.nodup_cons.2 ⟨fun hmem => ?_,
    List.Nodup.sublist List.filter_sublist List.nodup_range⟩
  obtain ⟨hq, href⟩ := mem_gateReaders hmem
  have hw := WFFrom_get 0 c hwf g hq
  rcases href with h | h
  · have := hw.1; rw [h] at this; simp [wireRefOk] at this
  · have := hw.2; rw [h] at this; simp [wireRefOk] at this

/-- A gate that is the same constant on every input is degenerate, and so is
    every reader of it. -/
theorem cone_degen {c : Circuit} (hwf : WFFrom 0 c) (g : Nat) (hg : g < c.length)
    (bv : Bool) (hconst : ∀ x, (runCircuitAux x [] c).getD g false = bv) :
    ∀ q ∈ g :: gateReaders c g, q < c.length ∧ DegenAllX c q := by
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨hg, Or.inl ⟨bv, hconst⟩⟩
  · obtain ⟨hql, href⟩ := mem_gateReaders hq
    exact ⟨hql, cascade_degenAllX c hwf g bv hconst q hql href⟩

/-- Wire maps that fix every gate reference keep the reader lists. -/
theorem gateReaders_map (c : Circuit) (g : Nat) (φ : GateDef → GateDef)
    (hφ : ∀ gd, refsGateB (φ gd) g = refsGateB gd g) :
    gateReaders (c.map φ) g = gateReaders c g := by
  unfold gateReaders
  rw [List.length_map]
  apply List.filter_congr
  intro q hq
  have hql : q < c.length := List.mem_range.1 hq
  rw [L4ActualGraphCounts.getD_eq_get_of_lt (c.map φ) q (by simpa using hql),
    L4ActualGraphCounts.getD_eq_get_of_lt c q hql]
  simp [hφ]

theorem refsGateB_fixInputGate (i : Nat) (b : Bool) (gd : GateDef) (g : Nat) :
    refsGateB (fixInputGate i b gd) g = refsGateB gd g := by
  have hw : ∀ w : Wire, (fixInputWire i b w == Wire.gate g) = (w == Wire.gate g) := by
    intro w
    cases w with
    | inp j =>
        rw [Bool.eq_iff_iff]
        by_cases h : j = i <;> simp [fixInputWire, h, beq_iff_eq]
    | gate k => rfl
    | const c => rfl
  simp only [refsGateB, fixInputGate, hw]

/-- Under `x_m := a`, an AND gate whose left operand is `x_m` with bias `a`
    outputs its constant `cc`; the right-operand case uses the right bias. -/
theorem blocked_const {m : Nat} {c : Circuit} (hwf : WFFrom 0 c) (g : Nat)
    (hg : g < c.length) (a b' cc : Bool)
    (hfn : (c.get ⟨g, hg⟩).fn = GateFn.andLike a b' cc)
    (hop : ((c.get ⟨g, hg⟩).lhs = Wire.inp m ∧ True) ∨ (c.get ⟨g, hg⟩).rhs = Wire.inp m)
    (bb : Bool) (hbb : ((c.get ⟨g, hg⟩).lhs = Wire.inp m ∧ bb = a) ∨
      ((c.get ⟨g, hg⟩).rhs = Wire.inp m ∧ bb = b')) :
    ∀ x, (runCircuitAux x [] (fixInput m bb c)).getD g false = cc := by
  have _ := hop
  intro x
  have hwf1 := WFFrom_fixInput 0 m bb c hwf
  have hg1 : g < (fixInput m bb c).length := by rw [fixInput_length]; exact hg
  have hget : (fixInput m bb c).get ⟨g, hg1⟩ = fixInputGate m bb (c.get ⟨g, hg⟩) := by
    simp [fixInput, List.getElem_map]
  rw [runCircuitAux_getD_self x _ hwf1 g hg1, hget]
  show evalGate (c.get ⟨g, hg⟩).fn
    (getWire x _ (fixInputWire m bb (c.get ⟨g, hg⟩).lhs))
    (getWire x _ (fixInputWire m bb (c.get ⟨g, hg⟩).rhs)) = cc
  rw [hfn]
  rcases hbb with ⟨hl, rfl⟩ | ⟨hr, rfl⟩
  · rw [hl]
    simp only [fixInputWire, getWire, evalGate]
    cases bb <;> simp
  · rw [hr]
    simp only [fixInputWire, getWire, evalGate]
    cases bb <;> simp

/-- **A blocked AND reader** with enough readers of its own is a witness. -/
theorem blocked_witness {r m : Nat} {c : Circuit} (hm : 3 ≤ m) (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (m + 1) x) (g : Nat) (hg : g < c.length)
    (a b' cc : Bool) (hfn : (c.get ⟨g, hg⟩).fn = GateFn.andLike a b' cc) (bb : Bool)
    (hbb : ((c.get ⟨g, hg⟩).lhs = Wire.inp m ∧ bb = a) ∨
      ((c.get ⟨g, hg⟩).rhs = Wire.inp m ∧ bb = b'))
    (hdeg : fixThr (m + 1) r bb ≤ 1 + gateOutDeg c g) : MenuWitness (m + 1) r c := by
  have hwf1 := WFFrom_fixInput 0 m bb c hwf
  have hg1 : g < (fixInput m bb c).length := by rw [fixInput_length]; exact hg
  have hconst := blocked_const hwf g hg a b' cc hfn
    (by rcases hbb with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl ⟨h, trivial⟩; exact Or.inr h) bb hbb
  have hread : gateReaders (fixInput m bb c) g = gateReaders c g :=
    gateReaders_map c g _ (fun gd => refsGateB_fixInputGate m bb gd g)
  refine fix_degen_witness hm hwf hcomp bb (g :: gateReaders (fixInput m bb c) g)
    (cone_nodup hwf1 g) (fun q hq => ?_) ?_
  · obtain ⟨hql, hdg⟩ := cone_degen hwf1 g hg1 cc hconst q hq
    exact ⟨by rwa [fixInput_length] at hql, hdg⟩
  · rw [List.length_cons, hread, gateReaders_length]
    omega

/-- A blocked AND reader cannot be the output: the restriction would be
    constant. -/
theorem blocked_output_false {r m : Nat} {c : Circuit} (hm : 2 ≤ m) (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (m + 1) x) (g : Nat) (hg : g < c.length)
    (hlast : g + 1 = c.length)
    (a b' cc : Bool) (hfn : (c.get ⟨g, hg⟩).fn = GateFn.andLike a b' cc) (bb : Bool)
    (hbb : ((c.get ⟨g, hg⟩).lhs = Wire.inp m ∧ bb = a) ∨
      ((c.get ⟨g, hg⟩).rhs = Wire.inp m ∧ bb = b')) : False := by
  have hconst := blocked_const hwf g hg a b' cc hfn
    (by rcases hbb with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl ⟨h, trivial⟩; exact Or.inr h) bb hbb
  obtain ⟨x, hx⟩ := MOD3_not_const (r + 2 * bn bb) m hm cc
  apply hx
  rw [← MOD_fixLast, ← hcomp, ← circuitOutput_fixInput]
  unfold circuitOutput
  have hne : runCircuitAux x [] (fixInput m bb c) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [runCircuitAux_length, fixInput_length, List.length_nil] at this
    omega
  rw [getLastD_eq_getD_last _ _ hne, runCircuitAux_length, fixInput_length]
  rw [show c.length - 1 = g by omega]
  exact hconst x

theorem refsGateB_relabelGate (σ : Nat → Nat) (gd : GateDef) (g : Nat) :
    refsGateB (relabelGate σ gd) g = refsGateB gd g := by
  have hw : ∀ w : Wire, (relabelWire σ w == Wire.gate g) = (w == Wire.gate g) := by
    intro w; cases w <;> rfl
  simp only [refsGateB, relabelGate, hw]

theorem refsGateB_negGate (k : Nat) (gd : GateDef) (g : Nat) :
    refsGateB (negGate k gd) g = refsGateB gd g := rfl

/-- **Merge.** A gate reading inputs `k` and `k + 1` whose table collapses on
    the diagonal (`xorLike`, or `andLike` with different biases), with at
    least two readers, is a witness: under `x_{k+1} := x_k` it and its readers
    degenerate. -/
theorem merge_witness {r k : Nat} {c : Circuit} (hk : 2 ≤ k) (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (k + 2) x) (g : Nat) (hg : g < c.length)
    (hops : ((c.get ⟨g, hg⟩).lhs = Wire.inp k ∧ (c.get ⟨g, hg⟩).rhs = Wire.inp (k + 1)) ∨
      ((c.get ⟨g, hg⟩).lhs = Wire.inp (k + 1) ∧ (c.get ⟨g, hg⟩).rhs = Wire.inp k))
    (bv : Bool) (hcol : ∀ v, evalGate (c.get ⟨g, hg⟩).fn v v = bv)
    (hdeg : 2 ≤ gateOutDeg c g) : MenuWitness (k + 2) r c := by
  let c2 := mergeLast (k + 1) c
  have hwf2 : WFFrom 0 c2 := WFFrom_mergeLast _ c hwf
  have hg2 : g < c2.length := by simp [c2]; exact hg
  have hcomp2 : ∀ x, circuitOutput c2 x = MOD 3 (r + 1) (k + 1) x := by
    intro x
    rw [circuitOutput_mergeLast, hcomp, MOD_mergeLast]
  have hget : c2.get ⟨g, hg2⟩ =
      negGate k (relabelGate (mergeMap (k + 1)) (c.get ⟨g, hg⟩)) := by
    simp [c2, mergeLast, negateInput, relabel, List.getElem_map]
  have hσk : mergeMap (k + 1) k = k := by simp [mergeMap]
  have hσk1 : mergeMap (k + 1) (k + 1) = k := by simp [mergeMap]
  have hconst : ∀ x, (runCircuitAux x [] c2).getD g false = bv := by
    intro x
    rw [runCircuitAux_getD_self x _ hwf2 g hg2, hget]
    rcases hops with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
    · simp only [negGate, relabelGate, hl, hr, relabelWire, hσk, hσk1, negBit,
        decide_true, KnuthMenu.evalGate_negFn, getWire]
      exact hcol _
  have hread : gateReaders c2 g = gateReaders c g := by
    simp only [c2, mergeLast, negateInput, relabel, List.map_map]
    exact gateReaders_map c g _ (fun gd => by
      simp only [Function.comp, refsGateB_negGate, refsGateB_relabelGate])
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ :=
    CircuitShortenMany.shorten_many (MOD3_not_const _ (k + 1) (by omega))
      (MOD3_not_proj _ (k + 1) (by omega)) c2.length c2 (g :: gateReaders c2 g) hwf2 hcomp2
      (cone_nodup hwf2 g) (fun q hq => by
        obtain ⟨hql, hdg⟩ := cone_degen hwf2 g hg2 bv hconst q hq
        exact ⟨hql, hql, hdg⟩)
  rw [List.length_cons, hread, gateReaders_length] at hdlen
  have hlen2 : c2.length = c.length := by simp [c2]
  exact menu_merge hk hcomp d hdwf (fun x => by rw [hdcomp, hcomp2]) (by omega)

theorem witness_of_swap {n r i m : Nat} {c : Circuit}
    (h : MenuWitness n r (relabel (swapIdx i m) c)) : MenuWitness n r c := by
  obtain ⟨m', r', d, h1, h2, h3, h4, h5⟩ := h
  exact ⟨m', r', d, h1, h2, h3, h4, by rw [relabel_length] at h5; exact h5⟩

theorem swapIdx_eq_right (i m j : Nat) : swapIdx i m j = m ↔ j = i := by
  unfold swapIdx
  by_cases h1 : j = i
  · simp [h1]
  · by_cases h2 : j = m
    · simp [h2]
      omega
    · simp [h1, h2]

theorem inpOutDeg_swap (i m : Nat) (c : Circuit) :
    inpOutDeg (relabel (swapIdx i m) c) m = inpOutDeg c i := by
  unfold inpOutDeg
  rw [relabel_length]
  congr 1
  apply List.filter_congr
  intro q hq
  have hql : q < c.length := List.mem_range.1 hq
  rw [L4ActualGraphCounts.getD_eq_get_of_lt (relabel (swapIdx i m) c) q (by simpa using hql),
    L4ActualGraphCounts.getD_eq_get_of_lt c q hql]
  have hget : (relabel (swapIdx i m) c).get ⟨q, by simpa using hql⟩ =
      relabelGate (swapIdx i m) (c.get ⟨q, hql⟩) := by
    simp only [relabel, List.get_eq_getElem, List.getElem_map]
  rw [hget]
  have hw : ∀ w : Wire, (relabelWire (swapIdx i m) w == Wire.inp m) = (w == Wire.inp i) := by
    intro w
    cases w with
    | inp j =>
        simp only [relabelWire]
        by_cases h : j = i
        · simp [h, (swapIdx_eq_right i m i).2 rfl]
        · have : swapIdx i m j ≠ m := fun he => h ((swapIdx_eq_right i m j).1 he)
          rw [Bool.eq_iff_iff]
          simp [beq_iff_eq, h, this]
    | gate q => rfl
    | const b => rfl
  simp only [refsInpB, relabelGate, hw]

theorem MOD3_profile (r n : Nat) (hn : 2 ≤ n) : GraphTargetProfile n (MOD 3 r n) :=
  { not_const := MOD3_not_const r n hn
    not_proj := MOD3_not_proj r n hn
    essential := fun i hi => MOD3_essential r n i hn hi
    ignores_above := by
      intro i hi x b
      unfold MOD
      rw [popcountBelow_upd_ge n i hi b x] }

/-- **`δ = 1`.** Unless the menu fires, input `m` is read by exactly one gate,
    and that gate is XOR-like. -/
theorem delta_one_structure {r m : Nat} {c : Circuit} (hm : 3 ≤ m)
    (hmin : LengthMinimalFor (MOD 3 r (m + 1)) c) (hδ : (m + 1 + r) % 3 = 0)
    (hno : ¬ MenuWitness (m + 1) r c) :
    inpOutDeg c m = 1 ∧
      ∀ (q : Nat) (hq : q < c.length),
        ((c.get ⟨q, hq⟩).lhs = Wire.inp m ∨ (c.get ⟨q, hq⟩).rhs = Wire.inp m) →
        ∃ a, (c.get ⟨q, hq⟩).fn = GateFn.xorLike a := by
  have hwf := hmin.wf
  have hcomp := hmin.computes
  have prof := MOD3_profile r (m + 1) (by omega)
  refine ⟨?_, ?_⟩
  · have hlive := inputs_live_of_lengthMinimal hmin prof m (by omega)
    have hle : inpOutDeg c m ≤ 1 := by
      apply Classical.byContradiction
      intro h
      exact hno (delta_one_outdeg_witness hm hwf hcomp hδ (by omega))
    omega
  · intro q hq href
    cases hfn : (c.get ⟨q, hq⟩).fn with
    | xorLike a => exact ⟨a, rfl⟩
    | andLike a b' cc =>
        exfalso
        have hbb : ((c.get ⟨q, hq⟩).lhs = Wire.inp m ∧
              (if (c.get ⟨q, hq⟩).lhs = Wire.inp m then a else b') = a) ∨
            ((c.get ⟨q, hq⟩).rhs = Wire.inp m ∧
              (if (c.get ⟨q, hq⟩).lhs = Wire.inp m then a else b') = b') := by
          by_cases hl : (c.get ⟨q, hq⟩).lhs = Wire.inp m
          · exact Or.inl ⟨hl, by rw [ite_eq_left hl]⟩
          · exact Or.inr ⟨href.resolve_left hl, by rw [ite_eq_right hl]⟩
        by_cases hlast : q + 1 = c.length
        · exact blocked_output_false (by omega) hwf hcomp q hq hlast a b' cc hfn _ hbb
        · have hlive := gates_live_of_lengthMinimal hmin q (by omega)
          exact hno (blocked_witness hm hwf hcomp q hq a b' cc hfn _ hbb
            (by rw [fixThr_delta_one _ _ _ hδ]; omega))

/-- **`δ = 0`.** Unless the menu fires, input `m` is read by at most two gates. -/
theorem delta_zero_outdeg_le_two {r m : Nat} {c : Circuit} (hm : 3 ≤ m) (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (m + 1) x) (hδ : (m + 1 + r) % 3 ≠ 0)
    (hno : ¬ MenuWitness (m + 1) r c) : inpOutDeg c m ≤ 2 := by
  apply Classical.byContradiction
  intro h
  exact hno (delta_zero_outdeg_witness hm hwf hcomp hδ (by omega))

/-- Unless the menu fires, an XOR of the last two inputs has at most one reader. -/
theorem xor_pair_private {r k : Nat} {c : Circuit} (hk : 2 ≤ k) (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r (k + 2) x) (hno : ¬ MenuWitness (k + 2) r c)
    (g : Nat) (hg : g < c.length) (a : Bool) (hfn : (c.get ⟨g, hg⟩).fn = GateFn.xorLike a)
    (hops : ((c.get ⟨g, hg⟩).lhs = Wire.inp k ∧ (c.get ⟨g, hg⟩).rhs = Wire.inp (k + 1)) ∨
      ((c.get ⟨g, hg⟩).lhs = Wire.inp (k + 1) ∧ (c.get ⟨g, hg⟩).rhs = Wire.inp k)) :
    gateOutDeg c g ≤ 1 := by
  apply Classical.byContradiction
  intro h
  exact hno (merge_witness hk hwf hcomp g hg hops a
    (fun v => by rw [hfn]; cases a <;> cases v <;> rfl) (by omega))

end KnuthMenuLemmas
