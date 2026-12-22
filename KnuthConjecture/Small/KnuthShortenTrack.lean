import KnuthConjecture.Small.KnuthShift

set_option autoImplicit false
namespace KnuthShortenTrack
open KnuthShift L4R3OutputBypass L4R4TwoInputBranchingXor

def isAndFn : GateFn → Bool
  | .xorLike _ => false
  | .andLike _ _ _ => true

/-- `g'` has the kind of `g` and preserves its primary-input arguments. -/
def Survives (g g' : GateDef) : Prop :=
  isAndFn g'.fn = isAndFn g.fn ∧ (∀ i, g.lhs = .inp i → g'.lhs = .inp i) ∧
    (∀ i, g.rhs = .inp i → g'.rhs = .inp i)

theorem Survives.refl (g : GateDef) : Survives g g :=
  ⟨rfl, fun _ h => h, fun _ h => h⟩

theorem Survives.trans {g g' g'' : GateDef} (h1 : Survives g g') (h2 : Survives g' g'') :
    Survives g g'' :=
  ⟨h2.1.trans h1.1, fun i h => h2.2.1 i (h1.2.1 i h), fun i h => h2.2.2 i (h1.2.2 i h)⟩

theorem survives_shift (p : Nat) (g : GateDef) : Survives g (shiftGate p g) := by
  refine ⟨rfl, fun i h => ?_, fun i h => ?_⟩
  · show shiftDownWire p g.lhs = _; rw [h]; rfl
  · show shiftDownWire p g.rhs = _; rw [h]; rfl

theorem survives_subst (p : Nat) (b : Bool) (g : GateDef) : Survives g (substGate p b g) := by
  refine ⟨rfl, fun i h => ?_, fun i h => ?_⟩
  · show substWire p b g.lhs = _; rw [h]; rfl
  · show substWire p b g.rhs = _; rw [h]; rfl

theorem isAndFn_absorbFirst (s : Bool) (fn : GateFn) : isAndFn (absorbXorFirst s fn) = isAndFn fn := by
  cases fn <;> rfl

theorem isAndFn_absorbSecond (s : Bool) (fn : GateFn) :
    isAndFn (absorbXorSecond s fn) = isAndFn fn := by
  cases fn <;> rfl

theorem survives_rewire (p : Nat) (z : Wire) (s : Bool) (g : GateDef) :
    Survives g (rewireGate p z s g) := by
  refine ⟨?_, fun i h => ?_, fun i h => ?_⟩
  · unfold rewireGate
    by_cases hl : g.lhs = Wire.gate p <;> by_cases hr : g.rhs = Wire.gate p <;>
      simp [hl, hr, isAndFn_absorbFirst, isAndFn_absorbSecond]
  · show rewireWire p z g.lhs = _; rw [h]; rfl
  · show rewireWire p z g.rhs = _; rw [h]; rfl

theorem survives_flip (g : GateDef) : Survives g (flipGateDef g) := by
  refine ⟨?_, fun _ h => h, fun _ h => h⟩
  show isAndFn (flipGateFn g.fn) = _
  cases g.fn <;> rfl

def kindB (b : Bool) (g : GateDef) : Bool := isAndFn g.fn == b

/-- Number of positions of kind `b` (`true`: AND, `false`: XOR). -/
def kcount (b : Bool) (c : Circuit) : Nat :=
  ((List.range c.length).filter (fun q => kindB b (c.getD q GATE_DEFAULT))).length

/-- Number of listed positions of kind `b`. -/
def kin (b : Bool) (c : Circuit) (S : List Nat) : Nat :=
  (S.filter (fun q => kindB b (c.getD q GATE_DEFAULT))).length

theorem kcount_true (c : Circuit) : kcount true c = Acount c := by
  unfold kcount Acount
  rw [range_filter_getD_length (kindB true) GATE_DEFAULT c]
  apply congrArg List.length
  apply List.filter_congr
  intro gd _
  unfold kindB
  cases gd.fn <;> rfl

theorem kcount_false (c : Circuit) : kcount false c = Xcount c := by
  unfold kcount Xcount
  rw [range_filter_getD_length (kindB false) GATE_DEFAULT c]
  apply congrArg List.length
  apply List.filter_congr
  intro gd _
  unfold kindB
  cases gd.fn <;> rfl

theorem mu_eq (c : Circuit) : mu c = 3 * Xcount c + 2 * Acount c := by
  induction c with
  | nil => rfl
  | cons gd rest ih =>
      have hm : mu (gd :: rest) = weight gd.fn + mu rest := by
        simp [mu, List.map_cons, List.sum_cons]
      rw [hm, ih]
      unfold Xcount Acount
      cases hfn : gd.fn <;> simp [hfn, weight] <;> omega

theorem filter_length_add (l : List Nat) (p : Nat → Bool) :
    (l.filter p).length + (l.filter (fun q => !p q)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases hp : p a <;> simp [hp] <;> omega

theorem filter_split_length (P p : Nat → Bool) : ∀ S : List Nat,
    (S.filter P).length =
      (S.filter (fun a => P a && p a)).length + (S.filter (fun a => P a && !p a)).length
  | [] => rfl
  | a :: S => by
      have ih := filter_split_length P p S
      cases hp : p a <;> cases hP : P a <;> simp [hp, hP] <;> omega

theorem kin_add (c : Circuit) (S : List Nat) : kin true c S + kin false c S = S.length := by
  have h := filter_length_add S (fun q => kindB true (c.getD q GATE_DEFAULT))
  have he : kin false c S = (S.filter (fun q => !kindB true (c.getD q GATE_DEFAULT))).length := by
    unfold kin
    apply congrArg List.length
    apply List.filter_congr
    intro q _
    unfold kindB
    cases isAndFn (c.getD q GATE_DEFAULT).fn <;> rfl
  rw [he]
  exact h

theorem kin_split (b : Bool) (c : Circuit) (p : Nat → Bool) (S : List Nat) :
    kin b c S = kin b c (S.filter p) + kin b c (S.filter (fun q => !p q)) := by
  unfold kin
  rw [List.filter_filter, List.filter_filter]
  exact filter_split_length _ p S

theorem filter_cons_true (P : Nat → Bool) {a : Nat} (l : List Nat) (h : P a = true) :
    (a :: l).filter P = a :: l.filter P := by
  simp [h]

theorem filter_cons_false (P : Nat → Bool) {a : Nat} (l : List Nat) (h : P a = false) :
    (a :: l).filter P = l.filter P := by
  simp [h]

theorem kin_single (b : Bool) (c : Circuit) (p : Nat) :
    kin b c [p] = if kindB b (c.getD p GATE_DEFAULT) then 1 else 0 := by
  unfold kin
  cases hP : kindB b (c.getD p GATE_DEFAULT)
  · rw [filter_cons_false (fun q => kindB b (c.getD q GATE_DEFAULT)) _ hP]
    rfl
  · rw [filter_cons_true (fun q => kindB b (c.getD q GATE_DEFAULT)) _ hP]
    rfl

theorem kin_erase (b : Bool) (c : Circuit) {S : List Nat} {p : Nat} (hp : p ∈ S) :
    kin b c S = kin b c (S.erase p) + kin b c [p] := by
  have h := ((List.perm_cons_erase hp).filter
    (fun q => kindB b (c.getD q GATE_DEFAULT))).length_eq
  rw [kin_single]
  unfold kin
  rw [h]
  cases hP : kindB b (c.getD p GATE_DEFAULT)
  · rw [filter_cons_false (fun q => kindB b (c.getD q GATE_DEFAULT)) _ hP]
    rfl
  · rw [filter_cons_true (fun q => kindB b (c.getD q GATE_DEFAULT)) _ hP]
    rfl

theorem kin_congr {c c' : Circuit} {S : List Nat} (b : Bool)
    (h : ∀ q ∈ S, isAndFn (c'.getD q GATE_DEFAULT).fn = isAndFn (c.getD q GATE_DEFAULT).fn) :
    kin b c' S = kin b c S := by
  unfold kin
  apply congrArg List.length
  apply List.filter_congr
  intro q hq
  unfold kindB
  rw [h q hq]

/-- Deleting one position lowers the count of its kind by one. -/
theorem kcount_elim {c c' : Circuit} {p : Nat} (hp : p < c.length)
    (hlen : c'.length + 1 = c.length) (hmu : mu c' + weight (c.get ⟨p, hp⟩).fn = mu c)
    (b : Bool) : kcount b c' + kin b c [p] = kcount b c := by
  have h1 := Xcount_Acount_length c
  have h2 := Xcount_Acount_length c'
  rw [mu_eq, mu_eq, ← L4ActualGraphCounts.getD_eq_get_of_lt c p hp] at hmu
  rw [kin_single]
  unfold kindB
  cases hfn : (c.getD p GATE_DEFAULT).fn <;> rw [hfn] at hmu <;> simp only [weight] at hmu <;>
    cases b
  · rw [kcount_false, kcount_false]
    show Xcount c' + 1 = Xcount c
    omega
  · rw [kcount_true, kcount_true]
    show Acount c' + 0 = Acount c
    omega
  · rw [kcount_false, kcount_false]
    show Xcount c' + 0 = Xcount c
    omega
  · rw [kcount_true, kcount_true]
    show Acount c' + 1 = Acount c
    omega

theorem getD_map_gate (f : GateDef → GateDef) (c : Circuit) {q : Nat} (hq : q < c.length) :
    (c.map f).getD q GATE_DEFAULT = f (c.getD q GATE_DEFAULT) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hq]
  rfl

theorem elim_tracked {F : (Nat → Bool) → Bool} {c : Circuit} (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = F x) {p : Nat} (hp : p < c.length)
    (hint : p + 1 < c.length) (hdeg : DegenAllX c p) :
    ∃ c' : Circuit, WFFrom 0 c' ∧ (∀ x, circuitOutput c' x = F x) ∧ c'.length + 1 = c.length ∧
      (∀ q, q < p → DegenAllX c q → DegenAllX c' q) ∧
      (∀ q, q < p → c'.getD q GATE_DEFAULT = c.getD q GATE_DEFAULT) ∧
      (∀ q, p < q → q < c.length → Survives (c.getD q GATE_DEFAULT) (c'.getD (q - 1) GATE_DEFAULT)) ∧
      mu c' + weight (c.get ⟨p, hp⟩).fn = mu c := by
  -- The two explicit constructions share every property except the rewrite map.
  have common : ∀ (c' : Circuit) (T : GateDef → GateDef),
      WFFrom 0 c' → (∀ x, runCircuitAux x [] c' = removeAt p (runCircuitAux x [] c)) →
      c'.length = c.length - 1 →
      (∀ q (hqp : q < p) (hq : q < c.length) (hq' : q < c'.length),
        c'.get ⟨q, hq'⟩ = c.get ⟨q, hq⟩) →
      (∀ q, p < q → q < c.length → c'.getD (q - 1) GATE_DEFAULT = shiftGate p (T (c.getD q GATE_DEFAULT))) →
      (∀ g, Survives g (T g)) →
      mu c' + weight (c.get ⟨p, hp⟩).fn = mu c →
      ∃ c' : Circuit, WFFrom 0 c' ∧ (∀ x, circuitOutput c' x = F x) ∧ c'.length + 1 = c.length ∧
        (∀ q, q < p → DegenAllX c q → DegenAllX c' q) ∧
        (∀ q, q < p → c'.getD q GATE_DEFAULT = c.getD q GATE_DEFAULT) ∧
        (∀ q, p < q → q < c.length →
          Survives (c.getD q GATE_DEFAULT) (c'.getD (q - 1) GATE_DEFAULT)) ∧
        mu c' + weight (c.get ⟨p, hp⟩).fn = mu c := by
    intro c' T hwf' hrun hlen hbelow habove hT hmu
    refine ⟨c', hwf', ?_, by omega, ?_, ?_, ?_, hmu⟩
    · intro x
      unfold circuitOutput
      rw [hrun x, removeAt_getLastD_eq_of_ne_last (runCircuitAux x [] c) false p
        (by rw [runCircuitAux_length]; exact hint)]
      exact hcomp x
    · intro q hq hdq
      exact DegenAllX_transport c c' p q hq hrun hdq
    · intro q hq
      have hq' : q < c'.length := by omega
      rw [L4ActualGraphCounts.getD_eq_get_of_lt c' q hq',
        L4ActualGraphCounts.getD_eq_get_of_lt c q (by omega)]
      exact hbelow q hq (by omega) hq'
    · intro q hpq hq
      rw [habove q hpq hq]
      exact (hT _).trans (survives_shift p _)
  rcases hdeg with ⟨b, hb⟩ | ⟨z, s, hz, hzne, hval⟩
  · refine common (substAndDeleteGate p b c) (substGate p b)
      (WFFrom_substAndDeleteGate p b c hp hwf)
      (fun x => substAndDeleteGate_correct p b x c hwf hp (hb x)) ?_
      (fun q hqp hq hq' => get_lt_substAndDeleteGate p q b c hwf hqp hq hq') ?_
      (survives_subst p b) (mu_substAndDeleteGate p b c hp)
    · have := removeAt_length p (substCircuit p b c) (by simp; exact hp)
      simpa [substAndDeleteGate, deleteGate] using this
    · intro q hpq hq
      unfold substAndDeleteGate
      rw [L4Parity.deleteGate_getD_after (substCircuit p b c) (by simp; exact hp)
        (by simp; exact hq) hpq]
      unfold substCircuit
      rw [getD_map_gate _ c hq]
  · refine common (rewireAndDeleteGate p z s c) (rewireGate p z s)
      (WFFrom_rewireAndDeleteGate p z s c hp hwf hz hzne)
      (fun x => rewireAndDeleteGate_correct p z s x c hwf hp hz hzne (hval x)) ?_
      (fun q hqp hq hq' => get_lt_rewireAndDeleteGate p q z s c hwf hz hqp hq hq') ?_
      (survives_rewire p z s) (mu_rewireAndDeleteGate p z s c hp)
    · have := removeAt_length p (rewireCircuit p z s c) (by simp; exact hp)
      simpa [rewireAndDeleteGate, deleteGate] using this
    · intro q hpq hq
      unfold rewireAndDeleteGate
      rw [L4Parity.deleteGate_getD_after (rewireCircuit p z s c) (by simp; exact hp)
        (by simp; exact hq) hpq]
      unfold rewireCircuit
      rw [getD_map_gate _ c hq]

theorem survives_flipLast : ∀ (l : Circuit) (q : Nat),
    Survives (l.getD q GATE_DEFAULT) ((flipLastGate l).getD q GATE_DEFAULT)
  | [], _ => Survives.refl _
  | [gd], 0 => survives_flip gd
  | [_], _ + 1 => Survives.refl _
  | gd :: _ :: _, 0 => Survives.refl gd
  | _ :: g2 :: rest, q + 1 => survives_flipLast (g2 :: rest) q

theorem survives_trunc (c : Circuit) {k : Nat} (s : Bool) {q : Nat} (hq : q ≤ k) :
    Survives (c.getD q GATE_DEFAULT) ((truncBiasGate c k s).getD q GATE_DEFAULT) := by
  have htake : (prefixThrough c k).getD q GATE_DEFAULT = c.getD q GATE_DEFAULT := by
    unfold prefixThrough
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
    simp [show q < k + 1 by omega]
  cases s
  · show Survives _ ((prefixThrough c k).getD q GATE_DEFAULT)
    rw [htake]
    exact Survives.refl _
  · show Survives _ ((flipLastGate (prefixThrough c k)).getD q GATE_DEFAULT)
    rw [← htake]
    exact survives_flipLast _ q

/-- The kept prefix and the discarded listed positions together fit into
the kind count of `c`. -/
theorem kcount_trunc (b : Bool) {c : Circuit} {k : Nat} (hk : k < c.length) (s : Bool)
    (H : List Nat) (hnd : H.Nodup) (hH : ∀ q ∈ H, k < q ∧ q < c.length) :
    kcount b (truncBiasGate c k s) + kin b c H ≤ kcount b c := by
  have hT : kcount b (truncBiasGate c k s) =
      ((List.range (k + 1)).filter (fun q => kindB b (c.getD q GATE_DEFAULT))).length := by
    unfold kcount
    rw [truncBiasGate_length c hk s]
    apply congrArg List.length
    apply List.filter_congr
    intro q hq
    have hqk : q ≤ k := by
      have := List.mem_range.1 hq
      omega
    unfold kindB
    rw [(survives_trunc c s hqk).1]
  rw [hT]
  unfold kin kcount
  rw [← List.length_append]
  apply L4R9ListCore.nodup_subset_length_le
  · apply List.nodup_append.mpr
    refine ⟨List.nodup_range.filter _, hnd.filter _, ?_⟩
    intro a ha a' ha' heq
    have h1 := List.mem_range.1 (List.mem_filter.1 ha).1
    have h2 := (hH a' (List.mem_filter.1 ha').1).1
    omega
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
      have := List.mem_range.1 h1
      exact List.mem_filter.2 ⟨List.mem_range.2 (by omega), h2⟩
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
      exact List.mem_filter.2 ⟨List.mem_range.2 (hH a h1).2, h2⟩

/-- What the tracked shortening of `c` along `S` returns. -/
def Tracked (F : (Nat → Bool) → Bool) (c : Circuit) (S : List Nat) (d : Circuit) : Prop :=
  WFFrom 0 d ∧ (∀ x, circuitOutput d x = F x) ∧ d.length + S.length ≤ c.length ∧
    (∀ b, kcount b d + kin b c S ≤ kcount b c) ∧
    ∀ q, q < c.length → q ∉ S →
      (∃ q', q' < d.length ∧ Survives (c.getD q GATE_DEFAULT) (d.getD q' GATE_DEFAULT)) ∨
        d.length + S.length < c.length

/-- **Removing any set of degenerate positions, tracked.** -/
theorem shorten_tracked
    {F : (Nat → Bool) → Bool}
    (hnc : ∀ b : Bool, ∃ x : Nat → Bool, F x ≠ b)
    (hnp : ∀ (i : Nat) (s : Bool), ∃ x : Nat → Bool, F x ≠ xor (x i) s) :
    ∀ (B : Nat) (c : Circuit) (S : List Nat),
      WFFrom 0 c → (∀ x, circuitOutput c x = F x) → S.Nodup →
      (∀ q ∈ S, q < B ∧ q < c.length ∧ DegenAllX c q) →
      ∃ d, Tracked F c S d := by
  intro B
  induction B with
  | zero =>
      intro c S hwf hcomp _ hS
      cases S with
      | nil =>
          exact ⟨c, hwf, hcomp, by simp, fun b => by simp [kin],
            fun q hq _ => Or.inl ⟨q, hq, Survives.refl _⟩⟩
      | cons a t =>
          have := (hS a List.mem_cons_self).1
          omega
  | succ B ih =>
      intro c S hwf hcomp hnd hS
      by_cases hB : B ∈ S
      · obtain ⟨_, hBc, hdeg⟩ := hS B hB
        have hlenE := List.length_erase_of_mem hB
        have hpos : 0 < S.length := List.length_pos_of_mem hB
        have hlowE : ∀ q ∈ S.erase B, q < B := by
          intro q hq
          have hq' := (List.Nodup.mem_erase_iff hnd).1 hq
          have := (hS q hq'.2).1
          omega
        by_cases hint : B + 1 < c.length
        · obtain ⟨c', hwf', hcomp', hlen', htr, hbelow, habove, hmu⟩ :=
            elim_tracked hwf hcomp hBc hint hdeg
          obtain ⟨d, hwfD, hcompD, hlenD, hcntD, hsurvD⟩ :=
            ih c' (S.erase B) hwf' hcomp' (List.Nodup.erase _ hnd) (by
              intro q hq
              have hq' := (List.Nodup.mem_erase_iff hnd).1 hq
              obtain ⟨_, _, hqdeg⟩ := hS q hq'.2
              have hlt := hlowE q hq
              exact ⟨hlt, by omega, htr q hlt hqdeg⟩)
          refine ⟨d, hwfD, hcompD, by omega, fun b => ?_, fun q hq hqS => ?_⟩
          · have h1 := kcount_elim hBc hlen' hmu b
            have h2 := kin_erase b c hB
            have h3 : kin b c' (S.erase B) = kin b c (S.erase B) :=
              kin_congr b (fun q hq => by rw [hbelow q (hlowE q hq)])
            have h4 := hcntD b
            omega
          · have hqB : q ≠ B := fun h => hqS (h ▸ hB)
            rcases Nat.lt_or_gt_of_ne hqB with hlt | hgt
            · have hqE : q ∉ S.erase B := fun h => hqS (List.mem_of_mem_erase h)
              rcases hsurvD q (by omega) hqE with ⟨q', hq', hsv⟩ | hstrict
              · rw [hbelow q hlt] at hsv
                exact Or.inl ⟨q', hq', hsv⟩
              · exact Or.inr (by omega)
            · have hqE : q - 1 ∉ S.erase B := fun h => by
                have := hlowE _ h
                omega
              rcases hsurvD (q - 1) (by omega) hqE with ⟨q', hq', hsv⟩ | hstrict
              · exact Or.inl ⟨q', hq', (habove q hgt hq).trans hsv⟩
              · exact Or.inr (by omega)
        · have hlast : B + 1 = c.length := by omega
          obtain ⟨k, s, hkB, hcompT⟩ := last_degenerate_bypass hnc hnp hcomp hlast hdeg
          have hkC : k < c.length := by omega
          have hlenT : (truncBiasGate c k s).length = k + 1 := truncBiasGate_length c hkC s
          have hwfT := WFFrom_truncBiasGate c hwf k s
          let p : Nat → Bool := fun q => decide (q ≤ k)
          obtain ⟨d, hwfD, hcompD, hlenD, hcntD, hsurvD⟩ :=
            ih (truncBiasGate c k s) (S.filter p) hwfT hcompT
              (List.Nodup.sublist List.filter_sublist hnd) (by
                intro q hq
                obtain ⟨hqS, hqp⟩ := List.mem_filter.1 hq
                have hqk : q ≤ k := of_decide_eq_true hqp
                obtain ⟨_, _, hqdeg⟩ := hS q hqS
                exact ⟨by omega, by omega, degen_truncBiasGate_le s hkC hqk hqdeg⟩)
          have hhighB : ∀ q ∈ S.filter (fun q => !p q), k < q ∧ q ≤ B := by
            intro q hq
            obtain ⟨hqS, hqp⟩ := List.mem_filter.1 hq
            have hqk : ¬ q ≤ k := by
              intro h
              simp [p, h] at hqp
            have := (hS q hqS).1
            omega
          have hhigh := CircuitShortenMany.nodup_length_le_of_bounds B k
            (S.filter (fun q => !p q)) (List.Nodup.sublist List.filter_sublist hnd) hhighB
          have hsplit := filter_length_add S p
          refine ⟨d, hwfD, hcompD, by omega, fun b => ?_, fun q hq hqS => ?_⟩
          · have h1 := hcntD b
            have h2 := kin_split b c p S
            have h3 : kin b (truncBiasGate c k s) (S.filter p) = kin b c (S.filter p) :=
              kin_congr b (fun q hq =>
                (survives_trunc c s (of_decide_eq_true (List.mem_filter.1 hq).2)).1)
            have h4 := kcount_trunc b hkC s (S.filter (fun q => !p q))
              (List.Nodup.sublist List.filter_sublist hnd) (by
                intro q hq
                have := hhighB q hq
                exact ⟨this.1, by omega⟩)
            omega
          · by_cases hqk : q ≤ k
            · have hqL : q ∉ S.filter p := fun h => hqS (List.mem_filter.1 h).1
              rcases hsurvD q (by omega) hqL with ⟨q', hq', hsv⟩ | hstrict
              · exact Or.inl ⟨q', hq', (survives_trunc c s hqk).trans hsv⟩
              · exact Or.inr (by omega)
            · right
              have hqH : q ∉ S.filter (fun q => !p q) := fun h => hqS (List.mem_filter.1 h).1
              have hmore := CircuitShortenMany.nodup_length_le_of_bounds B k
                (q :: S.filter (fun q => !p q))
                (List.nodup_cons.mpr ⟨hqH, List.Nodup.sublist List.filter_sublist hnd⟩) (by
                  intro a ha
                  rcases List.mem_cons.1 ha with rfl | ha
                  · omega
                  · exact hhighB a ha)
              simp only [List.length_cons] at hmore
              omega
      · exact ih c S hwf hcomp hnd (by
          intro q hq
          obtain ⟨hqB, hqc, hqdeg⟩ := hS q hq
          have hne : q ≠ B := fun h => hB (h ▸ hq)
          exact ⟨by omega, hqc, hqdeg⟩)

/-- **Tracked shortening, in `Acount`/`Xcount`.** When nothing beyond `S`
is lost, the counts are exact and every gate outside `S` survives. -/
theorem shorten_tracked_AX
    {F : (Nat → Bool) → Bool}
    (hnc : ∀ b : Bool, ∃ x : Nat → Bool, F x ≠ b)
    (hnp : ∀ (i : Nat) (s : Bool), ∃ x : Nat → Bool, F x ≠ xor (x i) s)
    {c : Circuit} {S : List Nat} (hwf : WFFrom 0 c) (hcomp : ∀ x, circuitOutput c x = F x)
    (hnd : S.Nodup) (hS : ∀ q ∈ S, q < c.length ∧ DegenAllX c q) :
    ∃ d : Circuit, WFFrom 0 d ∧ (∀ x, circuitOutput d x = F x) ∧
      d.length + S.length ≤ c.length ∧
      Acount d + kin true c S ≤ Acount c ∧ Xcount d + kin false c S ≤ Xcount c ∧
      (d.length + S.length = c.length →
        Acount d + kin true c S = Acount c ∧ Xcount d + kin false c S = Xcount c ∧
        ∀ q, q < c.length → q ∉ S →
          ∃ q', q' < d.length ∧ Survives (c.getD q GATE_DEFAULT) (d.getD q' GATE_DEFAULT)) := by
  obtain ⟨d, hwfD, hcompD, hlenD, hcntD, hsurvD⟩ :=
    shorten_tracked hnc hnp c.length c S hwf hcomp hnd (fun q hq => ⟨(hS q hq).1, hS q hq⟩)
  have hA := hcntD true
  have hX := hcntD false
  rw [kcount_true, kcount_true] at hA
  rw [kcount_false, kcount_false] at hX
  have hd := Xcount_Acount_length d
  have hc := Xcount_Acount_length c
  have hk := kin_add c S
  refine ⟨d, hwfD, hcompD, hlenD, hA, hX, fun heq => ⟨by omega, by omega, fun q hq hqS => ?_⟩⟩
  rcases hsurvD q hq hqS with h | h
  · exact h
  · omega

/-- Degeneracy whose witness is one of the gate's own operands: deleting such a
position redirects its readers only to that operand. -/
def LocalDegen (c : Circuit) (p : Nat) : Prop :=
  (∃ b, ∀ x, (runCircuitAux x [] c).getD p false = b) ∨
  ∃ z s, (z = (c.getD p GATE_DEFAULT).lhs ∨ z = (c.getD p GATE_DEFAULT).rhs) ∧
    (∀ k, z = .gate k → k ≤ p) ∧ z ≠ .gate p ∧
    ∀ x, (runCircuitAux x [] c).getD p false = xor (getWire x (runCircuitAux x [] c) z) s

theorem LocalDegen.degenAllX {c : Circuit} {p : Nat} (h : LocalDegen c p) : DegenAllX c p := by
  rcases h with h | ⟨z, s, _, hz, hzne, hval⟩
  · exact Or.inl h
  · exact Or.inr ⟨z, s, hz, hzne, hval⟩

theorem gate_operand_lt {c : Circuit} (hwf : WFFrom 0 c) {q k : Nat} (hq : q < c.length)
    (h : (c.getD q GATE_DEFAULT).lhs = .gate k ∨ (c.getD q GATE_DEFAULT).rhs = .gate k) :
    k < q := by
  have hok := WFFrom_get 0 c hwf q hq
  rw [L4ActualGraphCounts.getD_eq_get_of_lt c q hq] at h
  rcases h with h | h
  · have hl := hok.1
    rw [h] at hl
    simpa [wireRefOk] using hl
  · have hr := hok.2
    rw [h] at hr
    simpa [wireRefOk] using hr

theorem refsGateB_eq_false_of_le {c : Circuit} (hwf : WFFrom 0 c) {t j : Nat}
    (ht : t < c.length) (htj : t ≤ j) : refsGateB (c.getD t GATE_DEFAULT) j = false := by
  cases h : refsGateB (c.getD t GATE_DEFAULT) j
  · rfl
  · have hr : (c.getD t GATE_DEFAULT).lhs = .gate j ∨ (c.getD t GATE_DEFAULT).rhs = .gate j := by
      simpa [refsGateB] using h
    have := gate_operand_lt hwf ht hr
    omega

/-- A gate with an operand of constant value is `LocalDegen`. -/
theorem localDegen_of_const_operand {c : Circuit} (hwf : WFFrom 0 c) {p : Nat}
    (hp : p < c.length) (b : Bool)
    (hconst : (∀ x, getWire x (runCircuitAux x [] c) (c.getD p GATE_DEFAULT).lhs = b) ∨
      (∀ x, getWire x (runCircuitAux x [] c) (c.getD p GATE_DEFAULT).rhs = b)) :
    LocalDegen c p := by
  have hself : ∀ x, (runCircuitAux x [] c).getD p false =
      evalGate (c.getD p GATE_DEFAULT).fn
        (getWire x (runCircuitAux x [] c) (c.getD p GATE_DEFAULT).lhs)
        (getWire x (runCircuitAux x [] c) (c.getD p GATE_DEFAULT).rhs) := by
    intro x
    rw [L4ActualGraphCounts.getD_eq_get_of_lt c p hp]
    exact runCircuitAux_getD_self x c hwf p hp
  have hbound : ∀ w, (w = (c.getD p GATE_DEFAULT).lhs ∨ w = (c.getD p GATE_DEFAULT).rhs) →
      ∀ k, w = .gate k → k < p := by
    intro w hw k hk
    apply gate_operand_lt hwf hp
    rcases hw with hw | hw
    · exact Or.inl (hw.symm.trans hk)
    · exact Or.inr (hw.symm.trans hk)
  rcases hconst with hl | hr
  · rcases evalGate_degenerate (c.getD p GATE_DEFAULT).fn b with ⟨b', hb'⟩ | ⟨s, hs⟩
    · exact Or.inl ⟨b', fun x => by rw [hself x, hl x, hb']⟩
    · refine Or.inr ⟨(c.getD p GATE_DEFAULT).rhs, s, Or.inr rfl,
        fun k hk => Nat.le_of_lt (hbound _ (Or.inr rfl) k hk),
        fun h => Nat.lt_irrefl p (hbound _ (Or.inr rfl) p h), fun x => ?_⟩
      rw [hself x, hl x, hs]
  · rcases evalGate_degenerate_second (c.getD p GATE_DEFAULT).fn b with ⟨b', hb'⟩ | ⟨s, hs⟩
    · exact Or.inl ⟨b', fun x => by rw [hself x, hr x, hb']⟩
    · refine Or.inr ⟨(c.getD p GATE_DEFAULT).lhs, s, Or.inl rfl,
        fun k hk => Nat.le_of_lt (hbound _ (Or.inl rfl) k hk),
        fun h => Nat.lt_irrefl p (hbound _ (Or.inl rfl) p h), fun x => ?_⟩
      rw [hself x, hr x, hs]

/-- A reader of a fixed input is `LocalDegen` after the fixation. -/
theorem localDegen_fixInput {m : Nat} (bb : Bool) {c : Circuit} (hwf : WFFrom 0 c) {p : Nat}
    (hp : p < c.length)
    (href : (c.getD p GATE_DEFAULT).lhs = .inp m ∨ (c.getD p GATE_DEFAULT).rhs = .inp m) :
    LocalDegen (fixInput m bb c) p := by
  have hp' : p < (fixInput m bb c).length := by rw [fixInput_length]; exact hp
  have hget : (fixInput m bb c).getD p GATE_DEFAULT = fixInputGate m bb (c.getD p GATE_DEFAULT) :=
    getD_map_gate _ c hp
  apply localDegen_of_const_operand (WFFrom_fixInput 0 m bb c hwf) hp' bb
  rw [hget]
  rcases href with h | h
  · left
    intro x
    show getWire x _ (fixInputWire m bb (c.getD p GATE_DEFAULT).lhs) = bb
    rw [h]
    simp [fixInputWire, getWire]
  · right
    intro x
    show getWire x _ (fixInputWire m bb (c.getD p GATE_DEFAULT).rhs) = bb
    rw [h]
    simp [fixInputWire, getWire]

/-- A reader of a constant gate is `LocalDegen`. -/
theorem localDegen_of_reads_const {c : Circuit} (hwf : WFFrom 0 c) {p k : Nat}
    (hp : p < c.length) (bk : Bool) (hk : ∀ x, (runCircuitAux x [] c).getD k false = bk)
    (href : (c.getD p GATE_DEFAULT).lhs = .gate k ∨ (c.getD p GATE_DEFAULT).rhs = .gate k) :
    LocalDegen c p := by
  apply localDegen_of_const_operand hwf hp bk
  rcases href with h | h
  · exact Or.inl (fun x => by rw [h]; exact hk x)
  · exact Or.inr (fun x => by rw [h]; exact hk x)

/-- Position of `k` after deleting position `p`. -/
def skip (p k : Nat) : Nat := if p < k then k - 1 else k

theorem shiftDownWire_gate (p k : Nat) : shiftDownWire p (.gate k) = .gate (skip p k) := by
  show (if k > p then Wire.gate (k - 1) else Wire.gate k) = Wire.gate (if p < k then k - 1 else k)
  by_cases h : p < k
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem skip_lt {p q q' : Nat} (hq : q ≠ p) (hq' : q' ≠ p) (h : q < q') :
    skip p q < skip p q' := by
  unfold skip
  split <;> split <;> omega

theorem skip_inj {p q q' : Nat} (hq : q ≠ p) (hq' : q' ≠ p) (h : skip p q = skip p q') :
    q = q' := by
  unfold skip at h
  split at h <;> split at h <;> omega

theorem skip_of_lt {p k : Nat} (h : k < p) : skip p k = k := by
  unfold skip
  rw [ite_eq_right (by omega)]

theorem skip_of_gt {p k : Nat} (h : p < k) : skip p k = k - 1 := by
  unfold skip
  rw [ite_eq_left h]

/-- A wire map fixing every wire except `gate p`, and sending `gate p` to a
wire that is neither `gate p` nor `gate k`: after the shift only `gate k`
reaches `gate (skip p k)`. -/
theorem shift_map_gate_iff {p k : Nat} (hk : k ≠ p) (W : Wire → Wire)
    (hWg : ∀ j, j ≠ p → W (.gate j) = .gate j) (hWi : ∀ i, W (.inp i) = .inp i)
    (hWc : ∀ b, W (.const b) = .const b) (hWp : W (.gate p) ≠ .gate p)
    (hWk : W (.gate p) ≠ .gate k) (w : Wire) :
    shiftDownWire p (W w) = .gate (skip p k) ↔ w = .gate k := by
  cases w with
  | inp i => rw [hWi]; simp [shiftDownWire]
  | const b => rw [hWc]; simp [shiftDownWire]
  | gate j =>
      by_cases hj : j = p
      · rw [hj]
        constructor
        · intro h
          exfalso
          cases hr : W (.gate p) with
          | inp i => rw [hr] at h; simp [shiftDownWire] at h
          | const b => rw [hr] at h; simp [shiftDownWire] at h
          | gate m =>
              rw [hr, shiftDownWire_gate] at h
              have hm : m ≠ p := fun hmp => hWp (by rw [hr, hmp])
              have hmk : m = k := skip_inj hm hk (Wire.gate.inj h)
              exact hWk (by rw [hr, hmk])
        · intro h
          exact absurd (Wire.gate.inj h).symm hk
      · rw [hWg j hj, shiftDownWire_gate]
        constructor
        · intro h
          rw [skip_inj hj hk (Wire.gate.inj h)]
        · intro h
          rw [Wire.gate.inj h]

theorem count_skip (P : Nat → Bool) (p : Nat) : ∀ d : Nat,
    ((List.range (p + d + 1)).filter P).length =
      ((List.range (p + d)).filter (fun t => P (if t < p then t else t + 1))).length +
        (if P p then 1 else 0)
  | 0 => by
      have hcongr : (List.range p).filter (fun t => P (if t < p then t else t + 1)) =
          (List.range p).filter P := by
        apply List.filter_congr
        intro t ht
        rw [ite_eq_left (List.mem_range.1 ht)]
      show ((List.range (p + 1)).filter P).length =
        ((List.range p).filter (fun t => P (if t < p then t else t + 1))).length +
          (if P p then 1 else 0)
      rw [List.range_succ, List.filter_append, List.length_append, hcongr]
      cases h : P p <;> simp [h]
  | d + 1 => by
      have ih := count_skip P p d
      have hlast : (if p + d < p then p + d else p + d + 1) = p + d + 1 := ite_eq_right (by omega)
      have hs : ([p + d].filter (fun t => P (if t < p then t else t + 1))).length =
          ([p + d + 1].filter P).length := by
        simp only [List.filter_cons, List.filter_nil]
        rw [hlast]
        split <;> rfl
      have hL : ((List.range (p + (d + 1) + 1)).filter P).length =
          ((List.range (p + d + 1)).filter P).length + ([p + d + 1].filter P).length := by
        rw [show p + (d + 1) + 1 = p + d + 1 + 1 by omega, @List.range_succ (p + d + 1),
          List.filter_append, List.length_append]
      have hR : ((List.range (p + (d + 1))).filter
            (fun t => P (if t < p then t else t + 1))).length =
          ((List.range (p + d)).filter (fun t => P (if t < p then t else t + 1))).length +
            ([p + d].filter (fun t => P (if t < p then t else t + 1))).length := by
        rw [show p + (d + 1) = p + d + 1 by omega, @List.range_succ (p + d), List.filter_append,
          List.length_append]
      rw [hL, hR, ih, hs]
      omega

theorem count_skip' (P : Nat → Bool) {n p : Nat} (hp : p ≤ n) :
    ((List.range (n + 1)).filter P).length =
      ((List.range n).filter (fun t => P (if t < p then t else t + 1))).length +
        (if P p then 1 else 0) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = p + d := ⟨n - p, by omega⟩
  exact count_skip P p d

theorem filter_range_tail (P : Nat → Bool) (m : Nat) : ∀ d : Nat,
    (∀ t, m ≤ t → t < m + d → P t = false) →
    ((List.range (m + d)).filter P).length = ((List.range m).filter P).length
  | 0, _ => rfl
  | d + 1, h => by
      have ih := filter_range_tail P m d (fun t h1 h2 => h t h1 (by omega))
      have hP : P (m + d) = false := h (m + d) (by omega) (by omega)
      rw [show m + (d + 1) = m + d + 1 by omega, List.range_succ, List.filter_append,
        List.length_append, ih]
      simp [hP]

/-- Readers of `skip p k` after a deletion are the images of the readers of
`k`, provided the deleted position does not read `k`. -/
theorem gateOutDeg_elim {c c' : Circuit} (hwf : WFFrom 0 c) {p k : Nat} (hp : p < c.length)
    (hlen : c'.length + 1 = c.length) (hk : k ≠ p)
    (hbelow : ∀ q, q < p → c'.getD q GATE_DEFAULT = c.getD q GATE_DEFAULT)
    (habove : ∀ q, p < q → q < c.length →
      refsGateB (c'.getD (q - 1) GATE_DEFAULT) (skip p k) = refsGateB (c.getD q GATE_DEFAULT) k)
    (hpk : refsGateB (c.getD p GATE_DEFAULT) k = false) :
    gateOutDeg c' (skip p k) = gateOutDeg c k := by
  unfold gateOutDeg
  obtain ⟨n, hn⟩ : ∃ n, c'.length = n := ⟨_, rfl⟩
  have hcn : c.length = n + 1 := by omega
  have hcongr : (List.range n).filter (fun t => refsGateB (c'.getD t GATE_DEFAULT) (skip p k)) =
      (List.range n).filter
        (fun t => refsGateB (c.getD (if t < p then t else t + 1) GATE_DEFAULT) k) := by
    apply List.filter_congr
    intro t ht
    have htn := List.mem_range.1 ht
    by_cases htp : t < p
    · rw [ite_eq_left htp, hbelow t htp]
      rcases Nat.lt_or_gt_of_ne hk with hkp | hkp
      · rw [skip_of_lt hkp]
      · rw [skip_of_gt hkp, refsGateB_eq_false_of_le hwf (by omega) (by omega),
          refsGateB_eq_false_of_le hwf (by omega) (by omega)]
    · rw [ite_eq_right htp]
      have h := habove (t + 1) (by omega) (by omega)
      rwa [show t + 1 - 1 = t by omega] at h
  rw [hn, hcn, count_skip' (fun t => refsGateB (c.getD t GATE_DEFAULT) k) (by omega : p ≤ n),
    ← hcongr, hpk]
  simp

theorem elim_local {F : (Nat → Bool) → Bool} {c : Circuit} (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = F x) {p : Nat} (hp : p < c.length)
    (hint : p + 1 < c.length) (hdeg : LocalDegen c p) :
    ∃ c' : Circuit, WFFrom 0 c' ∧ (∀ x, circuitOutput c' x = F x) ∧ c'.length + 1 = c.length ∧
      (∀ q, q < p → c'.getD q GATE_DEFAULT = c.getD q GATE_DEFAULT) ∧
      (∀ q, q < p → ∀ x, (runCircuitAux x [] c').getD q false = (runCircuitAux x [] c).getD q false) ∧
      (∀ q, p < q → q < c.length →
        Survives (c.getD q GATE_DEFAULT) (c'.getD (q - 1) GATE_DEFAULT)) ∧
      (∀ q k, p < q → q < c.length → k ≠ p →
        ((c.getD q GATE_DEFAULT).lhs = .gate k →
          (c'.getD (q - 1) GATE_DEFAULT).lhs = .gate (skip p k)) ∧
        ((c.getD q GATE_DEFAULT).rhs = .gate k →
          (c'.getD (q - 1) GATE_DEFAULT).rhs = .gate (skip p k))) ∧
      (∀ k, k < c.length → k ≠ p → refsGateB (c.getD p GATE_DEFAULT) k = false →
        gateOutDeg c' (skip p k) = gateOutDeg c k) ∧
      mu c' + weight (c.get ⟨p, hp⟩).fn = mu c := by
  -- The two explicit constructions share every property except the wire map.
  have common : ∀ (c' : Circuit) (T : GateDef → GateDef) (W : Wire → Wire),
      WFFrom 0 c' → (∀ x, runCircuitAux x [] c' = removeAt p (runCircuitAux x [] c)) →
      c'.length = c.length - 1 →
      (∀ q (hqp : q < p) (hq : q < c.length) (hq' : q < c'.length),
        c'.get ⟨q, hq'⟩ = c.get ⟨q, hq⟩) →
      (∀ q, p < q → q < c.length →
        c'.getD (q - 1) GATE_DEFAULT = shiftGate p (T (c.getD q GATE_DEFAULT))) →
      (∀ g, Survives g (T g)) → (∀ g, (T g).lhs = W g.lhs) → (∀ g, (T g).rhs = W g.rhs) →
      (∀ j, j ≠ p → W (.gate j) = .gate j) → (∀ i, W (.inp i) = .inp i) →
      (∀ b, W (.const b) = .const b) → W (.gate p) ≠ .gate p →
      (∀ k, refsGateB (c.getD p GATE_DEFAULT) k = false → W (.gate p) ≠ .gate k) →
      mu c' + weight (c.get ⟨p, hp⟩).fn = mu c →
      ∃ c' : Circuit, WFFrom 0 c' ∧ (∀ x, circuitOutput c' x = F x) ∧ c'.length + 1 = c.length ∧
        (∀ q, q < p → c'.getD q GATE_DEFAULT = c.getD q GATE_DEFAULT) ∧
        (∀ q, q < p → ∀ x,
          (runCircuitAux x [] c').getD q false = (runCircuitAux x [] c).getD q false) ∧
        (∀ q, p < q → q < c.length →
          Survives (c.getD q GATE_DEFAULT) (c'.getD (q - 1) GATE_DEFAULT)) ∧
        (∀ q k, p < q → q < c.length → k ≠ p →
          ((c.getD q GATE_DEFAULT).lhs = .gate k →
            (c'.getD (q - 1) GATE_DEFAULT).lhs = .gate (skip p k)) ∧
          ((c.getD q GATE_DEFAULT).rhs = .gate k →
            (c'.getD (q - 1) GATE_DEFAULT).rhs = .gate (skip p k))) ∧
        (∀ k, k < c.length → k ≠ p → refsGateB (c.getD p GATE_DEFAULT) k = false →
          gateOutDeg c' (skip p k) = gateOutDeg c k) ∧
        mu c' + weight (c.get ⟨p, hp⟩).fn = mu c := by
    intro c' T W hwf' hrun hlen hbelow habove hT hTl hTr hWg hWi hWc hWp hWt hmu
    have hbelow' : ∀ q, q < p → c'.getD q GATE_DEFAULT = c.getD q GATE_DEFAULT := by
      intro q hq
      have hq' : q < c'.length := by omega
      rw [L4ActualGraphCounts.getD_eq_get_of_lt c' q hq',
        L4ActualGraphCounts.getD_eq_get_of_lt c q (by omega)]
      exact hbelow q hq (by omega) hq'
    refine ⟨c', hwf', ?_, by omega, hbelow', ?_, ?_, ?_, ?_, hmu⟩
    · intro x
      unfold circuitOutput
      rw [hrun x, removeAt_getLastD_eq_of_ne_last (runCircuitAux x [] c) false p
        (by rw [runCircuitAux_length]; exact hint)]
      exact hcomp x
    · intro q hq x
      rw [hrun x]
      exact removeAt_getD_lt (runCircuitAux x [] c) false q p hq
    · intro q hpq hq
      rw [habove q hpq hq]
      exact (hT _).trans (survives_shift p _)
    · intro q k hpq hq hk
      rw [habove q hpq hq]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · show shiftDownWire p (T (c.getD q GATE_DEFAULT)).lhs = _
        rw [hTl, h, hWg k hk, shiftDownWire_gate]
      · show shiftDownWire p (T (c.getD q GATE_DEFAULT)).rhs = _
        rw [hTr, h, hWg k hk, shiftDownWire_gate]
    · intro k hk hkp hpk
      apply gateOutDeg_elim hwf hp (by omega) hkp hbelow' _ hpk
      intro q hpq hq
      rw [habove q hpq hq]
      have hiff := shift_map_gate_iff hkp W hWg hWi hWc hWp (hWt k hpk)
      have e1 : (shiftDownWire p (W (c.getD q GATE_DEFAULT).lhs) == Wire.gate (skip p k)) =
          ((c.getD q GATE_DEFAULT).lhs == Wire.gate k) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact hiff _
      have e2 : (shiftDownWire p (W (c.getD q GATE_DEFAULT).rhs) == Wire.gate (skip p k)) =
          ((c.getD q GATE_DEFAULT).rhs == Wire.gate k) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact hiff _
      show ((shiftDownWire p (T (c.getD q GATE_DEFAULT)).lhs == Wire.gate (skip p k)) ||
          (shiftDownWire p (T (c.getD q GATE_DEFAULT)).rhs == Wire.gate (skip p k))) =
        (((c.getD q GATE_DEFAULT).lhs == Wire.gate k) || ((c.getD q GATE_DEFAULT).rhs == Wire.gate k))
      rw [hTl, hTr, e1, e2]
  rcases hdeg with ⟨b, hb⟩ | ⟨z, s, hzop, hz, hzne, hval⟩
  · refine common (substAndDeleteGate p b c) (substGate p b) (substWire p b)
      (WFFrom_substAndDeleteGate p b c hp hwf)
      (fun x => substAndDeleteGate_correct p b x c hwf hp (hb x)) ?_
      (fun q hqp hq hq' => get_lt_substAndDeleteGate p q b c hwf hqp hq hq') ?_
      (survives_subst p b) (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) ?_ ?_
      (mu_substAndDeleteGate p b c hp)
    · have := removeAt_length p (substCircuit p b c) (by simp; exact hp)
      simpa [substAndDeleteGate, deleteGate] using this
    · intro q hpq hq
      unfold substAndDeleteGate
      rw [L4Parity.deleteGate_getD_after (substCircuit p b c) (by simp; exact hp)
        (by simp; exact hq) hpq]
      unfold substCircuit
      rw [getD_map_gate _ c hq]
    · intro j hj
      show (if j = p then Wire.const b else Wire.gate j) = Wire.gate j
      rw [ite_eq_right hj]
    · show (if p = p then Wire.const b else Wire.gate p) ≠ Wire.gate p
      rw [ite_eq_left rfl]
      exact fun h => Wire.noConfusion h
    · intro k _
      show (if p = p then Wire.const b else Wire.gate p) ≠ Wire.gate k
      rw [ite_eq_left rfl]
      exact fun h => Wire.noConfusion h
  · refine common (rewireAndDeleteGate p z s c) (rewireGate p z s) (rewireWire p z)
      (WFFrom_rewireAndDeleteGate p z s c hp hwf hz hzne)
      (fun x => rewireAndDeleteGate_correct p z s x c hwf hp hz hzne (hval x)) ?_
      (fun q hqp hq hq' => get_lt_rewireAndDeleteGate p q z s c hwf hz hqp hq hq') ?_
      (survives_rewire p z s) (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) ?_ ?_
      (mu_rewireAndDeleteGate p z s c hp)
    · have := removeAt_length p (rewireCircuit p z s c) (by simp; exact hp)
      simpa [rewireAndDeleteGate, deleteGate] using this
    · intro q hpq hq
      unfold rewireAndDeleteGate
      rw [L4Parity.deleteGate_getD_after (rewireCircuit p z s c) (by simp; exact hp)
        (by simp; exact hq) hpq]
      unfold rewireCircuit
      rw [getD_map_gate _ c hq]
    · intro j hj
      show (if j = p then z else Wire.gate j) = Wire.gate j
      rw [ite_eq_right hj]
    · show (if p = p then z else Wire.gate p) ≠ Wire.gate p
      rw [ite_eq_left rfl]
      exact hzne
    · intro k hpk
      show (if p = p then z else Wire.gate p) ≠ Wire.gate k
      rw [ite_eq_left rfl]
      intro hzk
      have ht : refsGateB (c.getD p GATE_DEFAULT) k = true := by
        unfold refsGateB
        rcases hzop with h | h
        · rw [h] at hzk
          rw [hzk]
          simp
        · rw [h] at hzk
          rw [hzk]
          simp
      rw [ht] at hpk
      exact Bool.noConfusion hpk

theorem prefixThrough_getD (c : Circuit) {k q : Nat} (hq : q ≤ k) :
    (prefixThrough c k).getD q GATE_DEFAULT = c.getD q GATE_DEFAULT := by
  unfold prefixThrough
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  simp [show q < k + 1 by omega]

theorem flipLast_wires : ∀ (l : Circuit) (q : Nat),
    ((flipLastGate l).getD q GATE_DEFAULT).lhs = (l.getD q GATE_DEFAULT).lhs ∧
      ((flipLastGate l).getD q GATE_DEFAULT).rhs = (l.getD q GATE_DEFAULT).rhs
  | [], _ => ⟨rfl, rfl⟩
  | [_], 0 => ⟨rfl, rfl⟩
  | [_], _ + 1 => ⟨rfl, rfl⟩
  | _ :: _ :: _, 0 => ⟨rfl, rfl⟩
  | _ :: g2 :: rest, q + 1 => flipLast_wires (g2 :: rest) q

theorem trunc_wires (c : Circuit) {k : Nat} (s : Bool) {q : Nat} (hq : q ≤ k) :
    ((truncBiasGate c k s).getD q GATE_DEFAULT).lhs = (c.getD q GATE_DEFAULT).lhs ∧
      ((truncBiasGate c k s).getD q GATE_DEFAULT).rhs = (c.getD q GATE_DEFAULT).rhs := by
  cases s
  · show ((prefixThrough c k).getD q GATE_DEFAULT).lhs = _ ∧
      ((prefixThrough c k).getD q GATE_DEFAULT).rhs = _
    rw [prefixThrough_getD c hq]
    exact ⟨rfl, rfl⟩
  · show ((flipLastGate (prefixThrough c k)).getD q GATE_DEFAULT).lhs = _ ∧
      ((flipLastGate (prefixThrough c k)).getD q GATE_DEFAULT).rhs = _
    rw [← prefixThrough_getD c hq]
    exact flipLast_wires _ q

theorem trunc_refs (c : Circuit) {k : Nat} (s : Bool) {q : Nat} (hq : q ≤ k) (j : Nat) :
    refsGateB ((truncBiasGate c k s).getD q GATE_DEFAULT) j = refsGateB (c.getD q GATE_DEFAULT) j := by
  unfold refsGateB
  rw [(trunc_wires c s hq).1, (trunc_wires c s hq).2]

theorem gateOutDeg_trunc {c : Circuit} {k : Nat} (hk : k < c.length) (s : Bool) (j : Nat)
    (hno : ∀ t, k < t → t < c.length → refsGateB (c.getD t GATE_DEFAULT) j = false) :
    gateOutDeg (truncBiasGate c k s) j = gateOutDeg c j := by
  unfold gateOutDeg
  rw [truncBiasGate_length c hk s]
  have hcongr : (List.range (k + 1)).filter
        (fun t => refsGateB ((truncBiasGate c k s).getD t GATE_DEFAULT) j) =
      (List.range (k + 1)).filter (fun t => refsGateB (c.getD t GATE_DEFAULT) j) := by
    apply List.filter_congr
    intro t ht
    exact trunc_refs c s (by have := List.mem_range.1 ht; omega) j
  rw [hcongr]
  obtain ⟨d, hd⟩ : ∃ d, c.length = k + 1 + d := ⟨c.length - (k + 1), by omega⟩
  rw [hd, filter_range_tail _ (k + 1) d (fun t h1 h2 => hno t (by omega) (by omega))]

theorem trunc_value_at {c : Circuit} {k : Nat} (hk : k < c.length) (s : Bool) (x : Nat → Bool) :
    (runCircuitAux x [] (truncBiasGate c k s)).getD k false =
      xor ((runCircuitAux x [] c).getD k false) s := by
  have hlen := truncBiasGate_length c hk s
  have h := L4GraphReducedMinimal.output_eq_getD_last (truncBiasGate c k s) x (by omega)
  rw [hlen, show k + 1 - 1 = k by omega] at h
  rw [← h, circuitOutput_truncBiasGate c x hk s]
  simp [L4R3ReplaceGateAt.computedWireFrom, getWire]

theorem localDegen_trunc {c : Circuit} {k : Nat} (hk : k < c.length) (s : Bool) {q : Nat}
    (hq : q ≤ k) (h : LocalDegen c q) : LocalDegen (truncBiasGate c k s) q := by
  have hval : ∀ x, (runCircuitAux x [] (truncBiasGate c k s)).getD q false =
      xor ((runCircuitAux x [] c).getD q false) (if q = k then s else false) := by
    intro x
    by_cases hqk : q = k
    · rw [ite_eq_left hqk, hqk]
      exact trunc_value_at hk s x
    · rw [ite_eq_right hqk, Bool.xor_false]
      exact L4OutputBypassCounts.runCircuitAux_getD_truncBiasGate_of_lt c k s q (by omega) hk x
  have hsrc : ∀ z : Wire, (∀ j, z = .gate j → j ≤ q) → z ≠ .gate q → ∀ x,
      getWire x (runCircuitAux x [] (truncBiasGate c k s)) z =
        getWire x (runCircuitAux x [] c) z := by
    intro z hz hzne x
    apply L4OutputBypassLong.getWire_truncBiasGate_survivor_source c k s hk z
    · intro j hj
      have := hz j hj
      omega
    · intro hzk
      have hkq := hz k hzk
      have hqk : q = k := by omega
      exact hzne (by rw [hzk, hqk])
  rcases h with ⟨b, hb⟩ | ⟨z, t, hzop, hz, hzne, hv⟩
  · exact Or.inl ⟨xor b (if q = k then s else false), fun x => by rw [hval x, hb x]⟩
  · refine Or.inr ⟨z, xor t (if q = k then s else false), ?_, hz, hzne, fun x => ?_⟩
    · rw [(trunc_wires c s hq).1, (trunc_wires c s hq).2]
      exact hzop
    · rw [hval x, hv x, hsrc z hz hzne x, Bool.xor_assoc]

theorem localDegen_below {c c' : Circuit} {p q : Nat} (hqp : q < p)
    (hgate : c'.getD q GATE_DEFAULT = c.getD q GATE_DEFAULT)
    (hval : ∀ j, j < p → ∀ x,
      (runCircuitAux x [] c').getD j false = (runCircuitAux x [] c).getD j false)
    (h : LocalDegen c q) : LocalDegen c' q := by
  have hsrc : ∀ z : Wire, (∀ j, z = .gate j → j ≤ q) → ∀ x,
      getWire x (runCircuitAux x [] c') z = getWire x (runCircuitAux x [] c) z := by
    intro z hz x
    cases z with
    | inp i => rfl
    | const b => rfl
    | gate j => exact hval j (by have := hz j rfl; omega) x
  rcases h with ⟨b, hb⟩ | ⟨z, t, hzop, hz, hzne, hv⟩
  · exact Or.inl ⟨b, fun x => by rw [hval q hqp x, hb x]⟩
  · refine Or.inr ⟨z, t, by rw [hgate]; exact hzop, hz, hzne, fun x => ?_⟩
    rw [hval q hqp x, hv x, hsrc z hz x]

/-- Graph contract of a shortening of `c` along `S` into `d`, with position
map `π`: survivors map strictly monotonically, keep kinds and primary inputs,
keep edges between survivors, and a survivor read by no position of `S`
keeps its number of readers. -/
def GraphTracked (c : Circuit) (S : List Nat) (d : Circuit) (π : Nat → Nat) : Prop :=
  (∀ q, q < c.length → q ∉ S → π q < d.length) ∧
  (∀ q q', q ∉ S → q' ∉ S → q < q' → q' < c.length → π q < π q') ∧
  (∀ q, q < c.length → q ∉ S → Survives (c.getD q GATE_DEFAULT) (d.getD (π q) GATE_DEFAULT)) ∧
  (∀ q k, q < c.length → q ∉ S → k ∉ S →
    ((c.getD q GATE_DEFAULT).lhs = .gate k → (d.getD (π q) GATE_DEFAULT).lhs = .gate (π k)) ∧
    ((c.getD q GATE_DEFAULT).rhs = .gate k → (d.getD (π q) GATE_DEFAULT).rhs = .gate (π k))) ∧
  (∀ k, k < c.length → k ∉ S → (∀ p ∈ S, refsGateB (c.getD p GATE_DEFAULT) k = false) →
    gateOutDeg d (π k) = gateOutDeg c k)

theorem graphTracked_refl (c : Circuit) : GraphTracked c [] c id :=
  ⟨fun _ hq _ => hq, fun _ _ _ _ h _ => h, fun _ _ _ => Survives.refl _,
    fun _ _ _ _ _ => ⟨id, id⟩, fun _ _ _ _ => rfl⟩

theorem graph_elim {c c' d : Circuit} {S : List Nat} {B : Nat} {π' : Nat → Nat}
    (hwf : WFFrom 0 c) (hB : B ∈ S) (hBc : B < c.length) (hlen' : c'.length + 1 = c.length)
    (hlowE : ∀ q ∈ S.erase B, q < B)
    (hbelow : ∀ q, q < B → c'.getD q GATE_DEFAULT = c.getD q GATE_DEFAULT)
    (hsurv : ∀ q, B < q → q < c.length →
      Survives (c.getD q GATE_DEFAULT) (c'.getD (q - 1) GATE_DEFAULT))
    (hedge : ∀ q k, B < q → q < c.length → k ≠ B →
      ((c.getD q GATE_DEFAULT).lhs = .gate k →
        (c'.getD (q - 1) GATE_DEFAULT).lhs = .gate (skip B k)) ∧
      ((c.getD q GATE_DEFAULT).rhs = .gate k →
        (c'.getD (q - 1) GATE_DEFAULT).rhs = .gate (skip B k)))
    (hdeg' : ∀ k, k < c.length → k ≠ B → refsGateB (c.getD B GATE_DEFAULT) k = false →
      gateOutDeg c' (skip B k) = gateOutDeg c k)
    (hG : GraphTracked c' (S.erase B) d π') :
    GraphTracked c S d (fun q => π' (skip B q)) := by
  obtain ⟨G1, G2, G3, G4, G5⟩ := hG
  have hnotB : ∀ q, q ∉ S → q ≠ B := fun q hq h => hq (h ▸ hB)
  have hsk_lt : ∀ q, q < c.length → q ∉ S → skip B q < c'.length := by
    intro q hq hqS
    have := hnotB q hqS
    unfold skip
    split <;> omega
  have hsk_notin : ∀ q, q ∉ S → skip B q ∉ S.erase B := by
    intro q hqS hmem
    rcases Nat.lt_or_gt_of_ne (hnotB q hqS) with hlt | hgt
    · rw [skip_of_lt hlt] at hmem
      exact hqS (List.mem_of_mem_erase hmem)
    · rw [skip_of_gt hgt] at hmem
      have := hlowE _ hmem
      omega
  refine ⟨fun q hq hqS => G1 _ (hsk_lt q hq hqS) (hsk_notin q hqS),
    fun q q' hqS hq'S hlt hq' => G2 _ _ (hsk_notin q hqS) (hsk_notin q' hq'S)
      (skip_lt (hnotB q hqS) (hnotB q' hq'S) hlt) (hsk_lt q' hq' hq'S),
    fun q hq hqS => ?_, fun q k hq hqS hkS => ?_, fun k hk hkS hno => ?_⟩
  · dsimp only
    have hS3 := G3 _ (hsk_lt q hq hqS) (hsk_notin q hqS)
    rcases Nat.lt_or_gt_of_ne (hnotB q hqS) with hlt | hgt
    · rw [skip_of_lt hlt, hbelow q hlt] at hS3
      rw [skip_of_lt hlt]
      exact hS3
    · rw [skip_of_gt hgt] at hS3 ⊢
      exact (hsurv q hgt hq).trans hS3
  · dsimp only
    have hkB := hnotB k hkS
    obtain ⟨E1, E2⟩ := G4 _ (skip B k) (hsk_lt q hq hqS) (hsk_notin q hqS) (hsk_notin k hkS)
    rcases Nat.lt_or_gt_of_ne (hnotB q hqS) with hlt | hgt
    · rw [skip_of_lt hlt, hbelow q hlt] at E1 E2
      rw [skip_of_lt hlt]
      refine ⟨fun h => E1 ?_, fun h => E2 ?_⟩
      · have hkq := gate_operand_lt hwf hq (Or.inl h)
        rw [skip_of_lt (by omega : k < B)]
        exact h
      · have hkq := gate_operand_lt hwf hq (Or.inr h)
        rw [skip_of_lt (by omega : k < B)]
        exact h
    · rw [skip_of_gt hgt] at E1 E2 ⊢
      obtain ⟨H1, H2⟩ := hedge q k hgt hq hkB
      exact ⟨fun h => E1 (H1 h), fun h => E2 (H2 h)⟩
  · dsimp only
    have hkB := hnotB k hkS
    have hno' : ∀ p ∈ S.erase B, refsGateB (c'.getD p GATE_DEFAULT) (skip B k) = false := by
      intro p hp
      have hpB := hlowE p hp
      rw [hbelow p hpB]
      rcases Nat.lt_or_gt_of_ne hkB with hlt | hgt
      · rw [skip_of_lt hlt]
        exact hno p (List.mem_of_mem_erase hp)
      · rw [skip_of_gt hgt]
        exact refsGateB_eq_false_of_le hwf (by omega) (by omega)
    rw [G5 _ (hsk_lt k hk hkS) (hsk_notin k hkS) hno']
    exact hdeg' k hk hkB (hno B hB)

theorem graph_trunc {c d : Circuit} {S : List Nat} {k0 : Nat} (s : Bool) {π' : Nat → Nat}
    (hk0 : k0 < c.length) (hall : ∀ q, k0 < q → q < c.length → q ∈ S)
    (hG : GraphTracked (truncBiasGate c k0 s) (S.filter (fun q => decide (q ≤ k0))) d π') :
    GraphTracked c S d π' := by
  obtain ⟨G1, G2, G3, G4, G5⟩ := hG
  have hlenT := truncBiasGate_length c hk0 s
  have hle : ∀ q, q < c.length → q ∉ S → q ≤ k0 := by
    intro q hq hqS
    rcases Nat.lt_or_ge k0 q with h | h
    · exact absurd (hall q h hq) hqS
    · exact h
  have hnotL : ∀ q, q ∉ S → q ∉ S.filter (fun q => decide (q ≤ k0)) :=
    fun q hqS h => hqS (List.mem_filter.1 h).1
  refine ⟨fun q hq hqS => G1 q (by have := hle q hq hqS; omega) (hnotL q hqS),
    fun q q' hqS hq'S hlt hq' => G2 q q' (hnotL q hqS) (hnotL q' hq'S) hlt
      (by have := hle q' hq' hq'S; omega),
    fun q hq hqS => (survives_trunc c s (hle q hq hqS)).trans
      (G3 q (by have := hle q hq hqS; omega) (hnotL q hqS)),
    fun q k hq hqS hkS => ?_, fun k hk hkS hno => ?_⟩
  · have hqk := hle q hq hqS
    obtain ⟨E1, E2⟩ := G4 q k (by omega) (hnotL q hqS) (hnotL k hkS)
    obtain ⟨W1, W2⟩ := trunc_wires c s hqk
    exact ⟨fun h => E1 (by rw [W1]; exact h), fun h => E2 (by rw [W2]; exact h)⟩
  · have hkk := hle k hk hkS
    have hno' : ∀ p ∈ S.filter (fun q => decide (q ≤ k0)),
        refsGateB ((truncBiasGate c k0 s).getD p GATE_DEFAULT) k = false := by
      intro p hp
      obtain ⟨hpS, hpk⟩ := List.mem_filter.1 hp
      rw [trunc_refs c s (of_decide_eq_true hpk) k]
      exact hno p hpS
    rw [G5 k (by omega) (hnotL k hkS) hno']
    exact gateOutDeg_trunc hk0 s k (fun t ht1 ht2 => hno t (hall t ht1 ht2))

/-- **Shortening with a graph contract** (checklist 5.2.1). Same deletions
and counts as `shorten_tracked`, for `LocalDegen` positions; unless the
result is strictly shorter than `|c| - |S|`, the survivors satisfy
`GraphTracked`. -/
theorem shorten_graph
    {F : (Nat → Bool) → Bool}
    (hnc : ∀ b : Bool, ∃ x : Nat → Bool, F x ≠ b)
    (hnp : ∀ (i : Nat) (s : Bool), ∃ x : Nat → Bool, F x ≠ xor (x i) s) :
    ∀ (B : Nat) (c : Circuit) (S : List Nat),
      WFFrom 0 c → (∀ x, circuitOutput c x = F x) → S.Nodup →
      (∀ q ∈ S, q < B ∧ q < c.length ∧ LocalDegen c q) →
      ∃ d, WFFrom 0 d ∧ (∀ x, circuitOutput d x = F x) ∧ d.length + S.length ≤ c.length ∧
        (∀ b, kcount b d + kin b c S ≤ kcount b c) ∧
        ((∃ π, GraphTracked c S d π) ∨ d.length + S.length < c.length) := by
  intro B
  induction B with
  | zero =>
      intro c S hwf hcomp _ hS
      cases S with
      | nil =>
          exact ⟨c, hwf, hcomp, by simp, fun b => by simp [kin],
            Or.inl ⟨id, graphTracked_refl c⟩⟩
      | cons a t =>
          have := (hS a List.mem_cons_self).1
          omega
  | succ B ih =>
      intro c S hwf hcomp hnd hS
      by_cases hB : B ∈ S
      · obtain ⟨_, hBc, hdeg⟩ := hS B hB
        have hlenE := List.length_erase_of_mem hB
        have hpos : 0 < S.length := List.length_pos_of_mem hB
        have hlowE : ∀ q ∈ S.erase B, q < B := by
          intro q hq
          have hq' := (List.Nodup.mem_erase_iff hnd).1 hq
          have := (hS q hq'.2).1
          omega
        by_cases hint : B + 1 < c.length
        · obtain ⟨c', hwf', hcomp', hlen', hbelow, hvbelow, hsurv, hedge, hdeg', hmu⟩ :=
            elim_local hwf hcomp hBc hint hdeg
          obtain ⟨d, hwfD, hcompD, hlenD, hcntD, hgraph⟩ :=
            ih c' (S.erase B) hwf' hcomp' (List.Nodup.erase _ hnd) (by
              intro q hq
              have hq' := (List.Nodup.mem_erase_iff hnd).1 hq
              obtain ⟨_, _, hqdeg⟩ := hS q hq'.2
              have hlt := hlowE q hq
              exact ⟨hlt, by omega, localDegen_below hlt (hbelow q hlt) hvbelow hqdeg⟩)
          refine ⟨d, hwfD, hcompD, by omega, fun b => ?_, ?_⟩
          · have h1 := kcount_elim hBc hlen' hmu b
            have h2 := kin_erase b c hB
            have h3 : kin b c' (S.erase B) = kin b c (S.erase B) :=
              kin_congr b (fun q hq => by rw [hbelow q (hlowE q hq)])
            have h4 := hcntD b
            omega
          · rcases hgraph with ⟨π', hG⟩ | hstrict
            · exact Or.inl ⟨_, graph_elim hwf hB hBc hlen' hlowE hbelow hsurv hedge hdeg' hG⟩
            · exact Or.inr (by omega)
        · have hlast : B + 1 = c.length := by omega
          obtain ⟨k, s, hkB, hcompT⟩ :=
            last_degenerate_bypass hnc hnp hcomp hlast hdeg.degenAllX
          have hkC : k < c.length := by omega
          have hlenT : (truncBiasGate c k s).length = k + 1 := truncBiasGate_length c hkC s
          have hwfT := WFFrom_truncBiasGate c hwf k s
          let p : Nat → Bool := fun q => decide (q ≤ k)
          obtain ⟨d, hwfD, hcompD, hlenD, hcntD, hgraph⟩ :=
            ih (truncBiasGate c k s) (S.filter p) hwfT hcompT
              (List.Nodup.sublist List.filter_sublist hnd) (by
                intro q hq
                obtain ⟨hqS, hqp⟩ := List.mem_filter.1 hq
                have hqk : q ≤ k := of_decide_eq_true hqp
                obtain ⟨_, _, hqdeg⟩ := hS q hqS
                exact ⟨by omega, by omega, localDegen_trunc hkC s hqk hqdeg⟩)
          have hhighB : ∀ q ∈ S.filter (fun q => !p q), k < q ∧ q ≤ B := by
            intro q hq
            obtain ⟨hqS, hqp⟩ := List.mem_filter.1 hq
            have hqk : ¬ q ≤ k := by
              intro h
              simp [p, h] at hqp
            have := (hS q hqS).1
            omega
          have hhigh := CircuitShortenMany.nodup_length_le_of_bounds B k
            (S.filter (fun q => !p q)) (List.Nodup.sublist List.filter_sublist hnd) hhighB
          have hsplit := filter_length_add S p
          refine ⟨d, hwfD, hcompD, by omega, fun b => ?_, ?_⟩
          · have h1 := hcntD b
            have h2 := kin_split b c p S
            have h3 : kin b (truncBiasGate c k s) (S.filter p) = kin b c (S.filter p) :=
              kin_congr b (fun q hq =>
                (survives_trunc c s (of_decide_eq_true (List.mem_filter.1 hq).2)).1)
            have h4 := kcount_trunc b hkC s (S.filter (fun q => !p q))
              (List.Nodup.sublist List.filter_sublist hnd) (by
                intro q hq
                have := hhighB q hq
                exact ⟨this.1, by omega⟩)
            omega
          · by_cases hall : ∀ q, k < q → q < c.length → q ∈ S
            · rcases hgraph with ⟨π', hG⟩ | hstrict
              · exact Or.inl ⟨π', graph_trunc s hkC hall hG⟩
              · exact Or.inr (by omega)
            · right
              obtain ⟨q, hkq, hqc, hqS⟩ : ∃ q, k < q ∧ q < c.length ∧ q ∉ S := by
                apply Classical.byContradiction
                intro hne
                apply hall
                intro q hkq hqc
                apply Classical.byContradiction
                intro hqS
                exact hne ⟨q, hkq, hqc, hqS⟩
              have hqH : q ∉ S.filter (fun q => !p q) := fun h => hqS (List.mem_filter.1 h).1
              have hmore := CircuitShortenMany.nodup_length_le_of_bounds B k
                (q :: S.filter (fun q => !p q))
                (List.nodup_cons.mpr ⟨hqH, List.Nodup.sublist List.filter_sublist hnd⟩) (by
                  intro a ha
                  rcases List.mem_cons.1 ha with rfl | ha
                  · omega
                  · exact hhighB a ha)
              simp only [List.length_cons] at hmore
              omega
      · exact ih c S hwf hcomp hnd (by
          intro q hq
          obtain ⟨hqB, hqc, hqdeg⟩ := hS q hq
          have hne : q ≠ B := fun h => hB (h ▸ hq)
          exact ⟨by omega, hqc, hqdeg⟩)

/-- **Graph-preserving shortening, exact case.** If nothing beyond `S` is
lost, the counts are exact and the survivors satisfy `GraphTracked`. -/
theorem shorten_graph_exact
    {F : (Nat → Bool) → Bool}
    (hnc : ∀ b : Bool, ∃ x : Nat → Bool, F x ≠ b)
    (hnp : ∀ (i : Nat) (s : Bool), ∃ x : Nat → Bool, F x ≠ xor (x i) s)
    {c : Circuit} {S : List Nat} (hwf : WFFrom 0 c) (hcomp : ∀ x, circuitOutput c x = F x)
    (hnd : S.Nodup) (hS : ∀ q ∈ S, q < c.length ∧ LocalDegen c q) :
    ∃ d : Circuit, WFFrom 0 d ∧ (∀ x, circuitOutput d x = F x) ∧
      d.length + S.length ≤ c.length ∧
      Acount d + kin true c S ≤ Acount c ∧ Xcount d + kin false c S ≤ Xcount c ∧
      (d.length + S.length = c.length →
        Acount d + kin true c S = Acount c ∧ Xcount d + kin false c S = Xcount c ∧
        ∃ π, GraphTracked c S d π) := by
  obtain ⟨d, hwfD, hcompD, hlenD, hcntD, hgraph⟩ :=
    shorten_graph hnc hnp c.length c S hwf hcomp hnd (fun q hq => ⟨(hS q hq).1, hS q hq⟩)
  have hA := hcntD true
  have hX := hcntD false
  rw [kcount_true, kcount_true] at hA
  rw [kcount_false, kcount_false] at hX
  have hd := Xcount_Acount_length d
  have hc := Xcount_Acount_length c
  have hk := kin_add c S
  refine ⟨d, hwfD, hcompD, hlenD, hA, hX, fun heq => ⟨by omega, by omega, ?_⟩⟩
  rcases hgraph with h | h
  · exact h
  · omega

end KnuthShortenTrack
