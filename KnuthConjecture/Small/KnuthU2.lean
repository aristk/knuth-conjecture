import KnuthConjecture.Small.KnuthContract

set_option autoImplicit false
namespace KnuthU2
open KnuthMenu L4GraphReducedMinimal L4ActualGraphCounts

/-- Every gate of a circuit without XOR gates is an AND gate. -/
theorem and_of_Xcount_zero {c : Circuit} (hX : Xcount c = 0) {t : Nat} (ht : t < c.length) :
    ∃ α β γ, (c.getD t GATE_DEFAULT).fn = .andLike α β γ := by
  cases hfn : (c.getD t GATE_DEFAULT).fn with
  | andLike α β γ => exact ⟨α, β, γ, rfl⟩
  | xorLike s =>
      exfalso
      have hmemc : c.getD t GATE_DEFAULT ∈ c := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
        exact List.getElem_mem ht
      have hpos : 0 < Xcount c := by
        unfold Xcount
        refine List.length_pos_of_mem (List.mem_filter.mpr ⟨hmemc, ?_⟩)
        show (match (c.getD t GATE_DEFAULT).fn with
          | .xorLike _ => true | .andLike _ _ _ => false) = true
        rw [hfn]
      omega

theorem Xcount_fixInput (i : Nat) (b : Bool) (c : Circuit) : Xcount (fixInput i b c) = Xcount c := by
  unfold Xcount fixInput
  induction c with
  | nil => rfl
  | cons gd rest ih =>
      simp only [List.map_cons, List.filter_cons]
      have hfn : (fixInputGate i b gd).fn = gd.fn := rfl
      rw [hfn]
      split <;> simp_all

/-- Two points agreeing at `k` on which `x_i ⊕ x_j ⊕ e` differs. -/
theorem xor_two_points {i j : Nat} (hij : i ≠ j) (k : Nat) (α e : Bool) :
    ∃ x1 x2 : Nat → Bool, x1 k = α ∧ x2 k = α ∧
      xor (xor (x1 i) (x1 j)) e ≠ xor (xor (x2 i) (x2 j)) e := by
  let m : Nat := if k = i then j else i
  have hmk : m ≠ k := by
    by_cases hki : k = i
    · simp only [m, hki, ite_true]
      intro h
      exact hij (h ▸ rfl)
    · simp only [m, hki, ite_false]
      exact fun h => hki h.symm
  let x1 : Nat → Bool := fun q => if q = k then α else false
  let x2 : Nat → Bool := fun q => if q = k then α else decide (q = m)
  refine ⟨x1, x2, by simp [x1], by simp [x2], ?_⟩
  by_cases hki : k = i
  · subst hki
    have hm : m = j := by simp [m]
    have hjk : j ≠ k := fun h => hij (h ▸ rfl)
    simp only [x1, x2, hm, hjk, ite_true, ite_false]
    cases α <;> cases e <;> simp
  · have hm : m = i := by simp [m, hki]
    have hik : i ≠ k := fun h => hki h.symm
    by_cases hkj : k = j
    · subst hkj
      simp only [x1, x2, hm, hik, ite_true, ite_false]
      cases α <;> cases e <;> simp
    · have hjk : j ≠ k := fun h => hkj h.symm
      have hjm : j ≠ m := by rw [hm]; exact fun h => hij h.symm
      simp only [x1, x2, hm, hik, hjk, ite_false]
      simp [hij.symm]

/-- The function `x_i ⊕ x_j ⊕ e` is no projection and no constant. -/
theorem xor_not_proj {i j : Nat} (hij : i ≠ j) (e : Bool) (k : Nat) (s : Bool) :
    ∃ x : Nat → Bool, xor (xor (x i) (x j)) e ≠ xor (x k) s := by
  obtain ⟨x1, x2, h1, h2, hne⟩ := xor_two_points hij k false e
  by_cases h : xor (xor (x1 i) (x1 j)) e = xor (x1 k) s
  · refine ⟨x2, fun h' => hne ?_⟩
    rw [h, h', h1, h2]
  · exact ⟨x1, h⟩

theorem xor_not_const {i j : Nat} (hij : i ≠ j) (e bb : Bool) :
    ∃ x : Nat → Bool, xor (xor (x i) (x j)) e ≠ bb := by
  obtain ⟨x1, x2, _, _, hne⟩ := xor_two_points hij 0 false e
  by_cases h : xor (xor (x1 i) (x1 j)) e = bb
  · exact ⟨x2, fun h' => hne (h.trans h'.symm)⟩
  · exact ⟨x1, h⟩

theorem bool_solve (A R e β γ : Bool) (h : xor A e = xor (xor R β) γ) :
    R = xor A (xor (xor e β) γ) := by
  revert h
  cases A <;> cases R <;> cases e <;> cases β <;> cases γ <;> decide

theorem and_ne_false (L α β : Bool) (h : α ≠ β) : (xor L α && xor L β) = false := by
  revert h
  cases L <;> cases α <;> cases β <;> decide

/-- **A gate computing `x_i ⊕ x_j ⊕ e` in the AND basis has two gates before it.** -/
theorem xor_gate_pos {c : Circuit} (hwf : WFFrom 0 c) (hX : Xcount c = 0) {i j : Nat}
    (hij : i ≠ j) : ∀ t, t < c.length → ∀ e : Bool,
      (∀ x, (runCircuitAux x [] c).getD t false = xor (xor (x i) (x j)) e) → 2 ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht e hval
    obtain ⟨α, β, γ, hfn⟩ := and_of_Xcount_zero hX ht
    have hget := getD_eq_get_of_lt c t ht GATE_DEFAULT
    have hok := L4R3ReplaceGateAt.WFFrom_getD_local 0 c hwf t ht
    -- the value of gate `t` through its operands
    have hv : ∀ x, xor (xor (x i) (x j)) e =
        xor ((xor (getWire x (runCircuitAux x [] c) (c.getD t GATE_DEFAULT).lhs) α) &&
          (xor (getWire x (runCircuitAux x [] c) (c.getD t GATE_DEFAULT).rhs) β)) γ := by
      intro x
      rw [← hval x, runCircuitAux_getD_self x c hwf t ht, ← hget, hfn]
      rfl
    -- the gate is constant on no half-space and on no whole cube
    have hconst : ∀ (k : Nat) (δ : Bool),
        (∀ x : Nat → Bool, x k = δ → xor (xor (x i) (x j)) e = γ) → False := by
      intro k δ hc
      obtain ⟨x1, x2, h1, h2, hne⟩ := xor_two_points hij k δ e
      exact hne ((hc x1 h1).trans (hc x2 h2).symm)
    -- an operand whose value is a shifted `x_i ⊕ x_j` sits at position at least two
    have hwire : ∀ (w : Wire) (e' : Bool), wireRefOk (0 + t) w →
        (∀ x, getWire x (runCircuitAux x [] c) w = xor (xor (x i) (x j)) e') → 2 ≤ t := by
      intro w e' hw hW
      cases w with
      | inp k =>
          exfalso
          obtain ⟨x1, x2, h1, h2, hne⟩ := xor_two_points hij k false e'
          have a1 := hW x1
          have a2 := hW x2
          simp only [getWire] at a1 a2
          exact hne (a1.symm.trans (h1.trans (h2.symm.trans a2)))
      | const b =>
          exfalso
          obtain ⟨x1, x2, _, _, hne⟩ := xor_two_points hij 0 false e'
          have a1 := hW x1
          have a2 := hW x2
          simp only [getWire] at a1 a2
          exact hne (a1.symm.trans a2)
      | gate a =>
          simp only [wireRefOk, Nat.zero_add] at hw
          have := ih a hw (by omega) e' (fun x => hW x)
          omega
    cases hl : (c.getD t GATE_DEFAULT).lhs with
    | inp k =>
        exfalso
        apply hconst k α
        intro x hx
        rw [hv x, hl]
        simp only [getWire, hx, Bool.xor_self, Bool.false_and, Bool.false_xor]
    | const b =>
        cases hb : xor b α
        · exfalso
          apply hconst 0 false
          intro x _
          rw [hv x, hl]
          simp only [getWire, hb, Bool.false_and, Bool.false_xor]
        · apply hwire _ (xor (xor e β) γ) hok.2
          intro x
          have := hv x
          rw [hl] at this
          simp only [getWire, hb, Bool.true_and] at this
          exact bool_solve _ _ _ _ _ this
    | gate a =>
        have ha : a < t := by
          have := hok.1
          rw [hl] at this
          simpa [wireRefOk] using this
        cases hr : (c.getD t GATE_DEFAULT).rhs with
        | inp k =>
            exfalso
            apply hconst k β
            intro x hx
            rw [hv x, hr]
            simp only [getWire, hx, Bool.xor_self, Bool.and_false, Bool.false_xor]
        | const b =>
            cases hb : xor b β
            · exfalso
              apply hconst 0 false
              intro x _
              rw [hv x, hr]
              simp only [getWire, hb, Bool.and_false, Bool.false_xor]
            · apply hwire (.gate a) (xor (xor e α) γ) (by simpa [wireRefOk] using ha)
              intro x
              have := hv x
              rw [hr, hl] at this
              simp only [getWire, hb, Bool.and_true] at this
              exact bool_solve _ _ _ _ _ this
        | gate b =>
            have hb : b < t := by
              have := hok.2
              rw [hr] at this
              simpa [wireRefOk] using this
            by_cases hab : a = b
            · subst hab
              by_cases hαβ : α = β
              · subst hαβ
                apply hwire (.gate a) (xor (xor e α) γ) (by simpa [wireRefOk] using ha)
                intro x
                have := hv x
                rw [hl, hr] at this
                simp only [getWire, Bool.and_self] at this
                exact bool_solve _ _ _ _ _ this
              · exfalso
                apply hconst 0 false
                intro x _
                rw [hv x, hl, hr]
                simp only [getWire]
                rw [and_ne_false _ _ _ hαβ, Bool.false_xor]
            · omega

/-- **XOR of two inputs needs three gates in the AND basis.** -/
theorem xor_ge_three {c : Circuit} (hwf : WFFrom 0 c) (hX : Xcount c = 0) {i j : Nat}
    (hij : i ≠ j) (e : Bool) (hcomp : ∀ x, circuitOutput c x = xor (xor (x i) (x j)) e) :
    3 ≤ c.length := by
  have hpos : 0 < c.length := by
    apply Classical.byContradiction
    intro h
    have hc : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨x, hx⟩ := xor_not_const hij e false
    apply hx
    rw [← hcomp x, hc]
    rfl
  have := xor_gate_pos hwf hX hij (c.length - 1) (by omega) e (fun x => by
    rw [← output_eq_getD_last c x hpos]
    exact hcomp x)
  omega

/-- If no gate reads input `k`, fixing it changes nothing. -/
theorem fixInput_eq_self {c : Circuit} {k : Nat} (b : Bool)
    (hno : ∀ gd ∈ c, gd.lhs ≠ .inp k ∧ gd.rhs ≠ .inp k) : fixInput k b c = c := by
  have hw : ∀ w : Wire, w ≠ .inp k → fixInputWire k b w = w := by
    intro w hw
    cases w with
    | inp i =>
        simp only [fixInputWire]
        split
        · rename_i h
          exact absurd (h ▸ rfl) hw
        · rfl
    | gate g => rfl
    | const c0 => rfl
  unfold fixInput
  revert hno
  induction c with
  | nil => intro _; rfl
  | cons gd rest ih =>
      intro hno
      obtain ⟨hl, hr⟩ := hno gd List.mem_cons_self
      have hg : fixInputGate k b gd = gd := by
        unfold fixInputGate
        rw [hw _ hl, hw _ hr]
      rw [List.map_cons, hg, ih (fun g hg => hno g (List.mem_cons_of_mem _ hg))]

/-- **An input the output depends on is read by some gate.** -/
theorem reader_of_dep {c : Circuit} {F : (Nat → Bool) → Bool}
    (hcomp : ∀ x, circuitOutput c x = F x) {k : Nat} (x0 : Nat → Bool)
    (hdep : F (upd x0 k true) ≠ F (upd x0 k false)) :
    ∃ t, t < c.length ∧ ((c.getD t GATE_DEFAULT).lhs = .inp k ∨
      (c.getD t GATE_DEFAULT).rhs = .inp k) := by
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ gd ∈ c, gd.lhs ≠ .inp k ∧ gd.rhs ≠ .inp k := by
    intro gd hgd
    obtain ⟨t, ht, rfl⟩ := KnuthCritical.exists_index_of_mem hgd
    exact ⟨fun h => hno ⟨t, ht, Or.inl h⟩, fun h => hno ⟨t, ht, Or.inr h⟩⟩
  apply hdep
  rw [← hcomp, ← hcomp, ← circuitOutput_fixInput, ← circuitOutput_fixInput,
    fixInput_eq_self true hno', fixInput_eq_self false hno']

/-- **One fixation step in the AND basis.** -/
theorem fix_step {c : Circuit} (hwf : WFFrom 0 c) (hX : Xcount c = 0)
    {F : (Nat → Bool) → Bool} (hcomp : ∀ x, circuitOutput c x = F x) (k : Nat) (b : Bool)
    (hnc : ∀ bb : Bool, ∃ x, F (upd x k b) ≠ bb)
    (hnp : ∀ (i : Nat) (s : Bool), ∃ x, F (upd x k b) ≠ xor (x i) s)
    (S : List Nat) (hnd : S.Nodup) (hS : ∀ q ∈ S, q < c.length ∧ DegenAllX (fixInput k b c) q) :
    ∃ d : Circuit, WFFrom 0 d ∧ Xcount d = 0 ∧ (∀ x, circuitOutput d x = F (upd x k b)) ∧
      d.length + S.length ≤ c.length := by
  obtain ⟨d, hdwf, hdcomp, hdlen, _, hdX, _⟩ :=
    KnuthShortenTrack.shorten_tracked_AX (F := fun x => F (upd x k b)) hnc hnp
      (WFFrom_fixInput 0 k b c hwf) (fun x => by rw [circuitOutput_fixInput, hcomp]) hnd
      (fun q hq => ⟨by rw [fixInput_length]; exact (hS q hq).1, (hS q hq).2⟩)
  refine ⟨d, hdwf, ?_, hdcomp, by rw [fixInput_length] at hdlen; exact hdlen⟩
  rw [Xcount_fixInput, hX] at hdX
  omega

end KnuthU2
