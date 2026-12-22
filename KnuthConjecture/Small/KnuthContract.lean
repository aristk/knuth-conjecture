import KnuthConjecture.Small.KnuthCrit5

set_option autoImplicit false
namespace KnuthContract
open KnuthMenu L4GraphReducedMinimal L4ActualGraphCounts

/-- Positions below `L` outside `E`. -/
def keep (E : List Nat) (L : Nat) : List Nat :=
  (List.range L).filter (fun g => !(E.contains g))

/-- New index of a position: the number of kept positions below it. -/
def idx (E : List Nat) (g : Nat) : Nat := (keep E g).length

def cwire (N : Nat) (E : List Nat) : Wire → Wire
  | .inp i => .inp i
  | .gate g => if E.contains g then .inp (N + E.idxOf g) else .gate (idx E g)
  | .const b => .const b

def cgate (N : Nat) (E : List Nat) (gd : GateDef) : GateDef :=
  { fn := gd.fn, lhs := cwire N E gd.lhs, rhs := cwire N E gd.rhs }

/-- The first `L` gates of `D`, contracted. -/
def contractUpTo (N : Nat) (E : List Nat) (D : Circuit) (L : Nat) : Circuit :=
  (keep E L).map (fun g => cgate N E (D.getD g GATE_DEFAULT))

def contract (N : Nat) (E : List Nat) (D : Circuit) : Circuit := contractUpTo N E D D.length

theorem getD_app_left {α : Type} (l l' : List α) (d : α) {i : Nat} (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {α : Type} (l l' : List α) (d : α) {i : Nat} (h : l.length ≤ i) :
    (l ++ l').getD i d = l'.getD (i - l.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem keep_zero (E : List Nat) : keep E 0 = [] := rfl

theorem keep_succ (E : List Nat) (L : Nat) :
    keep E (L + 1) = keep E L ++ (if E.contains L then [] else [L]) := by
  unfold keep
  rw [List.range_succ, List.filter_append]
  cases h : E.contains L
  · simp only [List.filter_cons, List.filter_nil, h, Bool.not_false, ite_true, Bool.false_eq_true,
      ite_false]
  · simp only [List.filter_cons, List.filter_nil, h, Bool.not_true, Bool.false_eq_true, ite_false,
      ite_true, List.append_nil]

theorem keep_length_succ (E : List Nat) (L : Nat) :
    (keep E (L + 1)).length = (keep E L).length + (if E.contains L then 0 else 1) := by
  rw [keep_succ]
  cases E.contains L <;> simp

theorem keep_length_mono (E : List Nat) {a : Nat} : ∀ b, a ≤ b → (keep E a).length ≤ (keep E b).length
  | 0, hab => by
      have : a = 0 := by omega
      subst this
      exact Nat.le_refl _
  | b + 1, hab => by
      by_cases h : a = b + 1
      · subst h
        exact Nat.le_refl _
      · have := keep_length_mono E (a := a) b (by omega)
        rw [keep_length_succ]
        split <;> omega

/-- A kept position below `L` has its new index among the first `L` kept positions. -/
theorem idx_lt {E : List Nat} {g L : Nat} (hg : g < L) (hk : E.contains g = false) :
    idx E g < (keep E L).length := by
  have h1 := keep_length_mono E L (show g + 1 ≤ L by omega)
  rw [keep_length_succ, hk] at h1
  unfold idx
  simp only [Bool.false_eq_true, ite_false] at h1
  omega

theorem idx_lt_idx {E : List Nat} {g' g : Nat} (hg : g' < g) (hk : E.contains g' = false) :
    idx E g' < idx E g := idx_lt hg hk

theorem keep_getD {E : List Nat} : ∀ (L g : Nat), g < L → E.contains g = false →
    (keep E L).getD (idx E g) 0 = g
  | 0, g, h, _ => absurd h (Nat.not_lt_zero g)
  | L + 1, g, hg, hk => by
      rw [keep_succ]
      by_cases hgL : g < L
      · rw [getD_app_left _ _ _ (idx_lt hgL hk)]
        exact keep_getD L g hgL hk
      · have hgeq : g = L := by omega
        subst hgeq
        rw [hk]
        simp only [Bool.false_eq_true, ite_false]
        unfold idx
        rw [getD_app_right _ _ _ (Nat.le_refl _), Nat.sub_self]
        rfl

/-- Length count: the kept positions and the positions of `E` below `L` make up `L`. -/
theorem filter_lt_succ (L : Nat) : ∀ E : List Nat, E.Nodup →
    (E.filter (fun g => decide (g < L + 1))).length =
      (E.filter (fun g => decide (g < L))).length + (if E.contains L then 1 else 0)
  | [], _ => by simp
  | a :: E, hnd => by
      obtain ⟨ha, hE⟩ := List.nodup_cons.mp hnd
      have ih := filter_lt_succ L E hE
      rcases Nat.lt_trichotomy a L with h | h | h
      · have h1 : decide (a < L + 1) = true := by simp; omega
        have h2 : decide (a < L) = true := by simp; omega
        have hne : (L == a) = false := by simp; omega
        simp only [List.filter_cons, h1, h2, ite_true, List.length_cons, List.contains_cons, hne,
          Bool.false_or]
        omega
      · subst h
        have h1 : decide (a < a + 1) = true := by simp
        have h2 : decide (a < a) = false := by simp
        have hnot : E.contains a = false := by
          simpa using ha
        simp only [List.filter_cons, h1, h2, ite_true, Bool.false_eq_true, ite_false,
          List.length_cons, List.contains_cons, beq_self_eq_true, Bool.true_or]
        rw [hnot] at ih
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at ih
        omega
      · have h1 : decide (a < L + 1) = false := by simp; omega
        have h2 : decide (a < L) = false := by simp; omega
        have hne : (L == a) = false := by simp; omega
        simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ite_false, List.contains_cons,
          hne, Bool.false_or]
        exact ih

theorem keep_length_add (E : List Nat) (hnd : E.Nodup) :
    ∀ L, (keep E L).length + (E.filter (fun g => decide (g < L))).length = L
  | 0 => by simp [keep]
  | L + 1 => by
      rw [keep_length_succ, filter_lt_succ L E hnd]
      have := keep_length_add E hnd L
      split <;> omega

theorem contractUpTo_succ (N : Nat) (E : List Nat) (D : Circuit) (L : Nat) :
    contractUpTo N E D (L + 1) = contractUpTo N E D L ++
      (if E.contains L then [] else [cgate N E (D.getD L GATE_DEFAULT)]) := by
  unfold contractUpTo
  rw [keep_succ, List.map_append]
  cases E.contains L <;> simp

theorem contractUpTo_length (N : Nat) (E : List Nat) (D : Circuit) (L : Nat) :
    (contractUpTo N E D L).length = (keep E L).length := List.length_map _

theorem contract_length (N : Nat) (E : List Nat) (D : Circuit) (hnd : E.Nodup)
    (hE : ∀ g ∈ E, g < D.length) : (contract N E D).length + E.length = D.length := by
  have h := keep_length_add E hnd D.length
  have hf : E.filter (fun g => decide (g < D.length)) = E :=
    List.filter_eq_self.mpr (fun g hg => by simpa using hE g hg)
  rw [hf] at h
  unfold contract
  rw [contractUpTo_length]
  exact h

theorem contractUpTo_getD (N : Nat) (E : List Nat) (D : Circuit) {g L : Nat} (hg : g < L)
    (hk : E.contains g = false) :
    (contractUpTo N E D L).getD (idx E g) GATE_DEFAULT = cgate N E (D.getD g GATE_DEFAULT) := by
  have hlt := idx_lt hg hk
  have hkg := keep_getD L g hg hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hkg
  unfold contractUpTo
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
  simp only [Option.map_some, Option.getD_some]
  rw [hkg]

theorem contract_getD (N : Nat) (E : List Nat) (D : Circuit) {g : Nat} (hg : g < D.length)
    (hk : E.contains g = false) :
    (contract N E D).getD (idx E g) GATE_DEFAULT = cgate N E (D.getD g GATE_DEFAULT) :=
  contractUpTo_getD N E D hg hk

theorem cwire_ok (N : Nat) (E : List Nat) {L : Nat} (w : Wire) (hw : wireRefOk (0 + L) w) :
    wireRefOk (0 + (keep E L).length) (cwire N E w) := by
  cases w with
  | inp i => simp [cwire, wireRefOk]
  | const b => simp [cwire, wireRefOk]
  | gate g' =>
      simp only [wireRefOk, Nat.zero_add] at hw
      simp only [cwire]
      cases hg' : E.contains g'
      · simp only [Bool.false_eq_true, ite_false, wireRefOk, Nat.zero_add]
        exact idx_lt hw hg'
      · simp [wireRefOk]

theorem contractUpTo_wf (N : Nat) (E : List Nat) {D : Circuit} (hwf : WFFrom 0 D) :
    ∀ L, L ≤ D.length → WFFrom 0 (contractUpTo N E D L)
  | 0, _ => by simp [contractUpTo, keep_zero, WFFrom]
  | L + 1, hL => by
      rw [contractUpTo_succ]
      have ih := contractUpTo_wf N E hwf L (by omega)
      cases h : E.contains L
      · simp only [Bool.false_eq_true, ite_false]
        have hok := L4R3ReplaceGateAt.WFFrom_getD_local 0 D hwf L (by omega)
        apply WFFrom_append_singleton 0 _ _ ih
        · rw [contractUpTo_length]
          exact cwire_ok N E _ hok.1
        · rw [contractUpTo_length]
          exact cwire_ok N E _ hok.2
      · simpa using ih

theorem contract_wf (N : Nat) (E : List Nat) {D : Circuit} (hwf : WFFrom 0 D) :
    WFFrom 0 (contract N E D) :=
  contractUpTo_wf N E hwf D.length (Nat.le_refl _)

/-- **Kept gates keep their values**, at an input agreeing with `x` on the inputs
read by kept gates and carrying the values of the deleted gates. -/
theorem contractUpTo_run (N : Nat) (E : List Nat) {D : Circuit} (hwf : WFFrom 0 D)
    (x y : Nat → Bool)
    (hinp : ∀ g, g < D.length → E.contains g = false → ∀ i,
      ((D.getD g GATE_DEFAULT).lhs = .inp i ∨ (D.getD g GATE_DEFAULT).rhs = .inp i) → y i = x i)
    (hedge : ∀ g, g < D.length → E.contains g = true →
      y (N + E.idxOf g) = (runCircuitAux x [] D).getD g false) :
    ∀ L, L ≤ D.length → ∀ g, g < L → E.contains g = false →
      (runCircuitAux y [] (contractUpTo N E D L)).getD (idx E g) false =
        (runCircuitAux x [] D).getD g false
  | 0, _, g, hg, _ => absurd hg (Nat.not_lt_zero g)
  | L + 1, hL, g, hg, hk => by
      have ih := contractUpTo_run N E hwf x y hinp hedge L (by omega)
      rw [contractUpTo_succ]
      cases hL' : E.contains L
      · simp only [Bool.false_eq_true, ite_false]
        rw [runCircuitAux_snoc, List.nil_append]
        have hlen : (runCircuitAux y [] (contractUpTo N E D L)).length = idx E L := by
          rw [runCircuitAux_length, contractUpTo_length]
          rfl
        by_cases hgL : g < L
        · rw [getD_app_left _ _ _ (by rw [hlen]; exact idx_lt_idx hgL hk)]
          exact ih g hgL hk
        · have hgeq : g = L := by omega
          subst hgeq
          rw [← hlen, getD_app_right _ _ _ (Nat.le_refl _), Nat.sub_self]
          simp only [List.getD_cons_zero]
          have hok := L4R3ReplaceGateAt.WFFrom_getD_local 0 D hwf g (by omega)
          have hw : ∀ w : Wire, wireRefOk (0 + g) w →
              ((D.getD g GATE_DEFAULT).lhs = w ∨ (D.getD g GATE_DEFAULT).rhs = w) →
              getWire y (runCircuitAux y [] (contractUpTo N E D g)) (cwire N E w) =
                getWire x (runCircuitAux x [] D) w := by
            intro w hwok hwg
            cases w with
            | inp i =>
                simp only [cwire, getWire]
                exact hinp g (by omega) hk i hwg
            | const b => rfl
            | gate g' =>
                simp only [wireRefOk, Nat.zero_add] at hwok
                simp only [cwire]
                cases hg' : E.contains g'
                · simp only [Bool.false_eq_true, ite_false, getWire]
                  exact ih g' hwok hg'
                · simp only [ite_true, getWire]
                  exact hedge g' (by omega) hg'
          have hself := runCircuitAux_getD_self x D hwf g (by omega)
          rw [← getD_eq_get_of_lt D g (by omega) GATE_DEFAULT] at hself
          rw [hself]
          show evalGate (D.getD g GATE_DEFAULT).fn
              (getWire y (runCircuitAux y [] (contractUpTo N E D g)) (cwire N E (D.getD g GATE_DEFAULT).lhs))
              (getWire y (runCircuitAux y [] (contractUpTo N E D g)) (cwire N E (D.getD g GATE_DEFAULT).rhs)) = _
          rw [hw _ hok.1 (Or.inl rfl), hw _ hok.2 (Or.inr rfl)]
      · simp only [ite_true, List.append_nil]
        have hgL : g < L := by
          by_cases h : g = L
          · subst h
            rw [hk] at hL'
            cases hL'
          · omega
        exact ih g hgL hk

theorem contract_run (N : Nat) (E : List Nat) {D : Circuit} (hwf : WFFrom 0 D)
    (x y : Nat → Bool)
    (hinp : ∀ g, g < D.length → E.contains g = false → ∀ i,
      ((D.getD g GATE_DEFAULT).lhs = .inp i ∨ (D.getD g GATE_DEFAULT).rhs = .inp i) → y i = x i)
    (hedge : ∀ g, g < D.length → E.contains g = true →
      y (N + E.idxOf g) = (runCircuitAux x [] D).getD g false)
    {g : Nat} (hg : g < D.length) (hk : E.contains g = false) :
    (runCircuitAux y [] (contract N E D)).getD (idx E g) false = (runCircuitAux x [] D).getD g false :=
  contractUpTo_run N E hwf x y hinp hedge D.length (Nat.le_refl _) g hg hk

/-- The last gate, when kept, is the last gate of the contracted circuit. -/
theorem contract_last (N : Nat) (E : List Nat) {D : Circuit} (hpos : 0 < D.length)
    (hlast : E.contains (D.length - 1) = false) :
    (contract N E D).length = idx E (D.length - 1) + 1 := by
  unfold contract
  rw [contractUpTo_length]
  obtain ⟨L, hL⟩ : ∃ L, D.length = L + 1 := ⟨D.length - 1, by omega⟩
  rw [hL, keep_length_succ]
  rw [hL] at hlast
  simp only [Nat.add_sub_cancel] at hlast ⊢
  rw [hlast]
  rfl

/-- **The output is kept** when the last gate is not contracted. -/
theorem contract_output (N : Nat) (E : List Nat) {D : Circuit} (hwf : WFFrom 0 D)
    (hpos : 0 < D.length) (hlast : E.contains (D.length - 1) = false)
    (x y : Nat → Bool)
    (hinp : ∀ g, g < D.length → E.contains g = false → ∀ i,
      ((D.getD g GATE_DEFAULT).lhs = .inp i ∨ (D.getD g GATE_DEFAULT).rhs = .inp i) → y i = x i)
    (hedge : ∀ g, g < D.length → E.contains g = true →
      y (N + E.idxOf g) = (runCircuitAux x [] D).getD g false) :
    circuitOutput (contract N E D) y = circuitOutput D x := by
  have hlenK := contract_last N E hpos hlast
  rw [output_eq_getD_last _ y (by omega), output_eq_getD_last D x hpos, hlenK, Nat.add_sub_cancel]
  exact contract_run N E hwf x y hinp hedge (by omega) hlast

end KnuthContract
