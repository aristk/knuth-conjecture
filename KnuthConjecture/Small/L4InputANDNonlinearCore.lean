import KnuthConjecture.Small.L4InputANDNonlinearTools
import KnuthConjecture.Small.L4R4ThreeLeafXcountExact
import KnuthConjecture.Small.L4SmallSpectrum30TriangleBridges

set_option autoImplicit false
namespace L4InputANDNonlinearCore
open L4Canonical
open L4Structural
open L4Parity
open L4R3ReplaceGateAt
open L4R3RestrictionBridge
open L4R3CascadeLength
open L4R3Antichain
open L4R3RestrictionCounts
open L4R3RestrictionFullCounts
open L4R3Eliminate3Counts
open L4R4TwoInputBranchingXor
open L4R4ConeANDResidualClosed
open L4GraphReducedMinimal
open L4ActualGraphCounts
open L4SixGateActualSlack
open L4FormulaUnrollBridge
open L4InputANDXorConsumerForcedThird
open R1Star
open CircuitAffine
open CircuitShortenMany
open L4InputANDNonlinearTools

theorem evalGate_andLike_swap (a b d u v : Bool) :
    evalGate (.andLike a b d) u v = evalGate (.andLike b a d) v u := by
  cases a <;> cases b <;> cases d <;> cases u <;> cases v <;> rfl

theorem evalGate_andLike_blocked (a b d v : Bool) :
    evalGate (.andLike a b d) a v = d := by
  cases a <;> cases b <;> cases d <;> cases v <;> rfl

theorem evalGate_andLike_pass (a b d v : Bool) :
    evalGate (.andLike a b d) (!a) v = xor (xor v b) d := by
  cases a <;> cases b <;> cases d <;> cases v <;> rfl

theorem getD_get (c : Circuit) {q : Nat} (hq : q < c.length) :
    c.getD q GATE_DEFAULT = c.get ⟨q, hq⟩ :=
  getD_eq_get_of_lt c q hq GATE_DEFAULT

theorem fixInput_getD (c : Circuit) (t : Nat) (b : Bool) {q : Nat} (hq : q < c.length) :
    (fixInput t b c).getD q GATE_DEFAULT = fixInputGate t b (c.getD q GATE_DEFAULT) := by
  have hq' : q < (fixInput t b c).length := by simpa using hq
  rw [getD_get _ hq', getD_get c hq]
  simp [fixInput]

theorem reads_get_of_getD (c : Circuit) {q : Nat} (hq : q < c.length) {w : Wire}
    (h : (c.getD q GATE_DEFAULT).lhs = w ∨ (c.getD q GATE_DEFAULT).rhs = w) :
    (c.get ⟨q, hq⟩).lhs = w ∨ (c.get ⟨q, hq⟩).rhs = w := by
  rw [← getD_get c hq]
  exact h

theorem fixInputWire_gate (t : Nat) (b : Bool) (m : Nat) :
    fixInputWire t b (Wire.gate m) = Wire.gate m := rfl

theorem fixInputWire_self (t : Nat) (b : Bool) :
    fixInputWire t b (Wire.inp t) = Wire.const b := by
  simp [fixInputWire]

theorem fixInputGate_eq_of_ne (t : Nat) (b : Bool) (gd : GateDef)
    (hl : gd.lhs ≠ Wire.inp t) (hr : gd.rhs ≠ Wire.inp t) :
    fixInputGate t b gd = gd := by
  have h : ∀ w : Wire, w ≠ Wire.inp t → fixInputWire t b w = w := by
    intro w hw
    cases w with
    | inp m =>
        have hm : m ≠ t := fun h => hw (h ▸ rfl)
        simp [fixInputWire, hm]
    | gate m => rfl
    | const d => rfl
  unfold fixInputGate
  rw [h _ hl, h _ hr]

theorem hmin_of (c : Circuit) (hcan : Canonical40 c) :
    LengthMinimalFor (MOD 3 0 4) c :=
  lengthMinimalFor_of_sixGateMOD3_4 0 (by omega) c hcan.1

theorem hred_of (c : Circuit) (hcan : Canonical40 c) : GraphReduced 4 c :=
  graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1

theorem sources_of (c : Circuit) (hcan : Canonical40 c) {q : Nat} (hq : q < c.length) :
    Source4Before q (c.getD q GATE_DEFAULT).lhs ∧
    Source4Before q (c.getD q GATE_DEFAULT).rhs ∧
    (c.getD q GATE_DEFAULT).lhs ≠ (c.getD q GATE_DEFAULT).rhs :=
  graphReduced4_sources_valid_distinct c hcan.1.1 (hred_of c hcan) hq

/-- A reader of a gate exists below the output. -/
theorem exists_reader (c : Circuit) (hcan : Canonical40 c) {q : Nat}
    (hint : q + 1 < c.length) :
    ∃ r, r < c.length ∧
      ((c.getD r GATE_DEFAULT).lhs = Wire.gate q ∨
        (c.getD r GATE_DEFAULT).rhs = Wire.gate q) :=
  exists_gate_consumer_of_outDeg_pos c ((hred_of c hcan).gates_live q hint)

/-- The output of a restriction `x_t := 0` is not constant. -/
theorem restricted_output_not_const (c : Circuit) (hcan : Canonical40 c)
    {t u : Nat} (ht : t < 4) (hu : u < 4) (htu : t ≠ u) (κ : Bool)
    (h : ∀ x, circuitOutput (fixInput t false c) x = κ) : False := by
  have h0 := h (fun _ => false)
  have h1 := h (upd (fun _ => false) u true)
  rw [fixInput_correct_allX, hcan.1.2.1] at h0 h1
  have hz : upd (fun _ : Nat => false) t false = fun _ => false := by
    funext m; simp [upd]
  have hz1 : upd (upd (fun _ : Nat => false) u true) t false =
      upd (fun _ => false) u true := by
    funext m
    by_cases hm : m = t
    · subst hm; simp [upd, htu]
    · simp [upd, hm]
  rw [hz] at h0
  rw [hz1] at h1
  have hp := popcount_upd_true 4 u hu (fun _ => false) rfl
  rw [popcount_zero] at hp
  unfold MOD at h0 h1
  rw [popcount_zero] at h0
  rw [hp] at h1
  rw [← h1] at h0
  simp at h0

/-- A constant last gate contradicts the restriction `x_t := 0`. -/
theorem restricted_last_not_const (c : Circuit) (hcan : Canonical40 c)
    {t u q : Nat} (ht : t < 4) (hu : u < 4) (htu : t ≠ u)
    (hlast : q + 1 = c.length) (κ : Bool)
    (hq : ∀ x, gateValue (fixInput t false c) x q = κ) : False := by
  apply restricted_output_not_const c hcan ht hu htu κ
  intro x
  have hpos : 0 < (fixInput t false c).length := by simp; omega
  rw [CircuitTwoBadBridge.circuitOutput_eq_gateValue_last _ x hpos]
  have : (fixInput t false c).length - 1 = q := by simp; omega
  rw [this, hq x]

structure Core (c : Circuit) where
  p : Nat
  H : Nat
  i : Nat
  j : Nat
  Ei : Nat
  Ej : Nat
  cc : Bool
  hc : Bool
  hv : Bool
  c2 : Bool
  ai : Bool
  aj : Bool
  V : Wire
  hi : i < 4
  hj : j < 4
  hij : i ≠ j
  hp : p < c.length
  hH : H < c.length
  hpH : p < H
  hpInt : p + 1 < c.length
  hpfn : (c.getD p GATE_DEFAULT).fn = .andLike false false cc
  hpL : (c.getD p GATE_DEFAULT).lhs = .inp i
  hpR : (c.getD p GATE_DEFAULT).rhs = .inp j
  hHfn : (c.getD H GATE_DEFAULT).fn = .andLike
    (if (c.getD H GATE_DEFAULT).lhs = .gate p then hc else hv)
    (if (c.getD H GATE_DEFAULT).lhs = .gate p then hv else hc) c2
  hHops : ((c.getD H GATE_DEFAULT).lhs = .gate p ∧ (c.getD H GATE_DEFAULT).rhs = V) ∨
    ((c.getD H GATE_DEFAULT).lhs = V ∧ (c.getD H GATE_DEFAULT).rhs = .gate p)
  hHonly : ∀ q, q < c.length → refsGateB (c.getD q GATE_DEFAULT) p = true → q = H
  hVsrc : Source4Before H V
  hVp : V ≠ .gate p
  hVi : V ≠ .inp i
  hVj : V ≠ .inp j
  hdi : inpOutDeg c i = 2
  hdj : inpOutDeg c j = 2
  hEi : Ei < c.length
  hEip : Ei ≠ p
  hEiread : (c.getD Ei GATE_DEFAULT).lhs = .inp i ∨ (c.getD Ei GATE_DEFAULT).rhs = .inp i
  hEifn : (c.getD Ei GATE_DEFAULT).fn = .xorLike ai
  hEj : Ej < c.length
  hEjp : Ej ≠ p
  hEjread : (c.getD Ej GATE_DEFAULT).lhs = .inp j ∨ (c.getD Ej GATE_DEFAULT).rhs = .inp j
  hEjfn : (c.getD Ej GATE_DEFAULT).fn = .xorLike aj

namespace Core
variable {c : Circuit} (K : Core c)

theorem hHread : (c.getD K.H GATE_DEFAULT).lhs = .gate K.p ∨
    (c.getD K.H GATE_DEFAULT).rhs = .gate K.p := by
  rcases K.hHops with h | h
  · exact Or.inl h.1
  · exact Or.inr h.2

theorem hHand : ∃ a b d : Bool, (c.getD K.H GATE_DEFAULT).fn = .andLike a b d :=
  ⟨_, _, _, K.hHfn⟩

theorem hEiH : K.Ei ≠ K.H := by
  intro h
  have h1 := K.hEifn
  rw [h, K.hHfn] at h1
  cases h1

theorem hEjH : K.Ej ≠ K.H := by
  intro h
  have h1 := K.hEjfn
  rw [h, K.hHfn] at h1
  cases h1

theorem hpread_i : (c.getD K.p GATE_DEFAULT).lhs = .inp K.i ∨
    (c.getD K.p GATE_DEFAULT).rhs = .inp K.i := Or.inl K.hpL

theorem hpread_j : (c.getD K.p GATE_DEFAULT).lhs = .inp K.j ∨
    (c.getD K.p GATE_DEFAULT).rhs = .inp K.j := Or.inr K.hpR

/-- The value of `H` in any circuit carrying the same gate `H`. -/
theorem hHval (d : Circuit) (hd : WFFrom 0 d) (hHd : K.H < d.length)
    (hdH : d.getD K.H GATE_DEFAULT = c.getD K.H GATE_DEFAULT) (x : Nat → Bool) :
    gateValue d x K.H =
      evalGate (.andLike K.hc K.hv K.c2) (gateValue d x K.p)
        (getWire x (runCircuitAux x [] d) K.V) := by
  rw [gateValue_self d hd hHd x, hdH, K.hHfn]
  rcases K.hHops with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [ite_eq_left hl, ite_eq_left hl, hl, hr]
    rfl
  · have hne : ¬ (c.getD K.H GATE_DEFAULT).lhs = .gate K.p := by
      rw [hl]; exact K.hVp
    rw [ite_eq_right hne, ite_eq_right hne, hl, hr, evalGate_andLike_swap]
    rfl

/-- The value of `p`. -/
theorem pval (hwf : WFFrom 0 c) (x : Nat → Bool) :
    gateValue c x K.p = evalGate (.andLike false false K.cc) (x K.i) (x K.j) := by
  rw [gateValue_self c hwf K.hp x, K.hpfn, K.hpL, K.hpR]
  rfl

end Core

/-- A blocking value `1` would leave `MOD 3 2 3` in three gates. -/
theorem blocked_true_three_impossible (c : Circuit) (hcan : Canonical40 c)
    {t p H E : Nat} (ht : t < 4)
    (hblock : BlockedDirectAndAt c t p true)
    (hH : H < c.length)
    (hHread : (c.getD H GATE_DEFAULT).lhs = .gate p ∨ (c.getD H GATE_DEFAULT).rhs = .gate p)
    (hE : E < c.length)
    (hEread : (c.getD E GATE_DEFAULT).lhs = .inp t ∨ (c.getD E GATE_DEFAULT).rhs = .inp t)
    (hpH : p ≠ H) (hpE : p ≠ E) (hHE : H ≠ E) : False := by
  have hwf := hcan.1.1
  let fixed := fixInput t true c
  have hwfF : WFFrom 0 fixed := WFFrom_fixInput 0 t true c hwf
  have hp : p < c.length := hblock.1
  obtain ⟨out, hout⟩ := blockedDirectAnd_constant_after_fix c hwf hblock
  have hHF : H < fixed.length := by simpa [fixed] using hH
  have hreadF : ReadsGateAt fixed H p := fixInput_preserves_gate_read c t true hH hHread
  have hdegH : DegenAllX fixed H :=
    cascade_degenAllX fixed hwfF p out hout H hHF (reads_get_of_getD fixed hHF hreadF)
  have hdegE : DegenAllX fixed E :=
    fixInput_degenAllX t true c hwf E hE (reads_get_of_getD c hE hEread)
  have hdegP : DegenAllX fixed p := Or.inl ⟨out, hout⟩
  have hle := restrict_true_kill_le_two hcan.1 ht [p, H, E]
    (by simp [hpH, hpE, hHE]) (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨hp, hdegP⟩
      · exact ⟨hH, hdegH⟩
      · exact ⟨hE, hdegE⟩)
  simp at hle

theorem exists_core (c : Circuit) (hcan : Canonical40 c)
    (hnl : HasInputANDNonlinearOnly c) : Nonempty (Core c) := by
  have hwf := hcan.1.1
  obtain ⟨p, hp, a, b, cc, i, j, hfn, hL, hR, hno⟩ := hnl
  have hfnD : (c.getD p GATE_DEFAULT).fn = .andLike a b cc := by rw [getD_get c hp]; exact hfn
  have hLD : (c.getD p GATE_DEFAULT).lhs = .inp i := by rw [getD_get c hp]; exact hL
  have hRD : (c.getD p GATE_DEFAULT).rhs = .inp j := by rw [getD_get c hp]; exact hR
  obtain ⟨sL, sR, sne⟩ := sources_of c hcan hp
  rw [hLD] at sL
  rw [hRD] at sR
  rw [hLD, hRD] at sne
  have hi : i < 4 := by cases sL with | inp _ h => exact h
  have hj : j < 4 := by cases sR with | inp _ h => exact h
  have hij : i ≠ j := fun h => sne (h ▸ rfl)
  have hpInt : p + 1 < c.length :=
    canonical40_direct_and_not_output c hcan hi ⟨hp, a, b, cc, hfnD, Or.inl hLD⟩
  obtain ⟨H, hH, hHread, hHuniq⟩ :=
    canonical40_internal_and_has_unique_consumer c hcan hpInt hfnD
  have hHonly : ∀ q, q < c.length → refsGateB (c.getD q GATE_DEFAULT) p = true → q = H :=
    fun q hq hr => hHuniq q hq (reads_of_refsGateB hr)
  have hpH : p < H := lt_of_reads_gate c hwf hH hHread
  have hdi := canonical40_direct_and_left_degree_two c hcan hp hi hj hij hfnD hLD hRD
  have hdj := canonical40_direct_and_right_degree_two c hcan hp hi hj hij hfnD hLD hRD
  obtain ⟨Ei, hEi, hEip, hEiread⟩ := second_input_reader_of_degree_two c hdi hp (Or.inl hLD)
  obtain ⟨Ej, hEj, hEjp, hEjread⟩ := second_input_reader_of_degree_two c hdj hp (Or.inr hRD)
  obtain ⟨ai, hEifn⟩ := second_reader_is_xor c hcan hi hp hEi hEip hfnD (Or.inl hLD) hEiread
  obtain ⟨aj, hEjfn⟩ := second_reader_is_xor c hcan hj hp hEj hEjp hfnD (Or.inr hRD) hEjread
  -- `H` is an AND gate
  have hHrefs : refsGateB (c.get ⟨H, hH⟩) p = true := by
    rw [← getD_get c hH]
    exact (refsGateB_true_iff_reads _ p).2 hHread
  have hHnx := hno H hH hHrefs
  obtain ⟨a2, b2, c2, hHfnD⟩ : ∃ a2 b2 c2 : Bool,
      (c.getD H GATE_DEFAULT).fn = .andLike a2 b2 c2 := by
    cases hf : (c.getD H GATE_DEFAULT).fn with
    | xorLike a2 =>
        exact absurd (by rw [← getD_get c hH]; exact hf) (hHnx a2)
    | andLike a2 b2 c2 => exact ⟨a2, b2, c2, rfl⟩
  have hEiH : Ei ≠ H := by
    intro h; rw [h, hHfnD] at hEifn; cases hEifn
  have hEjH : Ej ≠ H := by
    intro h; rw [h, hHfnD] at hEjfn; cases hEjfn
  -- both blocking values are `0`
  cases a with
  | true =>
      exact False.elim (blocked_true_three_impossible c hcan hi
        ⟨hp, true, b, cc, hfnD, Or.inl ⟨hLD, rfl⟩⟩ hH hHread hEi hEiread
        (by omega) (Ne.symm hEip) (Ne.symm hEiH))
  | false =>
  cases b with
  | true =>
      exact False.elim (blocked_true_three_impossible c hcan hj
        ⟨hp, false, true, cc, hfnD, Or.inr ⟨hRD, rfl⟩⟩ hH hHread hEj hEjread
        (by omega) (Ne.symm hEjp) (Ne.symm hEjH))
  | false =>
  -- the other operand `V` of `H`
  obtain ⟨sHL, sHR, sHne⟩ := sources_of c hcan hH
  have hnotI : ∀ w : Wire, ((c.getD H GATE_DEFAULT).lhs = w ∨ (c.getD H GATE_DEFAULT).rhs = w) →
      w ≠ .inp i := by
    intro w hw hwi
    subst hwi
    rcases reader_eq_of_deg_two c hdi hp hEi hH (Ne.symm hEip) (Or.inl hLD) hEiread hw with h | h
    · omega
    · exact hEiH h.symm
  have hnotJ : ∀ w : Wire, ((c.getD H GATE_DEFAULT).lhs = w ∨ (c.getD H GATE_DEFAULT).rhs = w) →
      w ≠ .inp j := by
    intro w hw hwj
    subst hwj
    rcases reader_eq_of_deg_two c hdj hp hEj hH (Ne.symm hEjp) (Or.inr hRD) hEjread hw with h | h
    · omega
    · exact hEjH h.symm
  rcases hHread with hl | hr
  · have hVp : (c.getD H GATE_DEFAULT).rhs ≠ .gate p := fun h => sHne (hl.trans h.symm)
    have hHfn' : (c.getD H GATE_DEFAULT).fn = .andLike
        (if (c.getD H GATE_DEFAULT).lhs = .gate p then a2 else b2)
        (if (c.getD H GATE_DEFAULT).lhs = .gate p then b2 else a2) c2 := by
      rw [ite_eq_left hl, ite_eq_left hl]; exact hHfnD
    exact ⟨{
      p := p
      H := H
      i := i
      j := j
      Ei := Ei
      Ej := Ej
      cc := cc
      hc := a2
      hv := b2
      c2 := c2
      ai := ai
      aj := aj
      V := (c.getD H GATE_DEFAULT).rhs
      hi := hi
      hj := hj
      hij := hij
      hp := hp
      hH := hH
      hpH := hpH
      hpInt := hpInt
      hpfn := hfnD
      hpL := hLD
      hpR := hRD
      hHfn := hHfn'
      hHops := Or.inl ⟨hl, rfl⟩
      hHonly := hHonly
      hVsrc := sHR
      hVp := hVp
      hVi := hnotI _ (Or.inr rfl)
      hVj := hnotJ _ (Or.inr rfl)
      hdi := hdi
      hdj := hdj
      hEi := hEi
      hEip := hEip
      hEiread := hEiread
      hEifn := hEifn
      hEj := hEj
      hEjp := hEjp
      hEjread := hEjread
      hEjfn := hEjfn }⟩
  · have hlne : (c.getD H GATE_DEFAULT).lhs ≠ .gate p := fun h => sHne (h.trans hr.symm)
    have hHfn' : (c.getD H GATE_DEFAULT).fn = .andLike
        (if (c.getD H GATE_DEFAULT).lhs = .gate p then b2 else a2)
        (if (c.getD H GATE_DEFAULT).lhs = .gate p then a2 else b2) c2 := by
      rw [ite_eq_right hlne, ite_eq_right hlne]; exact hHfnD
    exact ⟨{
      p := p
      H := H
      i := i
      j := j
      Ei := Ei
      Ej := Ej
      cc := cc
      hc := b2
      hv := a2
      c2 := c2
      ai := ai
      aj := aj
      V := (c.getD H GATE_DEFAULT).lhs
      hi := hi
      hj := hj
      hij := hij
      hp := hp
      hH := hH
      hpH := hpH
      hpInt := hpInt
      hpfn := hfnD
      hpL := hLD
      hpR := hRD
      hHfn := hHfn'
      hHops := Or.inr ⟨rfl, hr⟩
      hHonly := hHonly
      hVsrc := sHL
      hVp := hlne
      hVi := hnotI _ (Or.inl rfl)
      hVj := hnotJ _ (Or.inl rfl)
      hdi := hdi
      hdj := hdj
      hEi := hEi
      hEip := hEip
      hEiread := hEiread
      hEifn := hEifn
      hEj := hEj
      hEjp := hEjp
      hEjread := hEjread
      hEjfn := hEjfn }⟩

namespace Core
variable {c : Circuit} (K : Core c)

theorem H_ne_inp {t : Nat} (ht : K.V ≠ .inp t) :
    (c.getD K.H GATE_DEFAULT).lhs ≠ .inp t ∧ (c.getD K.H GATE_DEFAULT).rhs ≠ .inp t := by
  rcases K.hHops with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [hl, hr]; exact ⟨by simp, ht⟩
  · rw [hl, hr]; exact ⟨ht, by simp⟩

theorem fixed_H (t : Nat) (b : Bool) (ht : K.V ≠ .inp t) :
    (fixInput t b c).getD K.H GATE_DEFAULT = c.getD K.H GATE_DEFAULT := by
  rw [fixInput_getD c t b K.hH]
  exact fixInputGate_eq_of_ne t b _ (K.H_ne_inp ht).1 (K.H_ne_inp ht).2

/-- After `x_i := 0`, the input-AND carries its blocked value. -/
theorem fixed_pval (hwf : WFFrom 0 c) (x : Nat → Bool) :
    gateValue (fixInput K.i false c) x K.p = K.cc := by
  have hwfF := WFFrom_fixInput 0 K.i false c hwf
  have hpF : K.p < (fixInput K.i false c).length := by simpa using K.hp
  rw [gateValue_self _ hwfF hpF x, fixInput_getD c K.i false K.hp]
  simp only [fixInputGate, K.hpfn, K.hpL, fixInputWire_self]
  exact evalGate_andLike_blocked false false K.cc _

end Core

/-- **Case B1.**  If the blocked value of `p` also blocks `H`, then
`x_i := 0` kills four gates. -/
theorem core_B1_impossible (c : Circuit) (hcan : Canonical40 c) (K : Core c)
    (hB1 : K.hc = K.cc) : False := by
  have hwf := hcan.1.1
  let fixed := fixInput K.i false c
  have hwfF : WFFrom 0 fixed := WFFrom_fixInput 0 K.i false c hwf
  have hlenF : fixed.length = c.length := fixInput_length K.i false c
  have hpc := K.fixed_pval hwf
  have hHc : ∀ x, gateValue fixed x K.H = K.c2 := by
    intro x
    rw [K.hHval fixed hwfF (by rw [hlenF]; exact K.hH) (K.fixed_H K.i false K.hVi) x,
      hpc x, ← hB1, evalGate_andLike_blocked]
  by_cases hlastH : K.H + 1 = c.length
  · exact restricted_last_not_const c hcan K.hi K.hj K.hij hlastH K.c2 hHc
  have hHint : K.H + 1 < c.length := by have := K.hH; omega
  obtain ⟨R, hR, hRread⟩ := exists_reader c hcan hHint
  have hHR : K.H < R := lt_of_reads_gate c hwf hR hRread
  have hRF : R < fixed.length := by rw [hlenF]; exact hR
  have hdegR : DegenAllX fixed R :=
    cascade_degenAllX fixed hwfF K.H K.c2 hHc R hRF
      (reads_get_of_getD fixed hRF (fixInput_preserves_gate_read c K.i false hR hRread))
  have hdegP : DegenAllX fixed K.p := Or.inl ⟨K.cc, hpc⟩
  have hdegH : DegenAllX fixed K.H := Or.inl ⟨K.c2, hHc⟩
  have hdegE : DegenAllX fixed K.Ei :=
    fixInput_degenAllX K.i false c hwf K.Ei K.hEi (reads_get_of_getD c K.hEi K.hEiread)
  have hpH := K.hpH
  have hEip := K.hEip
  have hEiH := K.hEiH
  by_cases hRE : R = K.Ei
  · -- `R` reads `H` and `x_i`: both operands are constant after the fix
    have hEi' := K.hEiread
    rw [← hRE] at hEi'
    have hRgD := fixInput_getD c K.i false hR
    obtain ⟨κR, hκR⟩ : ∃ κ, ∀ x, gateValue fixed x R = κ := by
      rcases hRread with h1 | h1 <;> rcases hEi' with h2 | h2
      · rw [h1] at h2; cases h2
      · refine ⟨_, gate_const_of_operands_const fixed hwfF hRF K.c2 false ?_ ?_⟩
        · intro x
          rw [hRgD]
          simp only [fixInputGate]
          rw [h1, fixInputWire_gate]
          exact hHc x
        · intro x
          rw [hRgD]
          simp only [fixInputGate]
          rw [h2, fixInputWire_self]
          rfl
      · refine ⟨_, gate_const_of_operands_const fixed hwfF hRF false K.c2 ?_ ?_⟩
        · intro x
          rw [hRgD]
          simp only [fixInputGate]
          rw [h2, fixInputWire_self]
          rfl
        · intro x
          rw [hRgD]
          simp only [fixInputGate]
          rw [h1, fixInputWire_gate]
          exact hHc x
      · rw [h1] at h2; cases h2
    by_cases hlastR : R + 1 = c.length
    · exact restricted_last_not_const c hcan K.hi K.hj K.hij hlastR κR hκR
    have hRint : R + 1 < c.length := by omega
    obtain ⟨M, hM, hMread⟩ := exists_reader c hcan hRint
    have hRM : R < M := lt_of_reads_gate c hwf hM hMread
    have hMF : M < fixed.length := by rw [hlenF]; exact hM
    have hdegM : DegenAllX fixed M :=
      cascade_degenAllX fixed hwfF R κR hκR M hMF
        (reads_get_of_getD fixed hMF (fixInput_preserves_gate_read c K.i false hM hMread))
    have hle := restrict_false_kill_le_three hcan.1 K.hi [K.p, K.H, R, M]
      (by simp; omega) (by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨K.hp, hdegP⟩
        · exact ⟨K.hH, hdegH⟩
        · exact ⟨hR, hdegR⟩
        · exact ⟨hM, hdegM⟩)
    simp at hle
  · have hle := restrict_false_kill_le_three hcan.1 K.hi [K.p, K.H, R, K.Ei]
      (by simp; omega) (by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨K.hp, hdegP⟩
        · exact ⟨K.hH, hdegH⟩
        · exact ⟨hR, hdegR⟩
        · exact ⟨K.hEi, hdegE⟩)
    simp at hle

/-- A common XOR reader of `x_u, x_v` is impossible next to an input-AND on
the same pair: the merge `x_v := x_u` kills the AND, the XOR and its
reader. -/
theorem merge_xor_pair_impossible (c : Circuit) (hcan : Canonical40 c)
    {u v E p : Nat} (hu : u < 4) (hv : v < 4) (huv : u ≠ v)
    (hE : E < c.length) {a : Bool}
    (hEfn : (c.getD E GATE_DEFAULT).fn = .xorLike a)
    (hEL : (c.getD E GATE_DEFAULT).lhs = .inp u)
    (hER : (c.getD E GATE_DEFAULT).rhs = .inp v)
    (hp : p < c.length) (hpE : p ≠ E)
    (hpL : (c.getD p GATE_DEFAULT).lhs = .inp u ∨ (c.getD p GATE_DEFAULT).lhs = .inp v)
    (hpR : (c.getD p GATE_DEFAULT).rhs = .inp u ∨ (c.getD p GATE_DEFAULT).rhs = .inp v) :
    False := by
  have hwf := hcan.1.1
  let m := mergeCircuit u v c
  have hwfM : WFFrom 0 m := WFFrom_mergeCircuit u v c hwf
  have hlenM : m.length = c.length := mergeCircuit_length u v c
  obtain ⟨b, hb⟩ := mergeCircuit_xor_const u v c hwf hE hEfn hEL hER
  have hdegE : DegenAllX m E := Or.inl ⟨b, hb⟩
  have hpM : p < m.length := by rw [hlenM]; exact hp
  have hdegP : DegenAllX m p := by
    apply duplicate_operand_degenAllX hwfM hpM
    rw [mergeCircuit_get u v c p hp hpM]
    show relabelWire (mergeMap u v) (c.get ⟨p, hp⟩).lhs =
      relabelWire (mergeMap u v) (c.get ⟨p, hp⟩).rhs
    rw [← getD_get c hp]
    have hmu : mergeMap u v u = 0 := by simp [mergeMap]
    have hmv : mergeMap u v v = 0 := by simp [mergeMap]
    rcases hpL with h1 | h1 <;> rcases hpR with h2 | h2 <;>
      rw [h1, h2] <;> simp [relabelWire, hmu, hmv]
  by_cases hlastE : E + 1 = c.length
  · have hpos : 0 < m.length := by omega
    obtain ⟨x, hx⟩ := mod313_not_const b
    apply hx
    rw [← mergeCircuit_computes u v hu hv huv c hcan.1.2.1 x,
      CircuitTwoBadBridge.circuitOutput_eq_gateValue_last m x hpos]
    have : m.length - 1 = E := by omega
    rw [this]
    exact hb x
  have hEint : E + 1 < c.length := by omega
  obtain ⟨R, hR, hRread⟩ := exists_reader c hcan hEint
  have hRM : R < m.length := by rw [hlenM]; exact hR
  have hdegR : DegenAllX m R :=
    cascade_degenAllX m hwfM E b hb R hRM (mergeCircuit_reads_gate u v c hR hRM hRread)
  have hER' : E < R := lt_of_reads_gate c hcan.1.1 hR hRread
  have hRp : R ≠ p := by
    intro h
    subst h
    rcases hRread with h | h
    · rcases hpL with h1 | h1 <;> rw [h1] at h <;> cases h
    · rcases hpR with h1 | h1 <;> rw [h1] at h <;> cases h
  have hle := merge_kill_le_two hcan.1 hu hv huv [p, E, R]
    (by simp; omega) (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨hp, hdegP⟩
      · exact ⟨hE, hdegE⟩
      · exact ⟨hR, hdegR⟩)
  simp at hle

theorem core_Ei_ne_Ej (c : Circuit) (hcan : Canonical40 c) (K : Core c) :
    K.Ei ≠ K.Ej := by
  intro h
  have hEj' := K.hEjread
  rw [← h] at hEj'
  rcases K.hEiread with h1 | h1 <;> rcases hEj' with h2 | h2
  · exact absurd (h1.symm.trans h2) (fun h => K.hij (Wire.inp.inj h))
  · exact merge_xor_pair_impossible c hcan K.hi K.hj K.hij K.hEi K.hEifn h1 h2 K.hp
      (Ne.symm K.hEip) (Or.inl K.hpL) (Or.inr K.hpR)
  · exact merge_xor_pair_impossible c hcan K.hj K.hi (Ne.symm K.hij) K.hEi K.hEifn h2 h1
      K.hp (Ne.symm K.hEip) (Or.inr K.hpL) (Or.inl K.hpR)
  · exact absurd (h1.symm.trans h2) (fun h => K.hij (Wire.inp.inj h))

/-- In case B2 the value of `p` at `x_i = x_j = 1` blocks `H`. -/
theorem core_H_blocked_at_one (c : Circuit) (hcan : Canonical40 c) (K : Core c)
    (hB2 : K.hc ≠ K.cc) (x : Nat → Bool) (hxi : x K.i = true) (hxj : x K.j = true) :
    gateValue c x K.H = K.c2 := by
  have hwf := hcan.1.1
  have hhc : K.hc = !K.cc := by
    revert hB2; cases K.hc <;> cases K.cc <;> simp
  rw [K.hHval c hwf K.hH rfl x, K.pval hwf x, hxi, hxj]
  have : evalGate (.andLike false false K.cc) true true = K.hc := by
    rw [hhc]; cases K.cc <;> rfl
  rw [this, evalGate_andLike_blocked]

theorem core_H_internal (c : Circuit) (hcan : Canonical40 c) (K : Core c)
    (hB2 : K.hc ≠ K.cc) : K.H + 1 < c.length := by
  apply Classical.byContradiction
  intro hnot
  have hlast : K.H + 1 = c.length := by have := K.hH; omega
  obtain ⟨k, l, hk, hl, hki, hkj, hli, hlj, hkl, hpop⟩ := exists_other_two K.hi K.hj K.hij
  have hpos : 0 < c.length := by omega
  have hout : ∀ x, x K.i = true → x K.j = true → MOD 3 0 4 x = K.c2 := by
    intro x hxi hxj
    rw [← hcan.1.2.1 x, CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c x hpos]
    have : c.length - 1 = K.H := by omega
    rw [this]
    exact core_H_blocked_at_one c hcan K hB2 x hxi hxj
  have hne : K.i ≠ K.j := K.hij
  have h0 := hout (pt4 K.i K.j k l true true false false) (pt4_i _ _ _ _) (pt4_j hne _ _ _ _)
  have h1 := hout (pt4 K.i K.j k l true true true false) (pt4_i _ _ _ _) (pt4_j hne _ _ _ _)
  rw [MOD_pt4 hne (Ne.symm hki) (Ne.symm hli) (Ne.symm hkj) (Ne.symm hlj) hkl hpop] at h0 h1
  rw [← h1] at h0
  simp [bn] at h0

/-- The face `x_t := 0` removes the input-AND, its AND reader and the XOR
reader of `x_t`; `SmallSpectrum30` pins the rest, so `A = 3`. -/
theorem acount_three_of_face (c : Circuit) (hcan : Canonical40 c)
    {t p H E : Nat} (ht : t < 4)
    (hblock : BlockedDirectAndAt c t p false)
    {a b cc a2 b2 c2 aE : Bool}
    (hpfn : (c.getD p GATE_DEFAULT).fn = .andLike a b cc)
    (hHfn : (c.getD H GATE_DEFAULT).fn = .andLike a2 b2 c2)
    (hEfn : (c.getD E GATE_DEFAULT).fn = .xorLike aE)
    (hH : H < c.length) (hHread : ReadsGateAt c H p)
    (hE : E < c.length)
    (hEread : (c.getD E GATE_DEFAULT).lhs = .inp t ∨ (c.getD E GATE_DEFAULT).rhs = .inp t)
    (hpH : p < H) (hEp : E ≠ p) (hEH : E ≠ H)
    (hpInt : p + 1 < c.length) (hHint : H + 1 < c.length) (hEint : E + 1 < c.length) :
    Acount c = 3 := by
  have hwf := hcan.1.1
  have hp : p < c.length := hblock.1
  let fixed := fixInput t false c
  have hwfF : WFFrom 0 fixed := WFFrom_fixInput 0 t false c hwf
  have hlenF : fixed.length = c.length := fixInput_length t false c
  obtain ⟨out, hout⟩ := blockedDirectAnd_constant_after_fix c hwf hblock
  have hpF : p < fixed.length := by rw [hlenF]; exact hp
  have hHF : H < fixed.length := by rw [hlenF]; exact hH
  have hEF : E < fixed.length := by rw [hlenF]; exact hE
  have hdegP : DegenAllX fixed p := Or.inl ⟨out, hout⟩
  have hdegH : DegenAllX fixed H :=
    cascade_degenAllX fixed hwfF p out hout H hHF
      (reads_get_of_getD fixed hHF (fixInput_preserves_gate_read c t false hH hHread))
  have hdegE : DegenAllX fixed E :=
    fixInput_degenAllX t false c hwf E hE (reads_get_of_getD c hE hEread)
  obtain ⟨e, heWF, heOut, heLen, heMu⟩ :=
    eliminate3_allX_mu_length fixed hwfF p E H hpH hpF hEF hHF (Ne.symm hEp) hEH
      (by rw [hlenF]; exact hpInt) (by rw [hlenF]; exact hEint) (by rw [hlenF]; exact hHint)
      hdegP hdegE hdegH
  have hw : ∀ q (hq : q < c.length) (hqF : q < fixed.length),
      weight (fixed.get ⟨q, hqF⟩).fn = weight (c.getD q GATE_DEFAULT).fn := by
    intro q hq hqF
    rw [← getD_get fixed hqF, fixInput_getD c t false hq]
    rfl
  rw [hw p hp hpF, hw E hE hEF, hw H hH hHF, hpfn, hEfn, hHfn] at heMu
  let d := dropCircuit4 t e
  have hdWF : WFFrom 0 d := WFFrom_dropCircuit4 0 t e heWF
  have hdLen : d.length = 3 := by
    rw [dropCircuit4_length]
    rw [hlenF, hcan.1.2.2] at heLen
    omega
  have hdComp : ∀ x, circuitOutput d x = MOD 3 0 3 x := by
    intro x
    rw [circuitOutput_dropCircuit4, heOut, ← circuitOutput_dropCircuit4 t fixed x]
    exact restrictCircuit4_false_computes_r0 c hcan.1.2.1 ht x
  have hX := smallSpectrum30 d hdWF hdComp hdLen
  have hpartsD := Xcount_Acount_length d
  have hmuD := mu_eq_weighted d
  have hmuDrop : mu d = mu e := mu_dropCircuit4 t e
  have hmuFix : mu fixed = mu c := mu_fixInput t false c
  have hpartsC := Xcount_Acount_length c
  have hmuC := mu_eq_weighted c
  rw [hcan.1.2.2] at hpartsC
  simp only [weight] at heMu
  omega

theorem core_Acount_three (c : Circuit) (hcan : Canonical40 c) (K : Core c)
    (hB2 : K.hc ≠ K.cc) : Acount c = 3 := by
  have hHint := core_H_internal c hcan K hB2
  obtain ⟨a2, b2, d2, hHf⟩ := K.hHand
  by_cases hEiInt : K.Ei + 1 < c.length
  · exact acount_three_of_face c hcan K.hi
      ⟨K.hp, false, false, K.cc, K.hpfn, Or.inl ⟨K.hpL, rfl⟩⟩ K.hpfn hHf K.hEifn
      K.hH K.hHread K.hEi K.hEiread K.hpH K.hEip K.hEiH K.hpInt hHint hEiInt
  · have hne := core_Ei_ne_Ej c hcan K
    have hEjInt : K.Ej + 1 < c.length := by
      have := K.hEi; have := K.hEj; omega
    exact acount_three_of_face c hcan K.hj
      ⟨K.hp, false, false, K.cc, K.hpfn, Or.inr ⟨K.hpR, rfl⟩⟩ K.hpfn hHf K.hEjfn
      K.hH K.hHread K.hEj K.hEjread K.hpH K.hEjp K.hEjH K.hpInt hHint hEjInt

/-- With `A = 3` there is exactly one AND gate besides `p` and `H`. -/
theorem core_third_and (c : Circuit) (K : Core c) (hA : Acount c = 3) :
    ∃ s, s < c.length ∧ s ≠ K.p ∧ s ≠ K.H ∧
      (∃ a b d : Bool, (c.getD s GATE_DEFAULT).fn = .andLike a b d) ∧
      ∀ q, q < c.length → ∀ a b d : Bool,
        (c.getD q GATE_DEFAULT).fn = .andLike a b d → q = K.p ∨ q = K.H ∨ q = s := by
  let L := (List.range c.length).filter (fun q => L4Parity.isAndGateB (c.getD q GATE_DEFAULT))
  have hLlen : L.length = 3 := by
    rw [← hA]
    exact (L4R4ThreeLeafXcountExact.filter_gen_eq_filter_range GATE_DEFAULT L4Parity.isAndGateB c).symm
  have hnd : L.Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  have hmem : ∀ q, q < c.length → ∀ a b d : Bool,
      (c.getD q GATE_DEFAULT).fn = .andLike a b d → q ∈ L := by
    intro q hq a b d hf
    exact List.mem_filter.2 ⟨List.mem_range.2 hq, by unfold L4Parity.isAndGateB; rw [hf]⟩
  obtain ⟨a2, b2, d2, hHf⟩ := K.hHand
  have hpL := hmem K.p K.hp _ _ _ K.hpfn
  have hHL := hmem K.H K.hH _ _ _ hHf
  have hHne : K.H ≠ K.p := by have := K.hpH; omega
  have hHL' : K.H ∈ L.erase K.p := (List.Nodup.mem_erase_iff hnd).2 ⟨hHne, hHL⟩
  have hnd1 : (L.erase K.p).Nodup := List.Nodup.erase _ hnd
  have hlen2 : ((L.erase K.p).erase K.H).length = 1 := by
    have h1 := List.length_erase_of_mem hpL
    have h2 := List.length_erase_of_mem hHL'
    omega
  have hmem2 : ∀ q, q ∈ (L.erase K.p).erase K.H ↔ q ≠ K.H ∧ q ≠ K.p ∧ q ∈ L := by
    intro q
    rw [List.Nodup.mem_erase_iff hnd1, List.Nodup.mem_erase_iff hnd]
  obtain ⟨s, hs⟩ := List.length_eq_one_iff.1 hlen2
  obtain ⟨hsH, hsp, hsL⟩ := (hmem2 s).1 (by rw [hs]; simp)
  obtain ⟨hsr, hsand⟩ := List.mem_filter.1 hsL
  refine ⟨s, List.mem_range.1 hsr, hsp, hsH, ?_, ?_⟩
  · unfold L4Parity.isAndGateB at hsand
    cases hf : (c.getD s GATE_DEFAULT).fn with
    | xorLike _ => rw [hf] at hsand; cases hsand
    | andLike a b d => exact ⟨a, b, d, rfl⟩
  · intro q hq a b d hf
    by_cases hqp : q = K.p
    · exact Or.inl hqp
    by_cases hqH : q = K.H
    · exact Or.inr (Or.inl hqH)
    have hq2 := (hmem2 q).2 ⟨hqH, hqp, hmem q hq a b d hf⟩
    rw [hs] at hq2
    simp at hq2
    exact Or.inr (Or.inr hq2)

end L4InputANDNonlinearCore
