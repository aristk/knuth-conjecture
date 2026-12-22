import KnuthConjecture.Foundations.GateEliminationTk
import KnuthConjecture.Small.KnuthMixedReaders

set_option autoImplicit false
namespace KnuthConstify
open KnuthMenu KnuthMenuLemmas L4GraphReducedMinimal L4ActualGraphCounts

/-- A gate computing the constant `b` from constant wires. -/
def constGate (b : Bool) : GateDef :=
  { fn := .xorLike b, lhs := .const false, rhs := .const false }

def constify (P : List Nat) (val : Nat → Bool) (c : Circuit) : Circuit :=
  c.mapIdx (fun q gd => if q ∈ P then constGate (val q) else gd)

@[simp] theorem constify_length (P : List Nat) (val : Nat → Bool) (c : Circuit) :
    (constify P val c).length = c.length := by
  simp [constify]

theorem constify_get (P : List Nat) (val : Nat → Bool) (c : Circuit) {q : Nat}
    (hq : q < c.length) :
    (constify P val c).get ⟨q, by simpa using hq⟩ =
      if q ∈ P then constGate (val q) else c.get ⟨q, hq⟩ := by
  simp [constify, List.getElem_mapIdx]

theorem constify_get_mem {P : List Nat} (val : Nat → Bool) (c : Circuit) {q : Nat}
    (hq : q < c.length) (hmem : q ∈ P) :
    (constify P val c).get ⟨q, by simpa using hq⟩ = constGate (val q) := by
  rw [constify_get P val c hq, ite_eq_left hmem]

theorem constify_get_not_mem {P : List Nat} (val : Nat → Bool) (c : Circuit) {q : Nat}
    (hq : q < c.length) (hmem : q ∉ P) :
    (constify P val c).get ⟨q, by simpa using hq⟩ = c.get ⟨q, hq⟩ := by
  rw [constify_get P val c hq, ite_eq_right hmem]

theorem WFFrom_constify (P : List Nat) (val : Nat → Bool) (c : Circuit) (hwf : WFFrom 0 c) :
    WFFrom 0 (constify P val c) := by
  apply WFFrom_of_forall_get
  intro k hk
  have hk' : k < c.length := by simpa using hk
  rw [constify_get P val c hk']
  split
  · exact ⟨trivial, trivial⟩
  · simpa using WFFrom_get 0 c hwf k hk'

/-- Positions whose value survives: outside `P`, or constant with the
prescribed value. -/
def Keep (P : List Nat) (val : Nat → Bool) (c : Circuit) (q : Nat) : Prop :=
  q ∉ P ∨ ∀ x, (runCircuitAux x [] c).getD q false = val q

/-- Admissible `P`: each position is constant with its prescribed value, or
every reader of it lies in `P`. -/
def Admissible (P : List Nat) (val : Nat → Bool) (c : Circuit) : Prop :=
  ∀ p ∈ P, (∀ x, (runCircuitAux x [] c).getD p false = val p) ∨
    ∀ q (hq : q < c.length),
      ((c.get ⟨q, hq⟩).lhs = .gate p ∨ (c.get ⟨q, hq⟩).rhs = .gate p) → q ∈ P

/-- **Values survive at kept positions.** -/
theorem constify_values {P : List Nat} {val : Nat → Bool} {c : Circuit} (hwf : WFFrom 0 c)
    (hP : Admissible P val c) (x : Nat → Bool) :
    ∀ q, q < c.length → Keep P val c q →
      (runCircuitAux x [] (constify P val c)).getD q false =
        (runCircuitAux x [] c).getD q false := by
  have hwf' := WFFrom_constify P val c hwf
  intro q
  induction q using Nat.strongRecOn with
  | _ q ih =>
    intro hq hkeep
    have hq' : q < (constify P val c).length := by simpa using hq
    rw [runCircuitAux_getD_self x _ hwf' q hq']
    by_cases hmem : q ∈ P
    · have hc : ∀ x, (runCircuitAux x [] c).getD q false = val q := by
        rcases hkeep with h | h
        · exact absurd hmem h
        · exact h
      rw [constify_get_mem val c hq hmem, hc x]
      simp [constGate, evalGate, getWire]
    · rw [constify_get_not_mem val c hq hmem, runCircuitAux_getD_self x c hwf q hq]
      have hw : ∀ w : Wire, wireRefOk q w →
          (w = (c.get ⟨q, hq⟩).lhs ∨ w = (c.get ⟨q, hq⟩).rhs) →
          getWire x (runCircuitAux x [] (constify P val c)) w =
            getWire x (runCircuitAux x [] c) w := by
        intro w hok hside
        cases w with
        | inp i => rfl
        | const b => rfl
        | gate j =>
            have hjq : j < q := by simpa [wireRefOk] using hok
            have hkj : Keep P val c j := by
              by_cases hj : j ∈ P
              · rcases hP j hj with hconst | hreaders
                · exact Or.inr hconst
                · exact absurd (hreaders q hq (by
                    rcases hside with h | h
                    · exact Or.inl h.symm
                    · exact Or.inr h.symm)) hmem
              · exact Or.inl hj
            exact ih j hjq (by omega) hkj
      have hok := WFFrom_get 0 c hwf q hq
      simp only [Nat.zero_add] at hok
      rw [hw _ hok.1 (Or.inl rfl), hw _ hok.2 (Or.inr rfl)]

/-- The output survives when the last position is kept. -/
theorem constify_output {P : List Nat} {val : Nat → Bool} {c : Circuit} (hwf : WFFrom 0 c)
    (hP : Admissible P val c) (hpos : 0 < c.length)
    (hlast : Keep P val c (c.length - 1)) (x : Nat → Bool) :
    circuitOutput (constify P val c) x = circuitOutput c x := by
  rw [output_eq_getD_last _ x (by simpa using hpos), output_eq_getD_last c x hpos,
    constify_length]
  exact constify_values hwf hP x _ (by omega) hlast

theorem constify_value_mem {P : List Nat} (val : Nat → Bool) {c : Circuit}
    (hwf : WFFrom 0 c) {q : Nat} (hq : q < c.length) (hmem : q ∈ P) :
    ∀ x, (runCircuitAux x [] (constify P val c)).getD q false = val q := by
  intro x
  rw [runCircuitAux_getD_self x _ (WFFrom_constify P val c hwf) q (by simpa using hq),
    constify_get_mem val c hq hmem]
  simp [constGate, evalGate, getWire]

/-- Every position of `P` is constant after constification. -/
theorem constify_degen_mem {P : List Nat} (val : Nat → Bool) {c : Circuit}
    (hwf : WFFrom 0 c) {q : Nat} (hq : q < c.length) (hmem : q ∈ P) :
    DegenAllX (constify P val c) q :=
  Or.inl ⟨val q, constify_value_mem val hwf hq hmem⟩

/-- A kept gate reading a position of `P` degenerates. -/
theorem constify_degen_reader {P : List Nat} (val : Nat → Bool) {c : Circuit}
    (hwf : WFFrom 0 c) {p q : Nat} (hp : p < c.length) (hmem : p ∈ P)
    (hq : q < c.length) (hq' : q ∉ P)
    (hread : (c.get ⟨q, hq⟩).lhs = .gate p ∨ (c.get ⟨q, hq⟩).rhs = .gate p) :
    DegenAllX (constify P val c) q := by
  apply cascade_degenAllX _ (WFFrom_constify P val c hwf) p (val p)
    (constify_value_mem val hwf hp hmem) q (by simpa using hq)
  rw [constify_get_not_mem val c hq hq']
  exact hread

/-- A kept gate with a constant operand degenerates. -/
theorem constify_degen_const {P : List Nat} (val : Nat → Bool) {c : Circuit}
    (hwf : WFFrom 0 c) {q : Nat} (hq : q < c.length) (hq' : q ∉ P)
    (hconst : (∃ b, (c.get ⟨q, hq⟩).lhs = Wire.const b) ∨
      (∃ b, (c.get ⟨q, hq⟩).rhs = Wire.const b)) :
    DegenAllX (constify P val c) q := by
  apply const_operand_degenAllX (WFFrom_constify P val c hwf) q (by simpa using hq)
  rw [constify_get_not_mem val c hq hq']
  exact hconst

/-- **Shortening through constification.** `P` admissible with the output
kept, and further positions `S` degenerate in the constified circuit: the
target has a circuit shorter by `|P| + |S|`. -/
theorem shorten_constify {F : (Nat → Bool) → Bool}
    (hnc : ∀ b : Bool, ∃ x : Nat → Bool, F x ≠ b)
    (hnp : ∀ (i : Nat) (s : Bool), ∃ x : Nat → Bool, F x ≠ xor (x i) s)
    {c : Circuit} (hwf : WFFrom 0 c) (hcomp : ∀ x, circuitOutput c x = F x)
    (P : List Nat) (val : Nat → Bool) (hP : Admissible P val c)
    (hPlt : ∀ p ∈ P, p < c.length) (hpos : 0 < c.length)
    (hlast : Keep P val c (c.length - 1))
    (S : List Nat) (hnd : (P ++ S).Nodup)
    (hS : ∀ q ∈ S, q < c.length ∧ DegenAllX (constify P val c) q) :
    ∃ d : Circuit, WFFrom 0 d ∧ (∀ x, circuitOutput d x = F x) ∧
      d.length + P.length + S.length ≤ c.length := by
  obtain ⟨d, hdwf, hdcomp, hdlen⟩ := CircuitShortenMany.shorten_many hnc hnp c.length
    (constify P val c) (P ++ S) (WFFrom_constify P val c hwf)
    (fun x => by rw [constify_output hwf hP hpos hlast x, hcomp])
    hnd (fun q hq => by
      rcases List.mem_append.mp hq with hq | hq
      · have hql := hPlt q hq
        exact ⟨hql, by simpa using hql, constify_degen_mem val hwf hql hq⟩
      · obtain ⟨hql, hdg⟩ := hS q hq
        exact ⟨hql, by simpa using hql, hdg⟩)
  refine ⟨d, hdwf, hdcomp, ?_⟩
  simp only [constify_length, List.length_append] at hdlen
  omega

end KnuthConstify
