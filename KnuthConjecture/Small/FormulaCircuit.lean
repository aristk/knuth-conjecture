import KnuthConjecture.Small.L4FormulaUnrollBridge
import KnuthConjecture.Foundations.GateEliminationOutputXor

set_option autoImplicit false

/-! # A binary formula with l leaves costs at most l − 1 gates

Compile the two subtrees in succession and append their parent. A
subtree consisting of a variable returns an input wire. Each internal
node contributes exactly one gate, even when two subtrees coincide. -/

namespace L4FormulaUnrollBridge.BFormula

open L4R3ReplaceGateAt

variable {ι : Type}

def leafSize : BFormula ι → Nat
  | .var _ => 1
  | .xorLike _ l r => leafSize l + leafSize r
  | .andLike _ _ _ l r => leafSize l + leafSize r

private def Built (f : (Nat → Bool) → Bool) (l : Nat) : Prop :=
  ∀ c : Circuit, WFFrom 0 c → ∃ d : Circuit, ∃ w : Wire,
    c <+: d ∧ WFFrom 0 d ∧ wireRefOk d.length w ∧ d.length + 1 = c.length + l ∧
    ∀ x, getWire x (runCircuitAux x [] d) w = f x

private theorem extend {c d : Circuit} {w : Wire} (pre : c <+: d) (ok : wireRefOk c.length w) :
    wireRefOk d.length w ∧ ∀ x, getWire x (runCircuitAux x [] d) w =
      getWire x (runCircuitAux x [] c) w := by
  constructor
  · have := pre.length_le
    cases w <;> simp [wireRefOk] at * <;> omega
  intro x
  rw [← getWire_take_eq x _ _ _ ok, runCircuitAux_take _ _ _ pre.length_le,
    ← List.prefix_iff_eq_take.mp pre]

private theorem join {f g : (Nat → Bool) → Bool} {m n : Nat}
    (a : Built f m) (b : Built g n) (op : GateFn) :
    Built (fun x => evalGate op (f x) (g x)) (m+n) := by
  intro c hc
  obtain ⟨d,u,cd,hd,hu,lu,eu⟩ := a c hc
  obtain ⟨e,v,de,he,hv,lv,ev⟩ := b d hd
  obtain ⟨hu',eu'⟩ := extend de hu
  let G : GateDef := ⟨op,u,v⟩
  let C := e ++ [G]
  have pre : e <+: C := ⟨[G],rfl⟩
  have wf : WFFrom 0 C := WFFrom_append_singleton 0 e G he
    (by simpa [G] using hu') (by simpa [G] using hv)
  have last : e.length < C.length := by simp [C]
  refine ⟨C,.gate e.length,cd.trans (de.trans pre),wf,last,by simp [C]; omega,?_⟩
  intro x
  have eq := runCircuitAux_getD_local x [] C wf last
  have gate : C.getD e.length GATE_DEFAULT = G := by
    simp [C,List.getD_eq_getElem?_getD]
  rw [gate] at eq
  change _ = evalGate op (getWire x (runCircuitAux x [] C) u)
    (getWire x (runCircuitAux x [] C) v) at eq
  rw [(extend pre hu').2, (extend pre hv).2, eu', eu, ev] at eq
  exact eq

theorem compile (F : BFormula ι) (σ : ι → Nat) :
    ∃ c : Circuit, ∃ w : Wire, WFFrom 0 c ∧ wireRefOk c.length w ∧
      c.length + 1 = F.leafSize ∧
      ∀ x, getWire x (runCircuitAux x [] c) w = F.eval (fun i => x (σ i)) := by
  have h : Built (fun x => F.eval (fun i => x (σ i))) F.leafSize := by
    induction F with
    | var i =>
      intro c hc
      exact ⟨c,.inp (σ i),⟨[],List.append_nil _⟩,hc,trivial,rfl,fun _ => rfl⟩
    | xorLike a _ _ l r => exact join l r (.xorLike a)
    | andLike a b d _ _ l r => exact join l r (.andLike a b d)
  obtain ⟨c,w,_,hw,hr,len,eq⟩ := h [] trivial
  exact ⟨c,w,hw,hr,by simpa using len,eq⟩

end L4FormulaUnrollBridge.BFormula
