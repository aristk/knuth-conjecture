import KnuthConjecture.Network.Affine
import KnuthConjecture.Network.Best
import KnuthConjecture.Network.FromCircuit
import KnuthConjecture.Network.ReadRank

set_option autoImplicit false

/-!
# Transfer of the optimized network bound to the exact circuit size

The remaining assertion is stated only for minimal networks on
accepting charts. It needs no assumption that the auxiliary
equations can be evaluated in acyclic order.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net}

theorem output (h : Inst11 σ) : Same σ.Dom (target σ) (circuitOutput σ.c) :=
  Same.of_eq (fun _ hx => (h.pre.output hx).symm)

#print axioms output

theorem nonconstant (h : Inst37 σ) (hp : 0 < phi11 σ) : ¬Fixed σ.Dom (target σ) := by
  intro hc
  have he := (output (inst11_of_inst37 h)).symm.fixed hc
  obtain ⟨x, hx, ht⟩ := σ.accepting_dom.mp h.accepting
  exact Int.not_le_of_gt hp (constant_bound h (fun _ hy => (he.eq hy hx).trans ht))

#print axioms nonconstant

theorem input_affine (h : Sources σ.Dom (Input σ) n) :
    ∀ i ∈ n.X, Affine σ.Dom (n.port i) := by
  intro i hi
  obtain ⟨_, ⟨j, _, rfl⟩, hs⟩ := h.input i hi
  exact ⟨_, coordinateEvaluation_boolLinear j, hs⟩

#print axioms input_affine

theorem Opt.affine (h : Opt σ.Dom (target σ) (Input σ) n) :
    ∀ i ∈ n.U, Affine σ.Dom (n.port i) :=
  h.run.lin.affine h.run.holds (input_affine h.src)

#print axioms Opt.affine

theorem best_chart (h : Inst37 σ) (hp : 0 < phi11 σ) :
    ∃ n : Net, Best σ.Dom (target σ) (Input σ) n ∧ Basic n ∧ n.price ≤ vWeight37 σ := by
  have ho := nonconstant h hp
  obtain ⟨m, hm, ha, hc⟩ := of_chart (inst11_of_inst37 h) ho
  obtain ⟨n, hn⟩ := best_exists hm ha
  exact ⟨n, hn, hn.basic ho, Nat.le_trans (hn.low m hm ha) hc⟩

#print axioms best_chart

/-- Only the triangle-free noncritical case of the network bound
is needed here. -/
def NetworkStep : Prop :=
  ∀ σ : State145, Inst37 σ → 16 ≤ phi11 σ → TriangleFree σ → ¬Balanced σ →
    ∀ n : Net, Best σ.Dom (target σ) (Input σ) n → Basic n →
      phi11 σ ≤ (n.price : Int) + 5

theorem equality_of_network (h : NetworkStep) : EqualityStep := by
  intro σ hi ht hf
  apply Classical.byContradiction
  intro hn
  obtain ⟨n, hb, hc, hp⟩ := best_chart hi (by have := ht.1; omega)
  have he := h σ hi ht.1 hf hn n hb hc
  have hh := ht.2
  unfold pot11 at hh
  omega

#print axioms equality_of_network

theorem knuth_of_network (h : NetworkStep) : Knuth :=
  knuth_of_equality (equality_of_network h)

#print axioms knuth_of_network

theorem exact_of_network (h : NetworkStep) (n r : Nat) :
    KnuthTiny.Exact n r (formula n r) :=
  all_lengths (knuth_of_network h) n r

#print axioms exact_of_network

theorem formula_of_network (h : NetworkStep) (n r : Nat) :
    KnuthTiny.LFree n r = formula n r :=
  formula_of_equality (equality_of_network h) n r

#print axioms formula_of_network

end KnuthNet
