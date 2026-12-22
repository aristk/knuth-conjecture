import KnuthConjecture.Network.Siblings
import KnuthConjecture.Network.ThreeGroups

set_option autoImplicit false

/-! # A matching on the read basis -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {i j u v r s : Nat} {B : List Nat}

def triple (σ : State145) (u i j : Nat) := parityOver [u,i,j] (signBit σ σ.x0)

theorem PairAt.relates (h : PairAt σ (input11 u) i j) (hi : Inst37 σ) (hu : u ∈ σ.Re) :
    Relates σ [u,i,j] := by
  obtain ⟨p,hp,ho⟩ := hi.normal.nonzero u (hi.normal.realSub _ hu)
  have he := h.ne hp ho
  refine ⟨by simp [(h.primary_ne hi).symm, (h.swap.primary_ne hi).symm, he], ?_, ?_⟩
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact hu
    · exact h.left
    · exact h.right
  intro t ht
  simp [parityOver, h.sum t ht, input11]

theorem FreeOn.pair_unique (h : FreeOn σ B) (hi : Inst37 σ) (hu : u ∈ σ.Re)
    (h1 : PairAt σ (input11 u) i j) (h2 : PairAt σ (input11 u) r s)
    (ha : i ∈ B) (hb : j ∈ B) (hc : r ∈ B) (hd : s ∈ B) :
    (i = r ∧ j = s) ∨ (i = s ∧ j = r) := by
  obtain ⟨p,hp,ho⟩ := hi.normal.nonzero u (hi.normal.realSub _ hu)
  by_cases e : i = r
  · subst r
    exact .inl ⟨rfl, h1.unique hi h2⟩
  by_cases e' : i = s
  · subst s
    exact .inr ⟨rfl, h1.unique hi h2.swap⟩
  obtain ⟨z,hz,hz'⟩ := h.unit i
  have hh := (h1.dir (coordinateEvaluation_boolLinear _) hz).trans
    (h2.dir (coordinateEvaluation_boolLinear _) hz).symm
  simp [hz' _ ha, hz' _ hb, hz' _ hc, hz' _ hd, unitDir, Ne.symm e, Ne.symm e', (h1.ne hp ho).symm] at hh

end KnuthChart

namespace KnuthNet.Three

open KnuthMatrix KnuthChart TableSearch

variable {σ : State145} {n : Net} {a : Nat → Nat} {G : Program} {o i j : Nat}
  {v : Values}

/-- The two primary identifiers assigned to a pair of signs are
    used only at their common gate. -/
def Together (X : List Nat) (a : Nat → Nat) (G : Program) (o i j : Nat) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, a p = i → a q = j → Siblings G o p q

theorem Together.swap {X : List Nat} (h : Together X a G o i j) : Together X a G o j i :=
  fun p hp q hq e e' => (h q hq p hp e' e).swap

structure Reading (σ : State145) (n : Net) (a : Nat → Nat) (G : Program) (v : Values)
    (o : Nat) : Prop where
  inst : Inst37 σ
  free : FreeOn σ (n.X.map a)
  real : ∀ i ∈ n.X.map a, i ∈ σ.Re
  active : Active σ.Dom (target σ) n.X G v o
  length : G.length ≤ n.X.length
  value : ∀ i ∈ n.X, Same σ.Dom (wire v i) (coord (a i))

end KnuthNet.Three
