import KnuthConjecture.Network.SixFrame
import KnuthConjecture.Network.SixCenter

set_option autoImplicit false

/-! # Price in the case of one relation using all six signs -/

namespace KnuthNet.Six

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {σ : State145} {n : Net} {a : Nat → Nat} {q : Nat} {A V : List Nat}
    {v : Values} {b c : Bool}
variable {G : Program} {o : Nat}

open TableSearch

structure Run (σ : State145) (n : Net) (a : Nat → Nat) (v : Values) (G : Program) (o : Nat)
    extends Active σ.Dom (target σ) n.X G v o where
  read : Read σ n a v
  len : G.length = n.gates

theorem Run.cost {α : Type} {L : List (α → Bool)} {f : α → Bool} {d : Nat}
    (r : Run σ n a v G o) (m : Model σ.Dom (target σ) v n.X f L)
    (low : Restriction.Lower f L d) : L.length + d ≤ n.price := by
  have l := m.perm.length_eq
  rw [List.length_map] at l
  have := low.cost r.chain r.sound r.result r.nd m
  rw [l,Net.price,← r.len]
  omega

theorem Frame.even (h : Frame σ n a q A V) (size : A.length % 2 = 1)
    (orient : Oriented σ b false) : Balanced σ :=
  h.rel.balanced h.inst h.perm (by rw [List.length_append,h.card,h.dim]) orient.zero size

theorem Frame.six (h : Frame σ n a q A V) (r : Run σ n a v G o)
    (orient : Oriented σ b c) (size : A.length = 5) :
    13 ≤ n.price ∨ 12 ≤ n.price ∧ Balanced σ := by
  obtain ⟨p,m⟩ := h.full r.read orient size
  rcases m with m|m <;> obtain ⟨m⟩ := m
  · cases c
    · cases p
      · exact .inr ⟨r.cost m equal_quint,h.even (by rw [size]) orient⟩
      exact .inl (r.cost m center_free)
    exact .inl (r.cost m (biased_free p))
  left
  cases c
  · cases p
    · exact r.cost m equal_six
    exact r.cost m center_full
  exact r.cost m (biased_full p)

#print axioms Frame.six

end KnuthNet.Six
