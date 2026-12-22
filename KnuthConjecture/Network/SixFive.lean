import KnuthConjecture.Network.SixFull
import KnuthConjecture.Network.FiveOutside

set_option autoImplicit false

/-! # Price for a five-term relation in rank five -/

namespace KnuthNet.Six

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {σ : State145} {n : Net} {a : Nat → Nat} {q : Nat} {A V : List Nat}
    {v : Values} {b c : Bool}
variable {G : Program} {o : Nat}

theorem Frame.five (h : Frame σ n a q A V) (r : Run σ n a v G o)
    (orient : Oriented σ b c) (size : A.length = 4) : 13 ≤ n.price := by
  let L := Pentad.data ++ [Q]
  have pm : L.Perm quint := List.perm_append_comm (l₁ := Pentad.data) (l₂ := [Q])
  obtain ⟨p,m⟩ := h.display r.read orient L rfl
  dsimp only at m
  rw [size,show product p (L.take 4) = Pentad.D p from rfl] at m
  have full : (Pentad.D p :: L).Perm (Q :: Pentad.all p) :=
    (pm.cons _).trans (.swap _ _ _)
  rw [sumTest.perm full] at m
  rcases m with m|m <;> obtain ⟨m⟩ := m
  · exact r.cost m ((Pentad.on_five p c).perm pm.symm)
  exact r.cost m ((Pentad.on_six p c).perm full.symm)

#print axioms Frame.five

end KnuthNet.Six
