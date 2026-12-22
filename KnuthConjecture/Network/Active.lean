import KnuthConjecture.Network.Compile

set_option autoImplicit false

/-! # Active programs and their input count -/

namespace KnuthNet

open KnuthMatrix

variable {D : Domain} {s : Sig} {v : Values} {o : Nat} {U : List Nat} {G : Program}

/-- All inputs are read, all gates are live and each gate has two distinct operands. -/
structure Active (D : Domain) (s : Sig) (U : List Nat) (G : Program) (v : Values) (o : Nat) : Prop where
  chain : Chain U G o
  sound : Sound D v G
  result : Same D s (wire v o)
  live : Live G o
  used : ∀ i ∈ U, i ∈ refs G o
  nd : U.Nodup
  different : ∀ g ∈ G, g.a ≠ g.b

theorem Active.length (h : Active D s U G v o) : U.length ≤ G.length + 1 := by
  have hh := nodup_length_le145 (U ++ ids G) (refs G o) (h.chain.names h.nd) (by
    intro i hi
    rcases List.mem_append.mp hi with hm | hm
    · exact h.used _ hm
    obtain ⟨g, hg, rfl⟩ := mem_ids.mp hm
    exact h.live _ hg)
  rw [length_refs, List.length_append, ids, List.length_map] at hh
  omega

end KnuthNet
