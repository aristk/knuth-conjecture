import KnuthConjecture.Network.SixOpposite

set_option autoImplicit false

/-! # Comparisons on an equality face -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

open Agreement TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o : Nat} {x y : Bits}

theorem comparisons_on_face {m : Nat} (h : Active D s U G v o) (sm : G.length + 2 ≤ U.length + m)
    (hx : D x) (hy : D y) (acc : s y = s x)
    (move : (U.filter (moves x y v)).length = m)
    (complete : ∀ z, ∃ u, D u ∧ (∀ j ∈ U, Follow x y v z u j) ∧ (s u = s x → u = x ∨ u = y)) :
    m ≤ (G.filter (crossing x y v)).length + 1 := by
  let p := moves x y v
  let L := U ++ ids G
  change (U.filter p).length = m at move
  have n := h.chain.names h.nd
  have le : (L.filter (stays x y v)).length ≤ ((refs G o).filter (stays x y v)).length := by
    apply nodup_length_le145 _ _ (n.filter _)
    intro k mk
    obtain ⟨a,b⟩ := List.mem_filter.mp mk
    refine List.mem_filter.mpr ⟨?_,b⟩
    rcases List.mem_append.mp a with a|a
    · exact h.used _ a
    obtain ⟨g,hg,rfl⟩ := mem_ids.mp a
    exact h.live _ hg
  have q := (List.filter_append_perm p L).length_eq
  have len : (L.filter p).length = m + ((ids G).filter p).length := by
    rw [show L = U ++ ids G from rfl,List.filter_append,List.length_append,move]
  rw [List.length_append,show L.length = U.length + G.length by simp [L,ids]] at q
  obtain ⟨C,ev,w,u,_⟩ := build h.chain h.sound hx hy
  have rig : Rigid C (L.filter p) := fun z hz =>
    rigid_of (f := fun _ => false) hx hy acc (fun z _ => complete z)
      h.chain h.result ev z hz rfl
  have sharp := (rig.prices (n.filter _)).2.2
  change (C.flatMap names).length + _ ≤ 2 * G.length + ((ids G).filter p).length + 1 at w
  change (L.filter (fun a => !p a)).length ≤ _ at le
  change (C.filter linked).length ≤ (G.filter (crossing x y v)).length + ((ids G).filter p).length at u
  have := sharp (by omega)
  omega

end KnuthNet.Restriction
