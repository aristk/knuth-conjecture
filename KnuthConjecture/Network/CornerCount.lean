import KnuthConjecture.Network.MovingCount

set_option autoImplicit false

/-! # An equality face forces two XORs with changing operands -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

open Agreement TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o : Nat} {x y : Bits}

theorem three_moving (h : Active D s U G v o) (sm : G.length ≤ U.length + 1)
    (hx : D x) (hy : D y) (acc : s y = s x)
    (move : (U.filter (moves x y v)).length = 3)
    (complete : ∀ z, ∃ u, D u ∧ (∀ j ∈ U, Follow x y v z u j) ∧ (s u = s x → u = x ∨ u = y)) :
    2 ≤ (G.filter (crossing x y v)).length := by
  have := comparisons_on_face h (by omega) hx hy acc move complete
  omega

variable {α : Type} {L : List (α → Bool)} {f : α → Bool} {u w : α}

structure Edge (f : α → Bool) (L : List (α → Bool)) (u w : α) : Prop where
  any : ∀ T, T.length = L.length → ∃ t, L.map (fun h => h t) = T
  eq : f w = f u
  change : (L.filter (fun a => xor (a u) (a w))).length = 3
  only : ∀ t, (∀ a ∈ L, a u = a w → a t = a u) → f t = f u → t = u ∨ t = w

theorem Model.moves (m : Model D s v U f L) (u w : α) {j} (hj : j ∈ U) :
    Agreement.moves (m.row u) (m.row w) v j = xor (m.label j u) (m.label j w) := by
  obtain ⟨p,hp⟩ := m.read j hj
  rw [Agreement.moves,hp,hp,xor_exchange,Bool.xor_self,Bool.false_xor]

theorem Edge.paired (e : Edge f L u w) (m : Model D s v U f L)
    (h : Active D s U G v o) (sm : G.length ≤ U.length + 1) :
    2 ≤ (G.filter (crossing (m.row u) (m.row w) v)).length := by
  obtain ⟨p,hp⟩ := m.out
  refine three_moving h sm (m.valid _) (m.valid _) (by rw [hp,hp,e.eq]) ?_ ?_
  · have l := (m.perm.filter (fun a => xor (a u) (a w))).length_eq
    rw [e.change,List.filter_map,List.length_map] at l
    exact (congrArg List.length (List.filter_congr (fun _ hj => m.moves u w hj))).trans l.symm
  intro z
  let b (i : Nat) := if z i then m.label i w else m.label i u
  obtain ⟨t,ht⟩ := assign m.perm b (fun T _ => e.any T)
  refine ⟨m.row t,m.valid _,?_,?_⟩
  · intro j hj
    obtain ⟨q,hq⟩ := m.read j hj
    cases a : z j <;> simp [Follow,side,a,hq,ht j hj,b]
  intro eq
  rw [hp,hp] at eq
  apply Or.imp (congrArg m.row) (congrArg m.row)
  apply e.only _ _ (Bool.xor_right_inj.mp eq)
  intro a ha he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (m.perm.mem_iff.mp ha)
  simp [ht i hi,b,he]

#print axioms Edge.paired

end KnuthNet.Restriction
