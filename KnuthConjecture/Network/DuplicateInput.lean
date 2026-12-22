import KnuthConjecture.Network.Restrictions
import KnuthConjecture.Network.GateFacts

set_option autoImplicit false

/-! # Identifying two equal primary inputs -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

variable {α : Type} {L : List (α → Bool)} {a f : α → Bool} {d : Nat}

theorem Lower.duplicate (h : Lower f L d) (ha : a ∈ L) : Lower f (a :: L) d := by
  refine ⟨h.changes,?_⟩
  intro D s v U G o ch snd ans nd m
  obtain ⟨i,hi,he⟩ := List.mem_map.mp (m.perm.mem_iff.mp List.mem_cons_self)
  have pm := m.perm.trans ((List.perm_cons_erase hi).map _)
  rw [List.map_cons,he] at pm
  obtain ⟨j,hj,hj'⟩ := List.mem_map.mp (pm.cons_inv.mem_iff.mp ha)
  let E : Domain := fun x => ∃ t, x = m.row t
  have sub : ∀ x, E x → D x := by rintro _ ⟨t,rfl⟩;exact m.valid _
  have same : Same E (wire v i) (wire v j) := by
    obtain ⟨p,hp⟩ := m.read i hi
    obtain ⟨q,hq⟩ := m.read j (List.erase_subset hj)
    apply Same.of_phase (b := xor p q)
    rintro _ ⟨t,rfl⟩
    simp [wire,hp,hq,he,hj']
  obtain ⟨H,r,c,sound,out,le⟩ := ch.redirect_input (snd.restrict sub) hi
    (V := U.erase i) (fun _ => by rw [nd.mem_erase_iff,and_comm]) hj same
  exact Nat.le_trans (h.cost c sound ((ans.restrict sub).trans out) (nd.erase _)
    ⟨m.row,fun t => ⟨_,rfl⟩,m.label,pm.cons_inv,
      fun i mi => m.read i (List.erase_subset mi),m.out⟩) le

#print axioms Lower.duplicate

end KnuthNet.Restriction
