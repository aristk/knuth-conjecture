import KnuthConjecture.Network.TwoGroups
import KnuthConjecture.Network.GateFacts

set_option autoImplicit false

/-! # Keeping only the necessary inputs after the first gate -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

open TableSearch

variable {α β : Type} {D : Domain} {s : Sig} {v : Values} {U T : List Nat}
    {L R : List (α → Bool)} {a b f : α → Bool} {i j o k : Nat} {g : Box} {G : Program}

def Order (g : Box) (i j : Nat) :=
  i = g.a ∧ j = g.b ∨ i = g.b ∧ j = g.a

theorem Order.mem (h : Active D s U (g :: G) v o) (p : Order g i j) :
    i ∈ U ∧ j ∈ U ∧ i ≠ j := by
  have ne := h.different g List.mem_cons_self
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨h.chain.1,h.chain.2.1,ne⟩
  exact ⟨h.chain.2.1,h.chain.1,ne.symm⟩

theorem Order.binary (m : Model D s v U f L) (h : Active D s U (g :: G) v o)
    (ord : Order g i j) (ei : m.label i = a) (ej : m.label j = b) :
    ∃ q, Binary q ∧ (g.conj = false → q = xor) ∧
      ∃ p, ∀ x, v (m.row x) g.dst = xor p (pair q a b x) := by
  obtain ⟨hi,hj,_⟩ := ord.mem h
  have gate : Op D g.conj (wire v i) (wire v j) (wire v g.dst) := by
    rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.sound.head
    exact Op.swap h.sound.head
  obtain ⟨r,hr⟩ := m.read i hi
  obtain ⟨t,ht⟩ := m.read j hj
  rw [ei] at hr
  rw [ej] at ht
  unfold Op at gate
  split at gate
  · rename_i e
    obtain ⟨c,d,u⟩ := gate
    obtain ⟨p,hp⟩ := u.phase
    refine ⟨corner (xor c r) (xor d t),.inr ⟨_,_,rfl⟩,by simp [e],p,fun x => ?_⟩
    simpa only [wire,hr,ht,pair,corner,Bool.xor_assoc] using hp _ (m.valid x)
  obtain ⟨p,hp⟩ := gate.phase
  refine ⟨xor,.inl rfl,fun _ => rfl,xor p (xor r t),fun x => ?_⟩
  simpa only [wire,hr,ht,pair,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
    using hp _ (m.valid x)

theorem Model.remaining (m : Model D s v U f L) (h : Active D s U (g :: G) v o)
    (nd : T.Nodup) (sub : T ⊆ U) (kept : ∀ i ∈ U, i ∈ refs G o → i ∈ T) (pm : R.Perm (T.map m.label))
    (gate : ∃ p, ∀ x, v (m.row x) g.dst = xor p (a x))
    (step : Determines f (a :: R) → Lower f (a :: R) k) : k ≤ G.length := by
  have ch := residual h sub kept
  let next := m.next (g := g) sub h.chain.2.2.1 gate
  have det := next.inputs ch h.sound.tail h.result (fun _ x => x)
  have he := (pm.cons _).trans next.perm
  have cost := step (fun x y h => det _ _ (fun _ e => h _ (he.mem_iff.mpr e)))
  exact cost.cost ch h.sound.tail h.result (List.nodup_cons.mpr
    ⟨fun e => h.chain.2.2.1 (sub e),nd⟩) {next with perm := he}

theorem Model.once (m : Model D s v U f L) (h : Active D s U (g :: G) v o)
    (hi : i ∈ U) (rd : g.reads i) (len : G.length ≤ k)
    (pm : L.Perm (m.label i :: R)) (t : β → α)
    (fix : ∃ p, ∀ x, m.label i (t x) = p)
    (low : Lower (f ∘ t) (pull t R) k) : i ∉ refs G o := by
  intro mem
  have p := (pm.symm.trans m.perm).trans ((List.perm_cons_erase hi).map _)
  have cost := low.charge m h.chain h.live h.sound h.result h.nd hi p.cons_inv fix
  have pos := List.count_pos_iff.mpr mem
  rw [List.length_cons,refs,List.count_cons,List.count_cons] at cost
  rcases rd with rfl|rfl <;> simp at cost <;> omega

end KnuthNet.Restriction
