import KnuthConjecture.Network.FirstRead

set_option autoImplicit false

/-! # Savings when either or both operands disappear -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

open TableSearch

variable {α β : Type} {D : Domain} {s : Sig} {v : Values} {U T : List Nat}
    {L R : List (α → Bool)} {a b f : α → Bool} {i j o k : Nat} {g : Box} {G : Program}

theorem Order.read (ord : Order g i j) : g.reads i ∧ g.reads j := by
  rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨.inl rfl,.inr rfl⟩
  exact ⟨.inr rfl,.inl rfl⟩

theorem Order.left (m : Model D s v U f L) (h : Active D s U (g :: G) v o)
    (ord : Order g i j) (ei : m.label i = a) (ej : m.label j = b)
    (pm : L.Perm (a :: R)) (once : i ∉ refs G o)
    (step : ∀ q, Binary q → (g.conj = false → q = xor) → Determines f (pair q a b :: R) →
      Lower f (pair q a b :: R) k) : k ≤ G.length := by
  obtain ⟨hi,_,_⟩ := ord.mem h
  have p := (pm.symm.trans m.perm).trans ((List.perm_cons_erase hi).map _)
  rw [List.map_cons,ei] at p
  obtain ⟨q,hq,e,gate⟩ := ord.binary m h ei ej
  exact m.remaining h (h.nd.erase i) List.erase_subset (fun l hl mem =>
    h.nd.mem_erase_iff.mpr ⟨fun eq => once (eq ▸ mem),hl⟩) p.cons_inv gate (step _ hq e)

theorem Order.both (m : Model D s v U f L) (h : Active D s U (g :: G) v o)
    (ord : Order g i j) (ei : m.label i = a) (ej : m.label j = b)
    (pm : L.Perm (a :: b :: R)) (one : i ∉ refs G o) (two : j ∉ refs G o)
    (step : Join f a b R k) : k ≤ G.length := by
  obtain ⟨hi,hj,ne⟩ := ord.mem h
  have p := (pm.symm.trans m.perm).trans ((pair_perm hi hj ne).map _)
  rw [List.map_cons,List.map_cons,ei,ej] at p
  obtain ⟨q,hq,_,gate⟩ := ord.binary m h ei ej
  exact m.remaining h ((h.nd.erase i).erase j) (fun _ m => List.erase_subset (List.erase_subset m))
    (fun l hl mem => (h.nd.erase i).mem_erase_iff.mpr ⟨fun eq => two (eq ▸ mem),
      h.nd.mem_erase_iff.mpr ⟨fun eq => one (eq ▸ mem),hl⟩⟩) p.cons_inv.cons_inv gate (step _ hq)

theorem Model.kill (m : Model D s v U f L) (h : Active D s U (g :: G) v o)
    (t : β → α) (low : Lower (f ∘ t) (pull t L) k)
    (gate : ∃ p, ∀ x, v (m.row x) g.dst = xor p (a x))
    (fix : ∃ p, ∀ x, a (t x) = p) : k < G.length := by
  let next := m.next (g := g) (T := U) (fun _ x => x) h.chain.2.2.1 gate
  have fresh := h.chain.2.2.1
  have e : next.label g.dst = a := by simp [next,Model.next]
  have p := next.perm.trans ((List.perm_cons_erase (List.mem_cons_self (a := g.dst) (l := U))).map _)
  rw [List.map_cons,e] at p
  have cost := low.charge next h.chain.2.2.2 (h.live.tail h.chain) h.sound.tail h.result
    (List.nodup_cons.mpr ⟨fresh,h.nd⟩) List.mem_cons_self (m.perm.trans p.cons_inv) (e.symm ▸ fix)
  have := List.count_pos_iff.mpr (h.live.first h.chain)
  omega

end KnuthNet.Restriction
