import KnuthConjecture.Network.CornerCount
import KnuthConjecture.Network.OneControl
import KnuthConjecture.Network.GateFacts

set_option autoImplicit false

/-! # An input with two expensive restrictions cannot feed an AND -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

open TableSearch Agreement

variable {α β : Type} {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j d : Nat} {g : Box} {L R : List (α → Bool)} {a f : α → Bool}

theorem Essential.cons (na : ¬Determines f R) (t : β → α) (fix : ∃ c, ∀ x, a (t x) = c)
    (low : Essential (f ∘ t) (pull t R)) : Essential f (a :: R) := by
  apply separate_control
  · intro T p h
    exact na fun x y e => h _ _ (fun _ m => e _ (p.mem_iff.mpr m))
  intro b V T pm order h
  apply low (b ∘ t) (pull t V) (pm.map _)
  obtain ⟨c,hc⟩ := fix
  intro x y he
  apply h
  intro u m
  rcases List.mem_cons.mp (order.mem_iff.mp m) with rfl|e
  · rw [hc,hc]
  exact he _ (List.mem_map_of_mem e)

theorem Lower.block_charge {t : β → α} (low : Lower (f ∘ t) (pull t R) d)
    (m : Model D s v U f L) (chain : Chain U G o) (live : Live G o)
    (sound : Sound D v G) (ans : Same D s (wire v o)) (nd : U.Nodup)
    (hi : i ∈ U) (hp : R.Perm ((U.erase i).map m.label))

    (off : ∀ g ∈ G, g.reads i → ∃ p, ∀ x, v (m.row (t x)) g.dst = p)
    (end_ne : i ≠ o) (used : i ∈ refs G o) (diff : ∀ g ∈ G, g.a ≠ g.b) :
    d + (refs G o).count i < G.length := by
  let E : Domain := fun x => ∃ y, x = m.row (t y)
  have incl (x) (hx : E x) : D x := by obtain ⟨y, rfl⟩ := hx; exact m.valid _
  have sub : Model E s v (U.erase i) (f ∘ t) (pull t R) := by
    refine ⟨m.row ∘ t, fun x => ⟨x, rfl⟩, fun j => m.label j ∘ t, ?_, ?_, ?_⟩
    · simpa only [pull, List.map_map, Function.comp_def] using hp.map (fun a => a ∘ t)
    · intro j hj
      obtain ⟨b, hb⟩ := m.read j (List.erase_subset hj)
      exact ⟨b, fun _ => hb _⟩
    obtain ⟨b, hb⟩ := m.out
    exact ⟨b, fun _ => hb _⟩
  have hr := ans.restrict incl
  obtain ⟨H, r, hc, hs, he, _, strict⟩ := chain.mark_many (V := U.erase i)
    (M := [i]) (L := [i]) live (sound.restrict incl)
    (fun h => sub.varies low.changes (hr.fixed h)) (by simp [hi]) (by simp)
    (fun j => by rw [nd.mem_erase_iff]; simp [and_comm])
    (fun _ m => m) (by simp [Ne.symm end_ne]) (by simp) (by
      intro g hg hg'
      obtain ⟨p,hp⟩ := off g hg (by simpa [Box.reads,eq_comm] using hg')
      refine ⟨p,?_⟩
      rintro _ ⟨x,rfl⟩
      exact hp x)
  have le := strict (by
    intro g hg a b
    exact diff _ hg ((List.eq_of_mem_singleton a).trans (List.eq_of_mem_singleton b).symm))
    ⟨i,List.mem_cons_self,used⟩
  have := low.cost hc hs (hr.trans he) (nd.erase _) sub
  simp at le
  omega

theorem Lower.pass {t : Bool → β → α}
    (low : ∀ b, Lower (f ∘ t b) (pull (t b) R) d)
    (m : Model D s v U f L) (h : Active D s U G v o) (small : G.length ≤ d + 1)
    (hi : i ∈ U) (hp : R.Perm ((U.erase i).map m.label))
    (hf : ∀ b x, m.label i (t b x) = b) (hg : g ∈ G) (hr : g.reads i) :
    g.conj = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have one := (low false).charge m h.chain h.live h.sound h.result h.nd hi hp ⟨false,hf false⟩
  have pos := List.count_pos_iff.mpr (h.used _ hi)
  have sole := sole_of_count hg hr (show (refs G o).count i = 1 by omega)
  obtain ⟨a,ha⟩ := m.read i hi
  have op := h.sound g hg
  rw [Box.ok,Op,ite_eq_left e] at op
  obtain ⟨p,q,z⟩ := op
  obtain ⟨r,hz⟩ := z.phase
  have stop : ∃ b, ∀ x, v (m.row (t b x)) g.dst = r := by
    rcases hr with rfl|rfl
    · exact ⟨xor a p,fun x => by
        have := hz _ (m.valid (t (xor a p) x))
        simpa [wire,ha,hf] using this⟩
    exact ⟨xor a q,fun x => by
      have := hz _ (m.valid (t (xor a q) x))
      simpa [wire,ha,hf] using this⟩
  obtain ⟨b,hb⟩ := stop
  have lt := (low b).block_charge m h.chain h.live h.sound h.result h.nd hi hp
    (fun k hk kr => sole.only _ hk kr ▸ ⟨r,hb⟩) sole.out (h.used _ hi) h.different
  omega

#print axioms Lower.pass

end KnuthNet.Restriction
