import KnuthConjecture.Network.TwoMarks
import KnuthConjecture.Network.BranchCount

set_option autoImplicit false

/-! # Blocking a private input with a private partner removes three gates -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

open TableSearch

variable {α β : Type} {D : Domain} {s : Sig} {v : Values} {U T : List Nat}
    {L R : List (α → Bool)} {a b f : α → Bool} {i j o k : Nat} {g : Box} {G : Program}
    {t : β → α}

theorem Lower.partner {t' : Bool → β → α} (low : ∀ b, Lower (f ∘ t' b) (pull (t' b) R) k)
    (m : Model D s v U f L) (h : Active D s U G v o) (hi : i ∈ U)
    (pm : L.Perm (m.label i :: R)) (fix : ∀ b x, m.label i (t' b x) = b)
    (hg : g ∈ G) (hand : g.conj = true) (hr : g.reads i) (hp : g.reads j)
    (ne : i ≠ j) (one : (refs G o).count i = 1) (hj : j ∈ ids G)
    (two : (refs G o).count j ≤ 1) : k + 3 ≤ G.length := by
  obtain ⟨p,hp'⟩ := m.read i hi
  obtain ⟨a,b,c,phase⟩ := Box.and_phases (h.sound g hg) hand hr hp ne
  let e := t' (xor p a)
  let E : Domain := fun x => ∃ y, x = m.row (e y)
  have incl (x) (hx : E x) : D x := by obtain ⟨y,rfl⟩ := hx; exact m.valid _
  have sub : Model E s v (U.erase i) (f ∘ e) (pull e R) := by
    refine ⟨m.row ∘ e,fun x => ⟨x,rfl⟩,fun j => m.label j ∘ e,?_,?_,?_⟩
    · have perm : R.Perm ((U.erase i).map m.label) :=
        ((pm.symm.trans m.perm).trans ((List.perm_cons_erase hi).map _)).cons_inv
      simpa only [pull,List.map_map,Function.comp_def] using perm.map (fun a => a ∘ e)
    · intro l hl
      obtain ⟨q,hq⟩ := m.read l (List.erase_subset hl)
      exact ⟨q,fun _ => hq _⟩
    obtain ⟨q,hq⟩ := m.out
    exact ⟨q,fun _ => hq _⟩
  have res := h.result.restrict incl
  have off : Fixed E (wire v g.dst) := by
    refine ⟨c,?_⟩
    rintro _ ⟨x,rfl⟩
    rw [wire,phase _ (m.valid _),hp']
    simp [e,fix]
  obtain ⟨H,r,ch,snd,out,len,used⟩ := h.chain.drop_lone (h.sound.restrict incl) h.live
    (fun z => sub.varies (low _).changes (res.fixed z)) hg off
  have hch : Chain (U.erase i) H r := ch.change
    (fun l hm hu => h.nd.mem_erase_iff.mpr ⟨fun e => (used i hr (by omega)).1 (e ▸ hm),hu⟩)
    (fun _ hm => ch.sep (List.erase_subset hm))
  obtain ⟨J,sub',eq,chain⟩ := hch.dead (by
    intro live
    obtain ⟨bad,mem⟩ := used _ hp two
    obtain ⟨k,hk,hj⟩ := mem_ids.mp (mem hj)
    exact bad (hj ▸ live _ hk))
  have := (low _).cost chain (fun _ m => snd _ (sub'.subset m)) (res.trans out) (h.nd.erase _) sub
  omega

#print axioms Lower.partner

end KnuthNet.Restriction
