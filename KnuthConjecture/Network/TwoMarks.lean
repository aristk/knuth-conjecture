import KnuthConjecture.Network.FirstCost

set_option autoImplicit false

/-! # Opposite constants on two primary inputs -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

open TableSearch

variable {α β : Type} {D : Domain} {s : Sig} {v : Values} {U T : List Nat}
    {L R : List (α → Bool)} {a b f : α → Bool} {i j o k : Nat} {g : Box} {G : Program}
    {t : β → α}

theorem Lower.two_marks (low : Lower (f ∘ t) (pull t R) k)
    (m : Model D s v U f L) (ch : Chain U G o) (nd : U.Nodup) (snd : Sound D v G)
    (ans : Same D s (wire v o)) (live : Live G o) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (pm : L.Perm (m.label i :: m.label j :: R))
    (fi : ∃ p, ∀ x, m.label i (t x) = p) (fj : ∃ p, ∀ x, m.label j (t x) = p) :
    k + (refs G o).count i + (refs G o).count j ≤ G.length ∧
    (k + (refs G o).count i + (refs G o).count j = G.length → Apart [i,j] G →
      ∀ g ∈ G, g.reads i → ¬∃ p, ∀ x, v (m.row (t x)) g.dst = p) := by
  let V := (U.erase i).erase j
  let E : Domain := fun x => ∃ y, x = m.row (t y)
  have incl (x) (hx : E x) : D x := by obtain ⟨y,rfl⟩ := hx; exact m.valid _
  have sub : V ⊆ U := fun _ h => List.erase_subset (List.erase_subset h)
  have perm : R.Perm (V.map m.label) :=
    ((pm.symm.trans m.perm).trans ((pair_perm hi hj ne).map _)).cons_inv.cons_inv
  have lab : Model E s v V (f ∘ t) (pull t R) := by
    refine ⟨m.row ∘ t,fun x => ⟨x,rfl⟩,fun j => m.label j ∘ t,?_,?_,?_⟩
    · simpa only [pull,List.map_map,Function.comp_def] using perm.map (fun a => a ∘ t)
    · intro l hl
      obtain ⟨b,hb⟩ := m.read l (sub hl)
      exact ⟨b,fun _ => hb _⟩
    obtain ⟨b,hb⟩ := m.out
    exact ⟨b,fun _ => hb _⟩
  have hr := ans.restrict incl
  have cost {H r} (c : Chain V H r) (s' : Sound E v H) (a' : Same E (wire v o) (wire v r)) :=
    low.cost c s' (hr.trans a') ((nd.erase _).erase _) lab
  have can := fun h => lab.varies low.changes (hr.fixed h)
  have fix (l) (hl : l ∈ [i,j]) : Fixed E (wire v l) := by
    have hu : l ∈ U := (show [i,j] ⊆ U by simpa using And.intro hi hj) hl
    obtain ⟨b,hb⟩ := m.read l hu
    obtain ⟨p,hp⟩ : ∃ p, ∀ x, m.label l (t x) = p := by
      rcases (by simpa using hl : l = i ∨ l = j) with rfl|rfl
      · exact fi
      exact fj
    refine ⟨xor b p,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (hb _).trans (congrArg (xor b) (hp x))
  have mem (l) : l ∈ V ↔ l ∈ U ∧ l ∉ [i,j] := by
    simp [V,(nd.erase i).mem_erase_iff,nd.mem_erase_iff,and_comm,and_left_comm,and_assoc]
  obtain ⟨w,r',act,force,hw,action,forced,mark,len⟩ := ch.mark_trace (M := [i,j]) (L := [])
    live (snd.restrict incl) can (by simp [hi,hj]) (by simp [ne]) mem
    (by simp) (by simp) (fun l hl _ => fix _ hl) (by simp)
  have lk := cost act force hw
  simp at len
  refine ⟨by omega,?_⟩
  rintro eq apart u hu read ⟨p,hp⟩
  have hn := ch.no_internal action apart (fun _ m e => (mark _ m).mp e)
    (show bonus w G o = 0 by omega) _ (mem_ids.mpr ⟨u,hu,rfl⟩)
  apply hn
  have off := (mark _ hi).mpr List.mem_cons_self
  apply forced u hu (by rcases read with rfl|rfl <;> simp [off])
  refine ⟨p,?_⟩
  rintro _ ⟨x,rfl⟩
  exact hp x

#print axioms Lower.two_marks

end KnuthNet.Restriction
