import KnuthConjecture.Network.NoPair

set_option autoImplicit false

/-! # The lost and transmitted operand positions of an ordinary program

When an argument is fixed, each disappearing gate can either transmit
one signal or discard one unmarked operand. Pruning a further gate
discards two operands, but also removes a destination which had at
least one use in the original program.
-/

namespace KnuthNet

open KnuthMatrix

def Box.receives (g : Box) (f : Wiring) (i : Nat) : Prop :=
  f g.a = some i ∨ f g.b = some i

/-- P records transmissions and L records losses, with multiplicity. -/
structure Routing (f : Wiring) (G H : Program) (P L : List Nat) : Prop where
  origin : ∀ b ∈ H, ∃ g ∈ G, g.image f = some b ∧ f g.dst = some g.dst
  transmits : ∀ g ∈ G, ∀ i, f g.dst = some i → g.dst ≠ i → i ∈ P
  carry : ∀ g ∈ G, ∀ i, g.receives f i → i ∉ L →
    (∃ b ∈ H, g.image f = some b) ∨ (f g.dst = some i ∧ i ∈ P)

variable {f : Wiring} {G H J : Program} {P L R U : List Nat} {b g : Box} {i j o r : Nat}

theorem Box.of_image (h : g.image f = some b) :
    f g.a = some b.a ∧ f g.b = some b.b ∧ g.dst = b.dst ∧ g.conj = b.conj := by
  unfold Box.image at h
  split at h <;> simp_all
  subst b
  simp

theorem Routing.kept (h : Routing f G H P L) (hi : i ∈ ids H) : i ∈ ids G ∧ f i = some i := by
  obtain ⟨b,hb,rfl⟩ := mem_ids.mp hi
  obtain ⟨g,hg,he,hd⟩ := h.origin b hb
  rw [← (Box.of_image he).2.2.1]
  exact ⟨mem_ids.mpr ⟨g,hg,rfl⟩,hd⟩

theorem Routing.discard (h : Routing f G H P L) (hp : P ⊆ U) (hl : L ⊆ R)
    (hd : ∀ i, f g.dst = some i → g.dst ≠ i → i ∈ U)
    (he : ∀ i, g.receives f i → i ∉ R → f g.dst = some i ∧ i ∈ U) :
    Routing f (g :: G) H U R := by
  constructor
  · intro b hb
    obtain ⟨a,ha,hh⟩ := h.origin b hb
    exact ⟨a,List.mem_cons_of_mem _ ha,hh⟩
  · intro a ha i hi hn
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hd i hi hn
    exact hp (h.transmits a ha i hi hn)
  intro a ha i hi hn
  rcases List.mem_cons.mp ha with rfl | ha
  · exact .inr (he i hi hn)
  exact (h.carry a ha i hi (fun e => hn (hl e))).imp_right (fun k => ⟨k.1,hp k.2⟩)

theorem Routing.retain (h : Routing f G H P L) (he : g.image f = some b)
    (hd : f g.dst = some g.dst) : Routing f (g :: G) (b :: H) P L := by
  constructor
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨g,List.mem_cons_self,he,hd⟩
    obtain ⟨u,hu,hh⟩ := h.origin a ha
    exact ⟨u,List.mem_cons_of_mem _ hu,hh⟩
  · intro u hu i hi hn
    rcases List.mem_cons.mp hu with rfl | hu
    · exact (hn (Option.some.inj (hd.symm.trans hi))).elim
    exact h.transmits u hu i hi hn
  intro u hu i hi hn
  rcases List.mem_cons.mp hu with rfl | hu
  · exact .inl ⟨_,List.mem_cons_self,he⟩
  exact (h.carry u hu i hi hn).imp_left fun ⟨a,ha,hh⟩ => ⟨a,List.mem_cons_of_mem _ ha,hh⟩

private theorem Routing.one (h : Routing f G H P L) (h1 : f g.dst = some j ∨ f g.dst = none)
    (h2 : ∀ i, g.receives f i → i = j) :
    ∃ U R, Routing f (g :: G) H U R ∧ U.length + R.length = P.length + L.length + 1 := by
  rcases h1 with e | e
  · exact ⟨j::P,L,h.discard (by simp) (by simp) (by simp [e])
      (by intro i hi; rw [h2 _ hi]; simp [e]),by simp; omega⟩
  exact ⟨P,j::L,h.discard (by simp) (by simp) (by simp [e])
    (fun i hi hn => (hn (List.mem_cons.mpr (.inl (h2 _ hi)))).elim),by simp; omega⟩

theorem Action.routing (h : Action f G) :
    ∃ P L, Routing f G (rewrite f G) P L ∧ P.length + L.length + (rewrite f G).length ≤ G.length := by
  induction G with
  | nil => exact ⟨[],[],⟨by simp [rewrite],by simp,by simp⟩,Nat.le_refl _⟩
  | cons g G ih =>
    obtain ⟨P,L,hr,hl⟩ := ih h.tail
    have hs := h.head
    rw [rewrite, List.filterMap_cons]
    cases ha : f g.a <;> cases hb : f g.b <;>
      simp only [Box.step, ha, hb] at hs
    · simp only [Box.image,ha,hb,List.length_cons]
      exact ⟨P,L,hr.discard (by simp) (by simp) (by simp [hs])
        (by simp [Box.receives,ha,hb]), Nat.le_succ_of_le hl⟩
    · simp only [Box.image,ha,hb,List.length_cons]
      obtain ⟨U,R,hh,he⟩ := hr.one hs (by simp [Box.receives,ha,hb])
      exact ⟨U,R,hh,by change _ + (rewrite f G).length ≤ _; omega⟩
    · simp only [Box.image,ha,hb,List.length_cons]
      obtain ⟨U,R,hh,he⟩ := hr.one hs (by simp [Box.receives,ha,hb])
      exact ⟨U,R,hh,by change _ + (rewrite f G).length ≤ _; omega⟩
    · rename_i i j
      have he : g.image f = some {g with a := i, b := j} := by simp [Box.image,ha,hb]
      rw [he]
      exact ⟨P,L,hr.retain he hs,by change _ + ((rewrite f G).length+1) ≤ _ + 1; omega⟩

theorem of_ref (hi : i ∈ refs G o) : i = o ∨ ∃ g ∈ G, i = g.a ∨ i = g.b := by
  induction G with
  | nil => exact .inl (List.mem_singleton.mp hi)
  | cons g G ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inr ⟨_,List.mem_cons_self,.inl rfl⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inr ⟨_,List.mem_cons_self,.inr rfl⟩
    exact (ih hi).imp_right fun ⟨b,hb,he⟩ => ⟨b,List.mem_cons_of_mem _ hb,he⟩

theorem Routing.used (h : Routing f G H P L) (ho : f o = some r)
    (hi : i ∈ refs G o) (hf : f i = some j) (hn : j ∉ refs H r) : j ∈ P ++ L := by
  apply List.mem_append.mpr
  apply Classical.or_iff_not_imp_right.mpr
  intro hL
  rcases of_ref hi with rfl | ⟨g,hg,he⟩
  · exact (hn ((Option.some.inj (ho.symm.trans hf)) ▸ answer_ref H r)).elim
  have hh : g.receives f j := he.elim (fun h => .inl (h ▸ hf)) (fun h => .inr (h ▸ hf))
  rcases h.carry g hg j hh hL with ⟨b,hb,ht⟩ | he'
  · obtain ⟨ha,hb',_⟩ := Box.of_image ht
    obtain ⟨h1,h2⟩ := box_refs hb r
    exact (hn (hh.elim (fun h => (Option.some.inj (ha.symm.trans h)) ▸ h1)
      (fun h => (Option.some.inj (hb'.symm.trans h)) ▸ h2))).elim
  exact he'.2

theorem Routing.prune (h : Routing f G H P L) (hs : J.Sublist H) :
    ∃ D R, (ids H).Perm (ids J ++ D) ∧ R.length = L.length + 2 * D.length ∧
      Routing f G J P R := by
  obtain ⟨A,ha⟩ := hs.exists_perm_append
  refine ⟨ids A,L ++ (A.map Box.a ++ A.map Box.b), by
    simpa [ids,List.map_append] using ha.map Box.dst,
    by simp [ids,Nat.two_mul],fun b hb => h.origin b (hs.subset hb),h.transmits,?_⟩
  intro g hg i hi hn
  rcases h.carry g hg i hi (fun e => hn (List.mem_append_left _ e)) with ⟨b,hb,he⟩ | hp
  · rcases List.mem_append.mp (ha.mem_iff.mp hb) with hb' | hb'
    · exact .inl ⟨b,hb',he⟩
    apply False.elim
    apply hn
    apply List.mem_append_right
    obtain ⟨hu,hv,_⟩ := Box.of_image he
    rcases hi with hi | hi
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨b,hb',Option.some.inj (hu.symm.trans hi)⟩)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨b,hb',Option.some.inj (hv.symm.trans hi)⟩)
  exact .inr hp

#print axioms Action.routing
#print axioms Routing.prune


end KnuthNet
