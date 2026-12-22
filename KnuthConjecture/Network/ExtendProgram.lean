import KnuthConjecture.Network.Solo

set_option autoImplicit false

/-! # Extending a suffix beyond the domain of a substitution -/

namespace KnuthNet

open KnuthMatrix

variable {U : List Nat} {G : Program} {o p : Nat} {g : Box} {D E : Domain}
  {v w : Values} {s : Sig}

theorem Box.ok.change (h : g.ok D v) (ha : ∀ x, D x → w x g.a = v x g.a)
    (hb : ∀ x, D x → w x g.b = v x g.b) (hd : ∀ x, D x → w x g.dst = v x g.dst) :
    g.ok D w :=
  Op.congr h (Same.of_eq ha) (Same.of_eq hb) (Same.of_eq hd)

private theorem Box.total (h : g.ok E v) :
    ∃ t, Op D g.conj (wire v g.a) (wire v g.b) t ∧ ∀ x, E x → t x = v x g.dst := by
  unfold Box.ok at h
  cases hc : g.conj <;> rw [hc] at h
  · obtain ⟨b,hb⟩ := (show Same E (wire v g.dst)
      (fun x => xor (v x g.a) (v x g.b)) from h).phase
    exact ⟨fun x => xor b (xor (v x g.a) (v x g.b)),Same.of_phase (b := b) (fun _ _ => rfl),
      fun x hx => (hb x hx).symm⟩
  obtain ⟨a,b,he⟩ := (show ∃ a b, Same E (wire v g.dst)
    (fun x => xor a (v x g.a) && xor b (v x g.b)) from h)
  obtain ⟨c,hc⟩ := he.phase
  refine ⟨fun x => xor c (xor a (v x g.a) && xor b (v x g.b)),?_,fun x hx => (hc x hx).symm⟩
  simp only [Op,ite_true]
  exact ⟨a,b,Same.of_phase (b := c) (fun _ _ => rfl)⟩

theorem Chain.total (h : Chain U G o) (hs : Sound E v G) (D : Domain) :
    ∃ w, Sound D w G ∧ (∀ i ∈ U, wire w i = wire v i) ∧ ∀ x, E x → w x = v x := by
  induction G generalizing U v with
  | nil => exact ⟨v,by simp [Sound],fun _ _ => rfl,fun _ _ => rfl⟩
  | cons g G ih =>
    obtain ⟨t,op,eq⟩ := Box.total (D := D) hs.head
    let u : Values := fun x i => if i = g.dst then t x else v x i
    have hu (x) (hx : E x) : u x = v x := by
      funext i; simp [u,eq x hx]; grind
    have fix (i) (hi : i ∈ U) : wire u i = wire v i := by
      funext x; exact ite_eq_right (fun e : i = g.dst => h.2.2.1 (e ▸ hi))
    have ht : Sound E u G := fun b hb => (hs.tail b hb).change
      (fun _ hx => congrFun (hu _ hx) _) (fun _ hx => congrFun (hu _ hx) _)
      (fun _ hx => congrFun (hu _ hx) _)
    obtain ⟨w,hw,hv,he⟩ := ih h.2.2.2 ht
    have old (i) (hi : i ∈ U) := (hv i (List.mem_cons_of_mem _ hi)).trans (fix i hi)
    refine ⟨w,?_,old,fun _ hx => (he _ hx).trans (hu _ hx)⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · unfold Box.ok
      rw [old _ h.1,old _ h.2.1,hv _ List.mem_cons_self,show wire u _ = t by
        funext x; exact ite_eq_left rfl]
      exact op
    exact hw _ hb

theorem Chain.snoc (h : Chain U G o) (ha : g.a ∈ U ++ ids G) (hb : g.b ∈ U ++ ids G)
    (hd : g.dst ∉ U ++ ids G) : Chain U (G ++ [g]) g.dst := by
  induction G generalizing U with
  | nil =>
    simp [ids] at ha hb hd
    exact ⟨ha,hb,hd,List.mem_cons_self⟩
  | cons a G ih =>
    refine ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2 ?_ ?_ ?_⟩ <;>
      simp_all [ids,or_left_comm]

theorem Chain.attach (h : Chain U G o) (hs : Sound D v G) (hp : p ∈ U ++ ids G)
    (he : Op D true (wire v p) (wire v o) s) :
    ∃ H r w, Chain U H r ∧ Sound D w H ∧ Same D s (wire w r) ∧
      (∀ i ∈ U, wire w i = wire v i) ∧ H.length = G.length + 1 := by
  obtain ⟨r,hr⟩ := fresh_bound (U ++ ids G)
  have ne (i) (hi : i ∈ U ++ ids G) := Nat.ne_of_lt (hr i hi)
  let w : Values := fun x i => if i = r then s x else v x i
  let g : Box := ⟨r,p,o,true⟩
  have keep (i) (hi : i ∈ U ++ ids G) : wire w i = wire v i := funext fun _ => ite_eq_right (ne i hi)
  have endv : wire w r = s := funext fun _ => ite_eq_left rfl
  refine ⟨G ++ [g],r,w,h.snoc (g := g) hp h.answer (fun hh => ne r hh rfl),?_,
    by rw [endv]; exact Same.refl _ _,fun i hi => keep i (List.mem_append_left _ hi),by simp⟩
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨ha,hb'⟩ := box_refs hb o
    unfold Box.ok
    rw [keep _ (h.cover _ ha),keep _ (h.cover _ hb'),
      keep _ (List.mem_append_right _ (mem_ids.mpr ⟨_,hb,rfl⟩))]
    exact hs _ hb
  rw [List.mem_singleton.mp hb]
  change Op D true (wire w p) (wire w o) (wire w r)
  rw [keep _ hp,keep _ h.answer,endv]
  exact he

#print axioms Chain.total
#print axioms Chain.attach

end KnuthNet
