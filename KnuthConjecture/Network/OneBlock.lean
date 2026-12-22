import KnuthConjecture.Network.DegreeBound
import KnuthConjecture.Network.SharedInput

set_option autoImplicit false

/-! # Propagation with a single blocking gate -/

namespace KnuthNet

open KnuthMatrix

variable {U M : List Nat} {G : Program} {o q i r : Nat} {g b : Box} {f : Wiring}
  {n m : Net} {D : Domain} {A : Sig → Prop} {s : Sig}

theorem Chain.closed_marks (h : Chain U G o) (ha : Action f G) (hp : ∀ t ∈ G, t.a ∈ M → t.b ∈ M → t.dst ∈ M)
    (hu : ∀ i ∈ U, f i = none → i ∈ M)
    (hb : ∀ g ∈ G, blocked f g = true → g.dst ∈ M) :
    ∀ i ∈ U ++ ids G, f i = none → i ∈ M := by
  induction G generalizing U with
  | nil => simpa [ids] using hu
  | cons g G ih =>
    have head : f g.dst = none → g.dst ∈ M := by
      intro hd
      cases h1 : f g.a <;> cases h2 : f g.b
      · exact (hp _ List.mem_cons_self (hu _ h.1 h1) (hu _ h.2.1 h2))
      · exact hb _ List.mem_cons_self (by simp [blocked,hd,h1,h2])
      · exact hb _ List.mem_cons_self (by simp [blocked,hd,h1,h2])
      have := ha.head
      simp [Box.step,h1,h2,hd] at this
    intro i hi
    refine ih h.2.2.2 ha.tail (fun _ hm => hp _ (List.mem_cons_of_mem _ hm)) ?_
      (fun _ hm => hb _ (List.mem_cons_of_mem _ hm)) _ ?_
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact head
      exact hu t ht
    simpa [ids,or_assoc,or_left_comm,or_comm] using hi

/-- The only new marks are the specified single blocks, provided
    a pair of marks never meets. -/
theorem Chain.marks_in (h : Chain U G o) (ha : Action f G) (hp : Apart M G)
    (hu : ∀ i ∈ U, f i = none → i ∈ M)
    (hb : ∀ g ∈ G, blocked f g = true → g.dst ∈ M) :
    ∀ i ∈ U ++ ids G, f i = none → i ∈ M := by
  exact h.closed_marks ha (fun _ hg a b => (hp _ hg a b).elim) hu hb

theorem Chain.preimage (h : Chain U G o) (ha : Action f G)
    (hu : ∀ j ∈ U, f j = some i → j = i)
    (hc : ∀ g ∈ G, ∀ j, g.reads j → f j = none → g.reads i → f g.dst ≠ some i) :
    ∀ j ∈ U ++ ids G, f j = some i → j = i := by
  induction G generalizing U with
  | nil => simpa [ids] using hu
  | cons g G ih =>
    have head : f g.dst = some i → g.dst = i := by
      intro e
      have hh := ha.head
      cases ex : f g.a <;> cases ey : f g.b <;>
        simp only [Box.step,ex,ey,e,Option.some.injEq,reduceCtorEq,or_false] at hh
      · exact (hc g List.mem_cons_self _ (.inl rfl) ex
          (.inr (hu _ h.2.1 (ey.trans (congrArg some hh.symm))).symm) e).elim
      · exact (hc g List.mem_cons_self _ (.inr rfl) ey
          (.inl (hu _ h.1 (ex.trans (congrArg some hh.symm))).symm) e).elim
      exact hh.symm
    intro j hj
    refine ih h.2.2.2 ha.tail ?_ (fun _ hm => hc _ (List.mem_cons_of_mem _ hm)) _ ?_
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact head
      exact hu k hk
    simpa [ids,or_assoc,or_left_comm,or_comm] using hj

theorem Sole.lost (hs : Sole G o i g) (h : Chain U G o) (ha : Action f G)
    (hu : ∀ j ∈ U, f j = some i → j = i)
    (hd : f g.dst = none) (hq : g.reads q) (hm : f q = none) (hr : f o = some r) :
    i ∉ refs (rewrite f G) r := by
  have keep := h.preimage ha hu (by
    intro t ht j hj _ hi
    rw [hs.only _ ht hi,hd]
    simp)
  intro he
  rcases of_ref he with rfl | ⟨b,hb,hb'⟩
  · exact hs.out (keep _ h.answer hr).symm
  obtain ⟨t,ht,eq⟩ := List.mem_filterMap.mp hb
  obtain ⟨ea,eb,_⟩ := Box.of_image eq
  obtain ⟨ha',hb''⟩ := box_refs ht o
  have hit : t.reads i := hb'.imp
    (fun (e : i = b.a) => (keep _ (h.cover _ ha') (e.symm ▸ ea)).symm)
    (fun (e : i = b.b) => (keep _ (h.cover _ hb'') (e.symm ▸ eb)).symm)
  rw [hs.only _ ht hit] at ea eb
  rcases hq with rfl | rfl <;> simp [hm] at ea eb

theorem bonus.unique (hb : bonus f G o ≤ 1) (hg : g ∈ G) (he : blocked f g = true)
    (ht : b ∈ G) (hd : blocked f b = true) : b = g := by
  unfold bonus at hb
  rw [List.countP_eq_length_filter] at hb
  have hg' := List.mem_filter.mpr ⟨hg,he⟩
  have ht' := List.mem_filter.mpr ⟨ht,hd⟩
  have p := List.perm_cons_erase hg'
  rw [p.length_eq,List.length_cons] at hb
  have hn : ((G.filter (blocked f)).erase g).length = 0 := by omega
  have := p.mem_iff.mp ht'
  simpa [List.eq_nil_of_length_eq_zero hn] using this

theorem bonus.private_of_mark (hb : bonus f G o ≤ 1) (ha : 1 ≤ (G.countP (blocked f)))
    (hi : i ∈ ids G) (hf : f i = none) : (refs G o).count i ≤ 1 := by
  have hm : i ∈ (ids G).filter (fun j => (f j).isNone) :=
    List.mem_filter.mpr ⟨hi, by simp [hf]⟩
  have he : (refs G o).count i ≤ 1 + extra f G o := excess_at hm
  unfold bonus at hb
  omega

theorem Chain.first_block (h : Chain U G o) (ha : Action f G)
    (hp : Apart M G) (hu : ∀ i ∈ U, f i = none → i ∈ M)
    (hi : i ∈ ids G) (hf : f i = none) :
    ∃ b ∈ G, blocked f b = true ∧ ∃ q ∈ M, b.reads q := by
  induction G generalizing U with
  | nil => contradiction
  | cons g G ih =>
    by_cases hd : f g.dst = none
    · refine ⟨g,List.mem_cons_self,?_⟩
      cases h1 : f g.a <;> cases h2 : f g.b
      · exact (hp _ List.mem_cons_self (hu _ h.1 h1) (hu _ h.2.1 h2)).elim
      · exact ⟨by simp [blocked,hd,h1,h2],_,hu _ h.1 h1,.inl rfl⟩
      · exact ⟨by simp [blocked,hd,h1,h2],_,hu _ h.2.1 h2,.inr rfl⟩
      have := ha.head
      simp [Box.step,h1,h2,hd] at this
    obtain ⟨t,ht,he⟩ := ih h.2.2.2 ha.tail (fun _ hm => hp _ (List.mem_cons_of_mem _ hm))
      (fun _ he eq => hu _ ((List.mem_cons.mp he).resolve_left (fun e => hd (e ▸ eq))) eq)
      ((List.mem_cons.mp hi).resolve_left (fun e => hd (e ▸ hf)))
    exact ⟨_,List.mem_cons_of_mem _ ht,he⟩

theorem Box.reads.refs (he : g.reads q) (hg : g ∈ G) (o : Nat) : q ∈ KnuthNet.refs G o :=
  he.mem (box_refs hg o).1 (box_refs hg o).2

theorem Box.reads.marked (he : g.reads q) (hm : f q = none) :
    f g.a = none ∨ f g.b = none := by rcases he with rfl | rfl <;> simp [hm]

theorem Box.reads.blocked (he : g.reads q) (hm : f q = none) (hd : f g.dst = none)
    (hn : ∀ i, g.reads i → f i = none → i = q) (ne : g.a ≠ g.b) :
    KnuthNet.blocked f g = true := by
  have hh := he.marked hm
  have bad (ea : f g.a = none) (eb : f g.b = none) :=
    ne ((hn _ (.inl rfl) ea).trans (hn _ (.inr rfl) eb).symm)
  cases ea : f g.a <;> cases eb : f g.b <;> simp_all [KnuthNet.blocked]

theorem Opt.solo_block (h : Opt D s A n) (ho : ¬Fixed D s)
    (hq : q ∈ n.U) (ha : Action f n.G)
    (hm : ∀ i ∈ n.U, f i = none ↔ i = q) (hb : bonus f n.G n.o ≤ 1)
    (hg : g ∈ n.G) (hd : f g.dst = none) :
    blocked f g = true ∧ (refs n.G n.o).count g.dst ≤ 1 ∧
      ∀ i ∈ n.U ++ ids n.G, f i = none → i ∈ [q,g.dst] := by
  have ap : Apart [q] n.G := fun t ht a b => h.different ho _ ht
    ((List.mem_singleton.mp a).trans (List.mem_singleton.mp b).symm)
  obtain ⟨t,ht,he,z,hz,hr⟩ := h.run.chain.first_block ha ap
    (fun _ hu hf => List.mem_singleton.mpr ((hm _ hu).mp hf)) (mem_ids.mpr ⟨_,hg,rfl⟩) hd
  have hn := List.mem_singleton.mp hz
  subst z
  have head : f t.dst = none := by simp [blocked] at he; exact he.1
  have cnt := bonus.private_of_mark hb (by rw [List.countP_eq_length_filter]; exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ht,he⟩))
    (mem_ids.mpr ⟨_,ht,rfl⟩) head
  have apart : Apart [q,t.dst] n.G := by
    intro w hw h1 h2
    have := h.no_shared ht hw hr cnt
    simp at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact h.different ho _ hw (h1.trans h2.symm)
    · exact this (.inr h2.symm) (.inl h1.symm)
    · exact this (.inl h1.symm) (.inr h2.symm)
    exact h.different ho _ hw (h1.trans h2.symm)
  have hits := h.run.chain.marks_in ha apart (fun i hu e => List.mem_cons.mpr (.inl ((hm i hu).mp e)))
    (fun w hw e => by rw [bonus.unique hb ht he hw e]; simp)
  have hh := hits _ (List.mem_append_right _ (mem_ids.mpr ⟨_,hg,rfl⟩)) hd
  have eq := List.mem_singleton.mp ((List.mem_cons.mp hh).resolve_left (fun e =>
    h.run.chain.sep hq (mem_ids.mpr ⟨_,hg,e⟩)))
  have eg := h.run.chain.same_box hg ht eq
  subst t
  exact ⟨he,cnt,hits⟩

#print axioms Opt.solo_block

theorem InputTrace.no_private_gate (p : InputTrace D s n m [q] f)
    {E : Domain} {t : Sig} (ho : Opt E t A n) (hl : Live m.G m.o)
    (hq : q ∈ n.X) (hg : g ∈ n.G) (hr : g.reads q) (fix : f g.dst = none)
    (marks : ∀ i ∈ n.U ++ ids n.G, f i = none → i ∈ [q,g.dst])
    (hi : i ∈ ids n.G) (he : g.reads i) : 2 ≤ (refs n.G n.o).count i := by
  obtain ⟨b,hb,rfl⟩ := mem_ids.mp hi
  apply Nat.le_of_not_gt
  intro hn
  have hc := ho.run.chain
  have pos := List.count_pos_iff.mpr (he.refs hg n.o)
  have sole := sole_of_count hg he (show (refs n.G n.o).count b.dst = 1 by omega)
  have ok (j) (hj : b.reads j) : ∃ t, f j = some t := by
    cases e : f j with
    | some t => exact ⟨_,rfl⟩
    | none =>
      have hh := marks _ (hc.cover _ (hj.refs hb n.o)) e
      simp at hh
      rcases hh with rfl | eq
      · exact (ho.no_shared hb hg hj (by omega) he hr).elim
      exact (hc.no_cycle hb hg he (eq ▸ hj)).elim
  obtain ⟨x,hx⟩ := ok _ (.inl rfl)
  obtain ⟨y,hy⟩ := ok _ (.inr rfl)
  have mem : {b with a := x, b := y} ∈ m.G := by
    rw [p.prog]
    exact List.mem_filterMap.mpr ⟨_,hb,by simp [Box.image,hx,hy]⟩
  have init (t) (ht : t ∈ n.U) (e : f t = some b.dst) : t = b.dst :=
    (p.run.chain.sep (p.arrives t ht _ e) (mem_ids.mpr ⟨_,mem,rfl⟩)).elim
  have lost := sole.lost hc p.action init fix hr
    ((p.marks q (List.mem_append_left _ hq)).mpr (by simp)) p.output
  rw [← p.prog] at lost
  exact lost (hl {b with a := x, b := y} mem)

theorem InputTrace.no_private_primary (p : InputTrace D s n m [q] f)
    (hc : Chain n.U n.G n.o) (ho : Opt D s A m)
    (hq : q ∈ n.X) (hg : g ∈ n.G) (hr : g.reads q) (fix : f g.dst = none)
    (hi : i ∈ n.X) (ne : i ≠ q) (he : g.reads i) : 2 ≤ n.d i := by
  apply Nat.le_of_not_gt
  intro hn
  have pos := List.count_pos_iff.mpr (he.refs hg n.o)
  have hd := n.degree (List.mem_append_left _ hi)
  obtain ⟨unused,sole⟩ := Net.private_reader hi (show n.d i = 1 by omega) hg he
  have hi' : i ∈ m.X := by rw [p.inputs]; exact mem_omit.mpr ⟨hi,by simp [ne]⟩
  have init (t) (ht : t ∈ n.U) (e : f t = some i) : t = i := by
    rcases p.origin i hi' t ht e with e | ⟨r,hr,_,hri⟩
    · exact e
    exact (unused (List.mem_flatten.mpr ⟨_,hr,hri⟩)).elim
  have lost := sole.lost hc p.action init fix hr
    ((p.marks q (List.mem_append_left _ hq)).mpr (by simp)) p.output
  rw [← p.prog] at lost
  rcases List.mem_append.mp (ho.used i hi') with h | h
  · have := List.count_pos_iff.mpr h
    have := p.count i hi' init
    have := List.count_eq_zero.mpr unused
    omega
  exact lost (mem_ports.mp h).1

#print axioms InputTrace.no_private_gate
#print axioms InputTrace.no_private_primary

end KnuthNet
