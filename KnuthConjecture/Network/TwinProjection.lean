import KnuthConjecture.Network.OneTriangle
import KnuthConjecture.Network.FreeColumn

set_option autoImplicit false

/-! # The same projection on both sides of a linear primary -/

namespace KnuthNet

open KnuthMatrix

variable {U : List Nat} {G : Program} {o r i j q : Nat} {f : Wiring} {g : Box}
  {D E : Domain} {s t : Sig} {n m : Net} {v : Values}

private theorem Box.rephase (h : g.ok E v) (ha : g.step f) (hn : f g.dst ≠ none)
    (hl : f g.a = none ∨ f g.b = none → g.conj = false)
    (hu : Same E (wire v g.a) (signal v (f g.a)))
    (hw : Same E (wire v g.b) (signal v (f g.b))) :
    Same E (wire v g.dst) (signal v (f g.dst)) := by
  have he := Op.congr h hu.symm hw.symm (Same.refl _ _)
  cases ea : f g.a <;> cases eb : f g.b <;> simp only [Box.step,ea,eb] at ha
  · contradiction
  · rw [ha.resolve_right hn]
    rw [hl (.inl ea),ea,eb] at he
    simpa [Op,signal] using he
  · rw [ha.resolve_right hn]
    rw [hl (.inr eb),ea,eb] at he
    simpa [Op,signal] using he
  rw [ha]
  exact Same.refl _ _

private theorem Chain.rephase (h : Chain U G o) (ha : Action f G) (hs : Sound E v G)
    (hn : ∀ i ∈ ids G, f i ≠ none)
    (hl : ∀ g ∈ G, f g.a = none ∨ f g.b = none → g.conj = false)
    (hv : Faithful E v f U) : Faithful E v f (U ++ ids G) := by
  induction G generalizing U with
  | nil => simpa [ids] using hv
  | cons g G ih =>
    have hh := Box.rephase hs.head ha.head (hn _ List.mem_cons_self) (hl g List.mem_cons_self)
      (hv _ h.1) (hv _ h.2.1)
    have ht := ih h.2.2.2 ha.tail hs.tail (fun _ hm => hn _ (List.mem_cons_of_mem _ hm))
      (fun _ hm => hl _ (List.mem_cons_of_mem _ hm)) (by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hh
        exact hv _ hi)
    intro i hi
    exact ht _ (by simpa [ids,or_assoc,or_left_comm,or_comm] using hi)

theorem count_rewrite (hr : f o = some r)
    (hk : ∀ t ∈ refs G o, f t = some i → t = i) :
    (refs (rewrite f G) r).count i ≤ (refs G o).count i := by
  induction G with
  | nil =>
    by_cases h : r = i
    · subst r
      simp [rewrite,refs,hk _ (answer_ref _ _) hr]
    simp [rewrite,refs,h]
  | cons g G ih =>
    have hh := ih (fun _ hm => hk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    have fee (a b) (ha : a ∈ refs (g :: G) o) (hb : f a = some b) :
        (if (b == i) = true then 1 else 0) ≤ if (a == i) = true then 1 else 0 := by
      by_cases e : b = i
      · subst b; simp [hk _ ha hb]
      simp [e]
    cases he : g.image f with
    | none =>
      rw [show rewrite f (g :: G) = rewrite f G by simp [rewrite,he],
        refs,List.count_cons,List.count_cons]
      omega
    | some b =>
      obtain ⟨ea,eb,_⟩ := Box.of_image he
      have := fee _ _ List.mem_cons_self ea
      have := fee _ _ (List.mem_cons_of_mem _ List.mem_cons_self) eb
      rw [show rewrite f (g :: G) = b :: rewrite f G by simp [rewrite,he],
        refs,refs,List.count_cons,List.count_cons,List.count_cons,List.count_cons]
      omega

namespace InputTrace

theorem twin (h : InputTrace D s n m [q] f) (hr : Runs E t n)
    (hd : ∀ g ∈ n.G, g.a ≠ g.b) (hb : bonus f n.G n.o = 0)
    (hf : Fixed E (n.port q)) (hl : ¬AndInput n q) : Runs E t m := by
  obtain ⟨hh,hv⟩ := h.transport hr.holds (by simpa)
  have no := hr.chain.no_mark h.action hd (fun g hg => Bool.eq_false_iff.mpr fun e => by
    have := bonus.block hg e n.o; omega)
    (q := q) (fun _ hu he => List.mem_singleton.mp ((h.marks _ hu).mp he))
  have mark (i) (hi : i ∈ refs n.G n.o) (he : f i = none) : i = q := by
    rcases List.mem_append.mp (hr.chain.cover _ hi) with hi | hi
    · exact List.mem_singleton.mp ((h.marks _ hi).mp he)
    exact (no i hi he).elim
  have he := hr.chain.rephase h.action hr.sound no (by
    intro g hg hm
    apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨ha,hb⟩ := box_refs hg n.o
    exact hl ⟨_,hg,e,hm.imp (fun e => (mark _ ha e).symm) (fun e => (mark _ hb e).symm)⟩) hv
  refine ⟨h.run.lin,by rw [h.val]; exact hh,h.run.wide,h.run.chain,?_,?_⟩
  · rw [h.val,h.prog]
    exact hr.chain.rewrite_sound hr.sound he
  have hv := he _ hr.chain.answer
  rw [h.output] at hv
  rw [Net.port,h.val]
  exact hr.result.trans hv

theorem degree_of_width (h : InputTrace D s n m [q] f) (hr : Chain n.U n.G n.o) (hw : ∀ r ∈ n.R, (omitNames [q] r).length = 2 → r.length = 3 ∧ q ∈ r)
    (hd : ∀ g ∈ n.G, g.a ≠ g.b) (hb : bonus f n.G n.o = 0)
    (hi : i ∈ m.X) (hn : ¬Contact n q i) : m.d i ≤ n.d i := by
  have hx := hi
  rw [h.inputs] at hx
  have hu : i ∈ n.U := List.mem_append_left _ (mem_omit.mp hx).1
  have no := hr.no_mark h.action hd (fun g hg => Bool.eq_false_iff.mpr fun e => by
    have := bonus.block hg e n.o; omega)
    (q := q) (fun _ hu he => List.mem_singleton.mp ((h.marks _ hu).mp he))
  have hf (t) (ht' : t ∈ n.U) (he : f t = some i) : t = i := by
    rcases h.origin _ hi _ ht' he with e | ⟨r,hr,h2,hi⟩
    · exact e
    obtain ⟨h3,hq⟩ := hw r hr h2
    exact (hn (.inl ⟨_,hr,h3,hq,hi⟩)).elim
  have hk := hr.keep_primary h.action hu hf (q := q) (by
    intro t ht he
    rcases List.mem_append.mp ht with hr | hr
    · exact List.mem_singleton.mp ((h.marks _ hr).mp he)
    exact (no t hr he).elim)
    (fun b h r s => hn (.inr ⟨_,h,r,s⟩))
  rw [m.degree (List.mem_append_left _ hi),n.degree hu,h.prog]
  exact Nat.add_le_add (h.count _ hi hf) (count_rewrite h.output
    fun t ht => hk t (hr.cover _ ht))

theorem degree_le (h : InputTrace D s n m [q] f) (hr : Chain n.U n.G n.o) (ht : Basic n)
    (hd : ∀ g ∈ n.G, g.a ≠ g.b) (hb : bonus f n.G n.o = 0)
    (hi : i ∈ m.X) (hn : ¬Contact n q i) : m.d i ≤ n.d i := by
  exact h.degree_of_width hr (fun r he => (single_width ht q r he).2) hd hb hi hn

end InputTrace

#print axioms InputTrace.twin
#print axioms InputTrace.degree_le

end KnuthNet
