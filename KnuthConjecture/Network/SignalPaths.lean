import KnuthConjecture.Network.SiblingSearch
import KnuthConjecture.Network.PrunedBudget

set_option autoImplicit false

/-! # Propagation of a change through a common gate -/

namespace KnuthNet

open KnuthMatrix

variable {G J : Program} {o r i j : Nat} {U X P L : List Nat} {b g : Box}
  {D : Domain} {v : Values} {x y : Bits} {f : Wiring}

def Box.reads (g : Box) (i : Nat) : Prop := i = g.a ∨ i = g.b

structure Sole (G : Program) (o i : Nat) (g : Box) : Prop where
  out : i ≠ o
  only : ∀ b ∈ G, b.reads i → b = g

theorem sole_of_count (hg : g ∈ G) (hr : g.reads i) (hi : (refs G o).count i = 1) :
    Sole G o i g := by
  induction G with
  | nil => contradiction
  | cons h G ih =>
    have dec (k : Box) (hk : k ∈ G) (hr : k.reads i) : i ∈ refs G o := by
      obtain ⟨ha,hb⟩ := box_refs hk o
      exact hr.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
    have h' (he : h.reads i) : i ∉ refs G o := by
      intro hm
      have := List.count_pos_iff.mpr hm
      rw [refs,List.count_cons,List.count_cons] at hi
      rcases he with rfl | rfl <;> simp only [beq_self_eq_true,ite_true] at hi <;> omega
    rcases List.mem_cons.mp hg with rfl | hg
    · refine ⟨fun e => h' hr (e.symm ▸ answer_ref G o), fun b hb he => ?_⟩
      exact (List.mem_cons.mp hb).resolve_right (fun hb' => h' hr (dec b hb' he))
    have hn : ¬h.reads i := fun e => h' e (dec g hg hr)
    obtain ⟨ha,hb⟩ := not_or.mp hn
    obtain ⟨ho,hu⟩ := ih hg (by simpa [refs,Ne.symm ha,Ne.symm hb] using hi)
    refine ⟨ho,fun b hb hr => hu b ?_ hr⟩
    exact (List.mem_cons.mp hb).resolve_left (fun e => hn (e ▸ hr))

theorem Siblings.sole (h : Siblings G o i j) :
    ∃ b ∈ G, ((i = b.a ∧ j = b.b) ∨ (i = b.b ∧ j = b.a)) ∧ Sole G o i b ∧ Sole G o j b := by
  obtain ⟨hi,hj,b,hb,he⟩ := h
  exact ⟨b,hb,he,sole_of_count hb (he.imp And.left And.left) hi,
    sole_of_count hb (he.symm.imp And.right And.right) hj⟩

theorem Chain.track_change (h : Chain U G o) (hs : Sound D v G) (hx : D x) (hy : D y)
    (Q : Nat → Prop) (hi : ∀ i ∈ U, v x i ≠ v y i → Q i)
    (hg : ∀ g ∈ G, v x g.dst ≠ v y g.dst → Q g.a ∨ Q g.b → Q g.dst) :
    v x o ≠ v y o → Q o := by
  induction G generalizing U with
  | nil => exact hi _ h
  | cons g G ih =>
    apply ih h.2.2.2 hs.tail _ (fun b hb => hg b (List.mem_cons_of_mem _ hb))
    intro i hm he
    rcases List.mem_cons.mp hm with rfl | hm
    · apply hg g List.mem_cons_self he
      apply Classical.or_iff_not_imp_left.mpr
      intro ha
      apply hi _ h.2.1
      intro hb
      have he' := Classical.byContradiction fun hn => ha (hi _ h.1 hn)
      obtain ⟨F,hF⟩ := Box.table hs.head
      exact he (hF.agree hx hy (by rw [hb,he']))
    exact hi _ hm he

theorem Sole.change (h : Sole G o i g) (h' : Sole G o j g)
    (hc : Chain U G o) (hs : Sound D v G) (hx : D x) (hy : D y)
    (hi : ∀ t ∈ U, v x t ≠ v y t → t = i ∨ t = j)
    (ho : v x o ≠ v y o) : v x g.dst ≠ v y g.dst := by
  intro hn
  apply (not_or.mpr ⟨Ne.symm h.out,Ne.symm h'.out⟩ : ¬(o = i ∨ o = j))
  refine hc.track_change hs hx hy (fun t => t = i ∨ t = j) hi ?_ ho
  intro b hb he hm
  have eq : b = g := by
    rcases hm with (e | e) | (e | e)
    · exact h.only _ hb (.inl e.symm)
    · exact h'.only _ hb (.inl e.symm)
    · exact h.only _ hb (.inr e.symm)
    exact h'.only _ hb (.inr e.symm)
  exact (he (eq.symm ▸ hn)).elim

/-- On the opposite side the old signals can take arbitrary new
    values. If an input was never discarded, a change from that
    input must still reach its sole surviving reader. -/
theorem Routing.change (h : Routing f G J P L) (hb : Sole J r j b)
    (hl : j ∉ L) (hf : f o = some r)
    (hc : Chain U G o) (hs : Sound D v G) (hx : D x) (hy : D y)
    (hi : ∀ t ∈ U, v x t ≠ v y t → f t = some j)
    (ho : v x o ≠ v y o) : v x b.dst ≠ v y b.dst := by
  intro hn
  apply hb.out
  symm
  apply Option.some.inj
  rw [← hf]
  refine hc.track_change hs hx hy (fun t => f t = some j) hi ?_ ho
  intro g hg he hm
  rcases h.carry g hg j hm hl with ⟨d,hd,hi'⟩ | he'
  · obtain ⟨ha,hb',hgd,_⟩ := Box.of_image hi'
    have hdb : d = b := hb.only d hd
      (hm.imp (fun e => Option.some.inj (e.symm.trans ha)) (fun e => Option.some.inj (e.symm.trans hb')))
    rw [hgd,hdb] at he
    exact (he hn).elim
  exact he'.1

theorem Routing.direct (h : Routing f G J P L) (hc : Chain U G o)
    (hp : i ∉ P) (hu : ∀ t ∈ U, f t = some i → t = i)
    (t) (ht : t ∈ refs G o) (he : f t = some i) : t = i := by
  rcases List.mem_append.mp (hc.cover t ht) with ht | ht
  · exact hu t ht he
  obtain ⟨d,hd,rfl⟩ := mem_ids.mp ht
  exact Classical.byContradiction fun hn => hp (h.transmits _ hd _ he hn)

#print axioms Routing.change
#print axioms Sole.change

end KnuthNet
