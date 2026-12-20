import KnuthConjecture.Network.LinkedContact

set_option autoImplicit false

/-! # An isolated primary transmission preserves the AND port condition -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n m k : Net} {a : Nat → Nat} {W : List Nat} {q s u : Nat}
  {f : Wiring}

theorem Chain.same_box {G : Program} {U : List Nat} {o : Nat} {g b : Box} (h : Chain U G o)
    (hg : g ∈ G) (hb : b ∈ G) (he : g.dst = b.dst) : g = b := by
  induction G generalizing U with
  | nil => contradiction
  | cons r G ih =>
    rcases List.mem_cons.mp hg with rfl | hg' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (h.2.2.2.sep List.mem_cons_self (mem_ids.mpr ⟨_,hb',he.symm⟩)).elim
    · exact (h.2.2.2.sep List.mem_cons_self (mem_ids.mpr ⟨_,hg',he⟩)).elim
    exact ih h.2.2.2 hg' hb'

theorem Projected.keep_ports (p : Projected τ n m k a q f) (chain : Chain n.U n.G n.o)
    (basic : Basic n) (hd : ∀ g ∈ n.G, g.a ≠ g.b) (ha : AndPorts n)
    (hn : ∀ i ∈ k.X, AndInput k i → ¬Contact n q i) : AndPorts k := by
  intro g hg hc
  have hg' := p.gates ▸ hg
  have orig (i) (hi : i ∈ k.X) (he : g.reads i) :
      k.d i = 1 ∧ ∃ b ∈ n.G, b.conj = true ∧ b.reads i ∧ b.dst = g.dst := by
    have hi' := (p.primary hi).1
    have nc := hn _ hi ⟨g,hg,hc,he⟩
    have hm : i ∈ m.X := p.inputs ▸ hi
    obtain ⟨b,hb,hc',he'⟩ := (p.trace.and_origin chain basic hd p.zero hm
      hg' hc he).resolve_left nc
    have := (ha _ hb hc' _ hi' he').1
    have := p.trace.degree_le chain basic hd p.zero hm nc
    have pos : 0 < m.d i := List.count_pos_iff.mpr (p.opt.used _ hm)
    have one : m.d i = 1 := by omega
    exact ⟨(p.degree i hi).trans one,p.trace.original chain basic hd p.zero
      hm one hg' hc he nc⟩
  intro i hi he
  obtain ⟨di,b,hb,hc',he',eq⟩ := orig i hi he
  refine ⟨di,?_⟩
  intro j hj hj'
  obtain ⟨_,r,hr,_,eh,eq'⟩ := orig j hj hj'
  have e := chain.same_box hb hr (eq.trans eq'.symm)
  exact (ha _ hb hc' _ (p.primary hi).1 he').2 _ (p.primary hj).1 (e.symm ▸ eh)

theorem Projected.and_ports (p : Projected τ n m k a q f) (h : Equality σ n a)
    (ha : AndPorts n) (hn : ∀ i ∈ n.X, i ≠ q → ¬Contact n q i) : AndPorts k :=
  p.keep_ports h.fit.run.chain h.basic (h.opt.different (nonconstant h.inst (by have := h.large; omega)))
    ha (fun _ hi _ => hn _ (p.primary hi).1 (p.primary hi).2.symm)

namespace ReadTriangle

variable (h : ReadTriangle σ n a W u q s)
include h

theorem and_ports (hn : ¬HasDirect σ) (ib : Below BalanceStep σ) (ip : Below PortStep σ) :
    AndPorts n := by
  have hl := h.linked hn ib ip
  obtain ⟨τ,hs⟩ := h.merge
  obtain ⟨ρ,he⟩ := h.exterior hs ib ip hn
  intro g hg hc
  have out (i) (hi : i ∈ n.X) (ei : i ≠ q) (ej : i ≠ s) :=
    hl.isolated _ (h.outside_mem i hi ei ej)
  have once (i) (hi : i ∈ n.X) (hr : g.reads i) : n.d i = 1 := by
    by_cases ei : i = q
    · exact ei.symm ▸ h.once
    by_cases ej : i = s
    · exact ej.symm ▸ h.swap.once
    exact (h.outside_degree h.big ip hl.rel.not_free hn hi (out _ hi ei ej)).2 ⟨_,hg,hc,hr⟩
  intro i hi hr
  refine ⟨once _ hi hr,?_⟩
  intro j hj hj'
  by_cases ei : i = q ∨ i = s
  · by_cases ej : j = q ∨ j = s
    · rcases ei with rfl | rfl <;> rcases ej with rfl | rfl
      · rfl
      · exact (h.no_joint hs he hg hc hr hj').elim
      · exact (h.no_joint hs he hg hc hj' hr).elim
      rfl
    exact (h.outside_partner h.big ip hl.rel.not_free hn hj
      (out _ hj (not_or.mp ej).1 (not_or.mp ej).2) hg hc hj' hi (once _ hi hr) hr).symm
  exact h.outside_partner h.big ip hl.rel.not_free hn hi
    (out _ hi (not_or.mp ei).1 (not_or.mp ei).2) hg hc hr hj (once _ hj hj') hj'

theorem no_contacts (hn : ¬HasDirect σ) (ib : Below BalanceStep σ) (ip : Below PortStep σ)
    (i) (hi : i ∈ n.X) (ne : i ≠ q) : ¬Contact n q i := by
  have hl := h.linked hn ib ip
  by_cases e : i = s
  · subst i
    intro c
    have lin : ¬AndInput n q := by
      rintro ⟨g,hg,hc,hr⟩
      obtain ⟨nr,sole⟩ := Net.private_reader h.left h.once hg hr
      rcases c with ⟨r,hm,_,hm',_⟩ | ⟨b,hb,hq,hs⟩
      · exact nr (List.mem_flatten.mpr ⟨_,hm,hm'⟩)
      exact h.ne ((h.and_ports hn ib ip _ hg hc _ h.left hr).2 _ h.right
        (sole.only b hb hq ▸ hs))
    obtain ⟨z,hz,hq,hs,rest⟩ := hl.pair
    apply hl.rel.not_free
    apply KnuthChart.balanced_free h.fit.inst
    apply h.balanced_of_symmetry (by have := h.big; omega) (by have := h.index4; omega)
    refine ⟨z,hz,fun e => by rw [e] at hq; contradiction,_,
      c.private_labels h.fit.run.chain h.left h.right h.ne.symm h.once h.swap.once lin,?_⟩
    intro l hm
    by_cases a' : l = q
    · simp [a',hq]
    by_cases b' : l = s
    · simp [b',hs]
    have inj {r} (hh : r ∈ n.X) :=
      h.reads.injective h.opt (nonconstant h.inst (by have := h.big; omega)) hm hh
    simp [a',b',rest _ (real_of_mem h.inst (h.reads _ hm).1)
      (fun e => a' (inj h.left e)) (fun e => b' (inj h.right e))]
  exact h.no_exterior_contact hl hn ib ip hi ne e

theorem direct (hp : 24 ≤ phi11 σ) (ib : Below BalanceStep σ) (ip : Below PortStep σ)
    (is : Below SymmetryStep σ) : HasDirect σ := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨τ,hs⟩ := h.merge
  obtain ⟨η,ht⟩ := h.swap.merge
  obtain ⟨_,_,_,p⟩ := h.project hs
  obtain ⟨_,_,_,r⟩ := h.swap.project ht
  have ha := h.and_ports hn ib ip
  apply hn
  apply h.dual hs ht p r
  · exact is _ hs.clean (by have := hs.rank; omega) (by have := hs.price; omega)
      (h.free_after hs ip hn) _ _ p.eq (p.and_ports h.toEquality ha (h.no_contacts hn ib ip))
  exact is _ ht.clean (by have := ht.rank; omega) (by have := ht.price; omega)
    (h.swap.free_after ht ip hn) _ _ r.eq (r.and_ports h.toEquality ha (h.swap.no_contacts hn ib ip))

end ReadTriangle

#print axioms ReadTriangle.direct

end KnuthNet
