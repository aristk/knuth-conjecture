import KnuthConjecture.Network.Middle

set_option autoImplicit false

/-! # The gate with two readers and the XORs entering the answer -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {J : Program} {u v m w g k b : Box} {i j : Nat}
  {σ : State145} {n : Net} {a : Nat → Nat}

theorem FourBad.same_branch (h : FourBad σ n a) (hi : i ∈ branches n.G n.o)
    (hj : j ∈ branches n.G n.o) : i = j := by
  obtain ⟨hi,hl⟩ := List.mem_filter.mp hi
  obtain ⟨hj,hr⟩ := List.mem_filter.mp hj
  apply Classical.byContradiction
  intro hn
  have := excess_pair (P := refs n.G n.o) (d := 1) h.chain.nd hi hj hn
  have := h.counts.2.1
  have := of_decide_eq_true hl
  have := of_decide_eq_true hr
  omega

structure Fan (σ : State145) (n : Net) (a : Nat → Nat)
    (u v m w : Box) (J : Program) (b : Box) : Prop extends TwoInterior σ n a u v m w J where
  forked : b.dst ∈ branches n.G n.o
  origin : b = m ∨ (b ∈ J ∧ b.conj = false ∧ prev n b = m.dst)

theorem TwoInterior.fan (h : TwoInterior σ n a u v m w J) :
    ∃ b, Fan σ n a u v m w J b := by
  obtain ⟨g,hg,hc⟩ := h.direct
  have hb := h.branch hg hc
  rcases h.source hg with he | ⟨b,hb',he⟩
  · exact ⟨m,h,he ▸ hb,.inl rfl⟩
  rw [he] at hb
  have ht : b.conj = false := Bool.eq_false_iff.mpr fun e =>
    h.chain.no_loop (h.sub hb') (h.same_branch (h.branch hb' e) hb ▸ (h.signal hb').2.2.1)
  refine ⟨b,h,hb,.inr ⟨hb',ht,?_⟩⟩
  rcases h.source hb' with e | ⟨k,hk,he'⟩
  · exact e
  have hr := (h.signal hb').2.2.1
  rw [he'] at hr
  have hn : k.dst ≠ b.dst := fun e => h.chain.no_loop (h.sub hb') (e ▸ hr)
  have hc' : k.conj = true := by
    cases e : k.conj
    · have h1 := h.unique (h.sub hk) (h.sub hb') hn hb
      exact (Bool.false_ne_true (ht.symm.trans (h.private_xor (h.sub hk) e h1 (h.sub hb') hr))).elim
    rfl
  have h2 := h.same_branch (h.branch hk hc') hb
  exact (h.chain.no_cycle (h.sub hk) (h.sub hb') hr (h2 ▸ (h.signal hk).2.2.1)).elim

def FinalXor (J : Program) (b g : Box) : Prop := g ∈ J ∧ g.conj = false ∧ g.dst ≠ b.dst

namespace Fan

variable (h : Fan σ n a u v m w J b)
include h

theorem memB : b ∈ n.G :=
  h.origin.elim (fun e => e.symm ▸ h.mem.2.2.1) (fun e => h.sub e.1)

theorem partnerB (hg : g ∈ J) (hc : g.conj = true) : prev n g = b.dst :=
  h.same_branch (h.branch hg hc) h.forked

theorem off (hg : g ∈ J) (hc : g.conj = true) : g.dst ≠ b.dst := by
  intro he
  have hr := (h.signal hg).2.2.1
  rw [h.partnerB hg hc,← he] at hr
  exact h.chain.no_loop (h.sub hg) hr

theorem final (hg : FinalXor J b g) : w.reads g.dst := by
  obtain ⟨k,hk,hr,hc⟩ := h.xor_reader (h.sub hg.1) hg.2.1
  rcases h.receiver hg.1 hk hr with ⟨hk,he⟩ | he
  · exact (hg.2.2 (he.trans (h.partnerB hk hc))).elim
  exact he ▸ hr

theorem only (hg : FinalXor J b g) : Sole n.G n.o g.dst w :=
  sole_of_count h.mem.2.2.2 (h.final hg) (h.unique (h.sub hg.1) h.memB hg.2.2 h.forked)

theorem parent (hg : FinalXor J b g) : prev n g = b.dst ∨
    ∃ k ∈ J, k.conj = true ∧ prev n g = k.dst := by
  have hr := (h.signal hg.1).2.2.1
  rcases h.source hg.1 with he | ⟨k,hk,he⟩
  · rw [he] at hr
    rcases h.origin with e | ⟨hb,hc,hp⟩
    · exact .inl (he.trans (congrArg Box.dst e.symm))
    have hn : m.dst ≠ b.dst := fun e => h.names.2.1 (mem_ids.mpr ⟨_,hb,e.symm⟩)
    have h1 := h.unique h.mem.2.2.1 h.memB hn h.forked
    have hh := (h.signal hb).2.2.1
    rw [hp] at hh
    have eq := (sole_of_count h.memB hh h1).only g (h.sub hg.1) hr
    exact (hg.2.2 (congrArg Box.dst eq)).elim
  rw [he] at hr
  by_cases hn : k.dst = b.dst
  · exact .inl (he.trans hn)
  cases hc : k.conj
  · exact (h.notW hg.1 ((h.only ⟨hk,hc,hn⟩).only _ (h.sub hg.1) hr)).elim
  exact .inr ⟨k,hk,hc,he⟩

theorem path (hg : g ∈ J) (hc : g.conj = true) :
    w.reads g.dst ∨ ∃ k, FinalXor J b k ∧ prev n k = g.dst := by
  have hn : g.dst ≠ n.o := by
    rw [← h.finish]
    exact fun e => h.names.2.2.1 (mem_ids.mpr ⟨_,hg,e⟩)
  obtain ⟨k,hk,hr⟩ := (of_ref (h.basic.live _ (h.sub hg))).resolve_left hn
  rcases h.receiver hg hk hr with ⟨hk',he⟩ | he
  · have hc' : k.conj = false :=
      Bool.eq_false_iff.mpr fun e => h.off hg hc (he.trans (h.partnerB hk' e))
    refine .inr ⟨k,⟨hk',hc',?_⟩,he.symm⟩
    intro he'
    have hb := h.chain.same_gate hk h.memB he'
    subst k
    have hr' := (h.signal hg).2.2.1
    rw [h.partnerB hg hc] at hr'
    exact h.chain.no_cycle (h.sub hg) h.memB hr hr'
  exact .inl (he ▸ hr)

#print axioms parent
#print axioms path

end Fan
end KnuthNet
