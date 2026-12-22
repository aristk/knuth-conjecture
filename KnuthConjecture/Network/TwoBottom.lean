import KnuthConjecture.Network.FourFlow

set_option autoImplicit false

/-! # The two bottom gates at index four -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {X : List Nat} {G : Program} {o : Nat} {g k : Box}
  {σ : State145} {n : Net} {a : Nat → Nat}

theorem Chain.swap (h : Chain X (g :: k :: G) o) (hk : bottom X k = true) :
    Chain X (k :: g :: G) o := by
  obtain ⟨ha,hb⟩ := bottom_iff.mp hk
  obtain ⟨hg,hi,hj,_,_,hl,hc⟩ := h
  have hp : (k.dst :: g.dst :: X).Perm (g.dst :: k.dst :: X) := .swap _ _ _
  refine ⟨ha,hb,fun e => hl (List.mem_cons_of_mem _ e),List.mem_cons_of_mem _ hg,
    List.mem_cons_of_mem _ hi,?_,hc.change (fun _ _ h => hp.mem_iff.mp h)
      (fun _ h => hc.sep (hp.mem_iff.mpr h))⟩
  exact fun e => (List.mem_cons.mp e).elim (fun h => hl (List.mem_cons.mpr (.inl h.symm))) hj

theorem Fourth.single_second (h : Fourth σ n a) (he : n.G = g :: k :: G)
    (hk : bottom n.X k = true) (hl : k.conj = false) : (refs n.G n.o).count k.dst = 1 := by
  let m : Net := ⟨n.X,[],[],k :: g :: G,n.o,n.v⟩
  have hp : n.G.Perm m.G := by rw [he];exact List.Perm.swap _ _ _
  have ch : Chain n.X (g :: k :: G) n.o := he ▸ h.chain
  have run : Runs σ.Dom (target σ) m := plain h.fit.run.lin.inputs (ch.swap hk)
    (fun _ hi => h.fit.run.sound _ (hp.mem_iff.mpr hi)) h.fit.run.result
  have price : m.price = n.price := by simp [m,Net.price,Net.gates,h.rows,he]
  have opt : Opt σ.Dom (target σ) (Input σ) m :=
    ⟨run,⟨h.opt.src.input⟩,fun t ht hs => price ▸ h.opt.low t ht hs⟩
  have hb : Basic m :=
    ⟨⟨by simp [m],by simp [m],by simp [m,Solvent],by simp [m]⟩,opt.used,opt.live⟩
  have hm : Fourth σ m a :=
    ⟨⟨h.inst,h.large,by rw [price];exact h.price,opt,hb,h.reads,h.lowerIH,h.rankIH⟩,
      h.big,h.index,h.freeList,rfl⟩
  have hh : (refs (g :: G) n.o).count k.dst = 1 := hm.single_bottom rfl hl
  have hn := (ch.swap hk).fresh
  rw [he]
  simp only [refs,List.count_cons,beq_iff_eq,Ne.symm hn.1,Ne.symm hn.2,ite_false] at hh ⊢
  exact hh

namespace FourBad

variable (h : FourBad σ n a)
include h

theorem bottom_xor (hg : g ∈ n.G) (ht : bottom n.X g = true) : g.conj = false := by
  obtain ⟨ha,hb⟩ := bottom_iff.mp ht
  exact Bool.eq_false_iff.mpr fun hc => h.chain.sep hb
    (List.mem_filter.mp ((h.partner _ hg hc).1 ha)).1

/-- A private XOR at the bottom cannot enter a gate which has
    another primary argument. -/
theorem private_next (hg : g ∈ n.G) (ht : bottom n.X g = true)
    (hd : (refs n.G n.o).count g.dst = 1) (hk : k ∈ n.G) (hr : k.reads g.dst) :
    touches n.X k = false := by
  have hx := (bottom_iff.mp ht).1
  obtain ⟨l,hl,hr',hcase⟩ := h.reader hg (h.bottom_xor hg ht) (touches_iff.mpr (.inl hx))
  have eq := (sole_of_count hk hr hd).only _ hl hr'
  subst l
  rcases hcase with hc | hc
  · have notBranch : g.dst ∉ branches n.G n.o := by simp [branches,hd]
    have hn : g.dst ∉ n.X := fun e => h.chain.sep e (mem_ids.mpr ⟨_,hg,rfl⟩)
    obtain ⟨ha,hb⟩ := h.partner _ hk hc
    apply Bool.eq_false_iff.mpr
    intro ht
    apply notBranch
    rcases hr with e | e
    · rw [e] at hn ⊢; exact hb ((touches_iff.mp ht).resolve_left hn)
    rw [e] at hn ⊢; exact ha ((touches_iff.mp ht).resolve_right hn)
  exact hc

theorem second (he : n.G = g :: k :: G) : bottom n.X k = true ∧
    (refs n.G n.o).count g.dst = 1 ∧ (refs n.G n.o).count k.dst = 1 := by
  have ch : Chain n.X (g :: k :: G) n.o := he ▸ h.chain
  have hg : g ∈ n.G := by rw [he]; exact List.mem_cons_self
  have hk : k ∈ n.G := by rw [he]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hb := bottom_iff.mpr (And.intro ch.1 ch.2.1)
  have hc := h.single_bottom he (h.bottom_xor hg hb)
  have hn := ch.fresh
  have hd : (refs n.G n.o).count g.dst = 1 := by
    rw [he]; simpa [refs,Ne.symm hn.1,Ne.symm hn.2] using hc
  have ha := List.mem_cons.mp ch.2.2.2.1
  have hi := List.mem_cons.mp ch.2.2.2.2.1
  have ne := h.opt.different h.varies _ hk
  have ht : bottom n.X k = true := by
    rcases ha with ha | ha <;> rcases hi with hi | hi
    · exact (ne (ha.trans hi.symm)).elim
    · exact Bool.false_ne_true ((h.private_next hg hb hd hk (.inl ha.symm)).symm.trans
        (touches_iff.mpr (.inr hi))) |>.elim
    · exact Bool.false_ne_true ((h.private_next hg hb hd hk (.inr hi.symm)).symm.trans
        (touches_iff.mpr (.inl ha))) |>.elim
    exact bottom_iff.mpr ⟨ha,hi⟩
  exact ⟨ht,hd,h.single_second he ht (h.bottom_xor hk ht)⟩

theorem counts : (n.G.filter (bottom n.X)).length = 2 ∧
    excess (refs n.G n.o) (ids n.G) 1 = 1 ∧ σ.Fp.length ≤ 7 ∧
    (n.G.filter (fun g => !touches n.X g)).length = 2 ∧
    (∀ g ∈ n.G, touches n.X g = false → g.conj = true) := by
  obtain ⟨hl,hh,hd⟩ := h.totals
  obtain ⟨_,hg,he,_⟩ := h.dimensions
  have hf := h.six
  have hr := h.and_rank
  have ht := interior_le n.X n.G
  obtain ⟨g,G,hs,_,ha,hb,_⟩ := h.first
  have hn : G ≠ [] := by intro e;rw [hs,e] at hg;simp at hg
  obtain ⟨k,K,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hk := (h.second hs).1
  have hb' : 2 ≤ (n.G.filter (bottom n.X)).length := by
    rw [hs,List.filter_cons,List.filter_cons,ite_eq_left (bottom_iff.mpr ⟨ha,hb⟩),ite_eq_left hk]
    simp
  have hu := (List.filter_append_perm (touches n.X) n.G).length_eq
  rw [List.length_append] at hu
  refine ⟨by omega,by omega,by omega,by omega,fun j hj he => ?_⟩
  have hl' : interior n.X n.G = n.G.filter (fun g => !touches n.X g) :=
    List.filter_sublist.eq_of_length_le (by unfold interior at hr;omega)
  exact List.filter_eq_self.mp hl' _ (List.mem_filter.mpr ⟨hj,by simp [he]⟩)

theorem xor_reader (hg : g ∈ n.G) (hl : g.conj = false) :
    ∃ k ∈ n.G, k.reads g.dst ∧ k.conj = true := by
  have hi := h.counts.2.2.2.2
  obtain ⟨k,hk,he,hc⟩ := h.reader hg hl (by
    cases e : touches n.X g
    · exact (Bool.false_ne_true (hl.symm.trans (hi g hg e))).elim
    rfl)
  exact ⟨_,hk,he,hc.elim id (hi k hk)⟩

theorem private_xor (hg : g ∈ n.G) (hl : g.conj = false)
    (hd : (refs n.G n.o).count g.dst = 1) (hk : k ∈ n.G) (hr : k.reads g.dst) :
    k.conj = true := by
  obtain ⟨u,hu,he,hc⟩ := h.xor_reader hg hl
  exact (sole_of_count hk hr hd).only u hu he ▸ hc

theorem unique (hi : g ∈ n.G) (hj : k ∈ n.G) (he : g.dst ≠ k.dst)
    (hb : k.dst ∈ branches n.G n.o) : (refs n.G n.o).count g.dst = 1 := by
  have h1 := List.count_pos_iff.mpr (h.basic.live _ hi)
  have h2 := of_decide_eq_true (List.mem_filter.mp hb).2
  have hc := h.counts.2.1
  have ht := excess_pair (P := refs n.G n.o) (d := 1) h.chain.nd
    (mem_ids.mpr ⟨_,hi,rfl⟩) (mem_ids.mpr ⟨_,hj,rfl⟩) he
  omega

#print axioms counts

#print axioms second

end FourBad
end KnuthNet
