import KnuthConjecture.Network.EightWire

set_option autoImplicit false

/-! # Two primary inputs must meet the same branching signal -/

namespace KnuthNet.Eight

open KnuthMatrix KnuthChart KnuthEquality

namespace Bad

variable {σ : State145} {n : Net} {a : Nat → Nat} {w : Bits} {L R : List Nat}
  {b : Nat → Sig} {i j : Nat} {g : Box} (h : Bad σ n a w L R)

include h

theorem enough (q : Nat) : ∃ i ∈ n.X, AndInput n i ∧ i ≠ q := by
  apply Classical.byContradiction
  intro no
  obtain ⟨b,m⟩ := h.fit.run.masks h.ordinary a
  let G := n.G.filter (usable w)
  have cost := h.rank m (q :: ids G) (by
    intro z _ zero g hg hc
    have e := (h.labels.gates _ hg).2 hc
    have still (i) (hr : g.reads i) (off : w i = false) : b i z = false := by
      rcases List.mem_append.mp (h.chain.cover _ (hr.ref hg n.o)) with hi|hi
      · have id : i = q := Classical.byContradiction fun ne => no ⟨_,hi,⟨g,hg,hc,hr⟩,ne⟩
        exact zero _ (id ▸ List.mem_cons_self)
      obtain ⟨k,hk,rfl⟩ := mem_ids.mp hi
      by_cases con : k.conj = true
      · rw [m.rule _ hk,ite_eq_left con]
      exact zero _ (List.mem_cons_of_mem _ (mem_ids.mpr
        ⟨_,List.mem_filter.mpr ⟨hk,by simp [usable,moving,off,con]⟩,rfl⟩))
    exact ⟨still _ (.inl rfl) e.1,still _ (.inr rfl) e.2⟩)
  rw [List.length_cons,ids,List.length_map] at cost
  have v : G.length ≤ 3 := h.few
  omega

theorem private_and (m : i ∈ n.X) (v : AndInput n i) :
    i ∈ n.X.filter (stays w) ∧ ∃ g ∈ n.G, g.conj = true ∧ Sole n.G n.o i g ∧
      ∃ q ∈ branches n.G n.o, w q = false ∧
        ((i = g.a ∧ q = g.b) ∨ (i = g.b ∧ q = g.a)) := by
  obtain ⟨g,hg,hc,read⟩ := v
  have one := (h.count m).trans (h.and_once hg hc m read)
  have e := (h.labels.gates _ hg).2 hc
  have off : w i = false := read.elim (fun v => v.symm ▸ e.1) (fun v => v.symm ▸ e.2)
  refine ⟨List.mem_filter.mpr ⟨m,by simp [stays,off]⟩,g,hg,hc,sole_of_count hg read one,?_⟩
  rcases read with rfl|rfl
  · exact ⟨_,(h.partner g hg hc).1 m,e.2,.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,(h.partner g hg hc).2 m,e.1,.inr ⟨rfl,rfl⟩⟩

theorem pair :
    ∃ i j k q g t, (n.X.filter (stays w)).Perm [i,j,k] ∧ q ∈ ids n.G ∧
      g ∈ n.G ∧ g.conj = true ∧ Sole n.G n.o i g ∧
      ((i = g.a ∧ q = g.b) ∨ (i = g.b ∧ q = g.a)) ∧
      t ∈ n.G ∧ Sole n.G n.o j t ∧ t.reads q := by
  obtain ⟨i,hi,vi,_⟩ := h.enough 0
  obtain ⟨j,hj,vj,ne⟩ := h.enough i
  obtain ⟨mi,g,hg,hc,gi,q,mq,zq,x⟩ := h.private_and hi vi
  obtain ⟨mj,t,ht,_,tj,u,mu,zu,y⟩ := h.private_and hj vj
  have := h.single_branch zq zu mq mu
  subst u
  have pr := (List.perm_cons_erase mi).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr mj)).cons _)
  have len := pr.length_eq
  rw [h.stay.len,List.length_cons,List.length_cons] at len
  obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp
    (by omega : (((n.X.filter (stays w)).erase i).erase j).length = 1)
  rw [hk] at pr
  exact ⟨i,j,k,q,g,t,pr,(List.mem_filter.mp mq).1,hg,hc,gi,x,ht,tj,y.symm.imp And.right And.right⟩

end Bad

end KnuthNet.Eight
