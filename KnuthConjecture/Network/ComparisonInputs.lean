import KnuthConjecture.Network.SoloSymmetry

set_option autoImplicit false

/-! # Positions of primary inputs at conjunctions in the smaller comparison -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {c : Nat} {s : Row} {T : Box}

theorem BranchRow.internal (h : BranchRow σ n a q i j r p) (hg : g ∈ n.G) (ha : g.conj = true)
    (hq : g.reads q) (hc : g.reads c) : c ∉ n.X := by
  intro hx
  obtain ⟨_,hs⟩ := h.open_sum ⟨g,hg,ha,hq⟩
  exact SumPartner.impossible ⟨hs,hg,ha,hq,hx,hc⟩

namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem original (hg : g ∈ k.G) (hc : g.conj = true) (hx : x ∈ k.X) (he : g.reads x)
    (hi : x ≠ i) (hn : ¬Contact (n.turn q r) q x) :
    k.d x = 1 ∧ ∃ t ∈ n.G, t.conj = true ∧ t.reads x ∧ t.dst = g.dst := by
  obtain ⟨hx',hj⟩ := h.before hx
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (h.rename.gates ▸ (h.gates ▸ hg))
  have read : l.reads x :=
    he.imp (fun e => ((replaceName.eq hi _).mp e.symm).1.symm)
      (fun e => ((replaceName.eq hi _).mp e.symm).1.symm)
  obtain ⟨t,ht,ct,tx,eq⟩ := h.direct hx' hl hc read hn
  refine ⟨?_,_,ht,ct,tx,eq⟩
  have one := (h.ports h.balanced _ ht ct x hx' tx).1
  have le := h.trace.degree_of_width h.run.chain
    (fun s hs => (single_width h.basic q s (List.mem_of_mem_erase hs)).2)
    h.diff h.zero (h.old.symm ▸ hx') hn
  have pos := (h.eq.opt.used _ hx)
  have lower : 0 < k.d x := List.count_pos_iff.mpr pos
  have := h.turn.count (List.mem_append_left _ hx')
  rw [h.degree x hx,h.rename.degree (h.inputs ▸ hx) hi hj] at lower ⊢
  omega

theorem ports_after (hn : ∀ x ∈ k.X, AndInput k x → ¬Contact (n.turn q r) q x)
    (hm : ¬AndInput k i) : AndPorts k := by
  intro g hg hc
  have orig (x) (hx : x ∈ k.X) (hr : g.reads x) :=
    h.original hg hc hx hr (fun e => hm ⟨g,hg,hc,e ▸ hr⟩) (hn x hx ⟨g,hg,hc,hr⟩)
  intro x hx hr
  obtain ⟨dx,t,ht,ct,tx,eq⟩ := orig x hx hr
  refine ⟨dx,?_⟩
  intro y hy ry
  obtain ⟨_,s,hs,_,sy,eq'⟩ := orig y hy ry
  have e := h.fit.run.chain.same_box hs ht (eq'.trans eq.symm)
  exact (h.ports h.balanced _ ht ct _ (h.before hx).1 tx).2 _ (h.before hy).1 (e ▸ sy)

theorem la (ha : AndInput n q) (hk : AndPorts k) : LA k := by
  obtain ⟨v,hv⟩ := h.solo ha
  have := h.cmp.price
  have := h.big
  have rank : τ.Fp.length < σ.Fp.length := by have := h.cmp.rank;omega
  have sym := h.eq.smaller_symmetry (h.below.earlier rank) (h.below.symmetry _ h.cmp.clean rank)
    (h.cmp.balanced.mpr h.balanced) (by omega) h.later ⟨_,_,hv⟩ hk
  exact ((sym.classify h.eq.fit.run h.eq.reads h.cmp.clean (by have := h.later;omega)).resolve_left
    (hv.no_anti h.cmp.clean (by omega))).2

end PairTrace

#print axioms PairTrace.la
end KnuthNet
