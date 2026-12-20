import KnuthConjecture.Network.HighBalance

set_option autoImplicit false

/-! # The exposed outputs feed a common AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {n m k : Net} {a : Nat → Nat} {q p l r u i j : Nat}
  {W : List Nat} {b : Bool}

theorem Ports.pair (port : Ports σ n a) (h : Equality σ n a)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (hd : Direct σ u (a i) (a j)) :
    ∃ g ∈ n.G, g.conj = true ∧ g.reads i ∧ g.reads j := by
  obtain ⟨v,x,y,hm,hu⟩ := port _ (hd.rel.real _ List.mem_cons_self) hd.rel.not_isolated
  obtain ⟨hc,he,_⟩ := hm.direct.group h.inst hu hd.rel
  obtain ⟨g,hg,ha,hx,hy⟩ := hm.shared
  have read (t) (ht : t ∈ n.X) (rel : a t ∈ [v,a x,a y]) : g.reads t := by
    have ne : a t ≠ v := fun e => hm.unread (List.mem_map.mpr ⟨_,ht,e⟩)
    have nc := nonconstant h.inst (by have := h.large; omega)
    simp [ne] at rel
    rcases rel with ex | ey
    · rwa [h.reads.injective h.opt nc ht hm.left ex]
    rwa [h.reads.injective h.opt nc ht hm.right ey]
  exact ⟨g,hg,ha,read _ hi hc,read _ hj he⟩

namespace HighPair

variable (h : HighPair σ τ n m a q p l r u i j b W)
include h

theorem project :
    ∃ t k f d, Projected τ m t k d q f ∧ d l = a i ∧ d r = a j ∧ Ports τ k d := by
  have g := h.prim
  have hp := h.big
  have hc : phi11 τ = phi11 σ - 4 := by
    rw [h.chart]
    exact (primary_forms h.inst h.free g.real g.pivot g.odd b).2.2
  have hr : τ.Fp.length < σ.Fp.length := by
    rw [h.chart]
    exact Nat.le_of_eq (cut_dim11 _ g.pivot b)
  have cut := h.face.sub
  have run := (h.run.restrict cut.dom).target (sub_target h.fit.inst cut)
  have fixed : Fixed τ.Dom (n.port q) := by rw [h.chart]; exact g.fixed b
  let d := fun t => if t = l then a i else if t = r then a j else a t
  have el : d l = a i := by simp [d]
  have er : d r = a j := by have := h.dist; simp at this; simp [d,Ne.symm this.2]
  have same {v w} (ht : w ∈ n.X)
      (hs : Same σ.Dom (m.port v) (fun x => xor (n.v x q) (n.v x w))) :
      Same τ.Dom (m.port v) (coord (a w)) := by
    apply (hs.restrict cut.dom).trans
    apply Same.trans _ ((h.reads _ ht).2.restrict cut.dom)
    exact Same.of_diff fun x hx y hy => by rw [xor_exchange,show n.v x q = n.v y q from
      fixed.eq hx hy,Bool.xor_self,Bool.false_xor]; rfl
  have reads (t) (ht : t ∈ m.X) (hne : t ≠ q) :
      d t ∈ τ.Re ∧ Same τ.Dom (m.port t) (coord (d t)) := by
    by_cases hl : t = l
    · rw [hl,el]
      exact ⟨h.direct.rel.pair.left,same h.left h.first_wire⟩
    by_cases hv : t = r
    · rw [hv,er]
      exact ⟨h.direct.rel.pair.right,same h.right h.second_wire⟩
    have old := (h.rest t ht hl hv).1
    rw [show d t = a t by simp [d,hl,hv],Net.port,h.val]
    refine ⟨?_,(h.reads _ old).2.restrict cut.dom⟩
    rw [h.chart]
    apply ((isolated_of_free h.free g.real).primary h.inst g.real (by omega) g.pivot g.odd b).real _ |>.mpr
    exact ⟨h.read_real (List.mem_map_of_mem old),fun e =>
      hne (h.reads.injective h.opt (nonconstant h.inst (by omega)) old g.input e)⟩
  have := h.price
  have := h.cost
  have := h.one
  obtain ⟨t,k,f,pr⟩ := h.lowerIH.project h.rankIH h.mem h.tidy run h.face.clean (by omega) hr
    (by omega) (by rwa [Net.port,h.val]) reads
  exact ⟨t,k,f,d,pr,el,er,h.below.ports _ h.face.clean hr _ _ pr.eq⟩

theorem no_contact {v} (hv : v ∈ m.X) (ext : v ∉ m.R.flatten) (ne : q ≠ v) :
    ¬Contact m q v := by
  intro con
  have row := con.row h.packed h.mem hv (by rw [h.gates]; exact h.linear) ne
  obtain ⟨_,hm,_,_,he⟩ := row
  exact ext (List.mem_flatten.mpr ⟨_,hm,he⟩)

theorem gate : m.d l = 1 ∧ m.d r = 1 ∧ ∃ g ∈ m.G, g.conj = true ∧ g.reads l ∧ g.reads r := by
  obtain ⟨ρ,he⟩ := h.equalize
  obtain ⟨dl,dr,_⟩ := h.tight he
  obtain ⟨t,k,f,d,pr,el,er,ports⟩ := h.project
  have nd := h.dist
  simp at nd
  have kl : l ∈ k.X := by
    rw [pr.inputs,pr.trace.inputs]
    exact mem_omit.mpr ⟨h.first,by simp [Ne.symm nd.1.1]⟩
  have kr : r ∈ k.X := by
    rw [pr.inputs,pr.trace.inputs]
    exact mem_omit.mpr ⟨h.second,by simp [Ne.symm nd.1.2]⟩
  have direct : Direct τ u (d l) (d r) := by rw [el,er]; exact h.direct
  obtain ⟨g,hg,hc,hl,hr⟩ := ports.pair pr.eq kl kr direct
  have diff : ∀ g ∈ m.G, g.a ≠ g.b := by
    rw [h.gates]
    exact h.opt.different (nonconstant h.inst (by have := h.big; omega))
  have lift {v} (hv : v ∈ k.X) (read : g.reads v) (hn : ¬Contact m q v) := by
    have ht : v ∈ t.X := pr.inputs ▸ hv
    have pos : 0 < t.d v := List.count_pos_iff.mpr (pr.opt.used _ ht)
    have one : t.d v = 1 := by
      have := pr.trace.degree_le h.run.chain h.tidy diff pr.zero ht hn
      rcases read with e | e
      all_goals
        have : v = l ∨ v = r := by unfold Box.reads at hl hr; grind
        rcases this with rfl | rfl <;> omega
    exact pr.trace.original h.run.chain h.tidy diff pr.zero ht one (pr.gates ▸ hg) hc read hn
  obtain ⟨a,ha,ca,la,ea⟩ := lift kl hl (h.no_contact h.first (h.external dl) nd.1.1)
  obtain ⟨z,hz,_,rz,ez⟩ := lift kr hr (h.no_contact h.second (h.external' dr) nd.1.2)
  obtain rfl := h.run.chain.same_box ha hz (ea.trans ez.symm)
  exact ⟨dl,dr,_,ha,ca,la,rz⟩

end HighPair

#print axioms HighPair.gate

end KnuthNet
