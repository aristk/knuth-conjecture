import KnuthConjecture.Network.ComparisonPorts

set_option autoImplicit false

/-! # Transmission to both sides of the projected conjunction -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem apart : Apart [q] (n.turn q r).G := fun _ hg a b =>
  h.diff _ hg ((List.mem_singleton.mp a).trans (List.mem_singleton.mp b).symm)

theorem direct (hx : x ∈ n.X) (hg : g ∈ m.G) (ha : g.conj = true) (hu : g.reads x)
    (hn : ¬Contact (n.turn q r) q x) :
    ∃ t ∈ n.G, t.conj = true ∧ t.reads x ∧ t.dst = g.dst := by
  have hr := h.run.chain
  have hi : x ∈ m.X := h.old.symm ▸ hx
  have no := hr.no_internal h.trace.action h.apart (fun _ hu => (h.trace.marks _ hu).mp) h.zero
  have hf : ∀ t ∈ (n.turn q r).U, f t = some x → t = x := by
    intro t ht he
    rcases h.trace.origin _ hi _ ht he with e | ⟨s,hs,h2,hi⟩
    · exact e
    obtain ⟨h3,hq⟩ := (single_width h.basic q _ (List.mem_of_mem_erase hs)).2 h2
    exact (hn (.inl ⟨_,hs,h3,hq,hi⟩)).elim
  have hh (t) (ht : t ∈ (n.turn q r).U ++ ids (n.turn q r).G) (he : f t = none) : t = q := by
    rcases List.mem_append.mp ht with hr | hr
    · exact List.mem_singleton.mp ((h.trace.marks _ hr).mp he)
    exact (no t hr he).elim
  have keep := hr.keep_primary h.trace.action (h.turn.names.mem_iff.mp
    (List.mem_append_left _ hx)) hf hh (fun b he r s => hn (.inr ⟨_,he,r,s⟩))
  rw [h.trace.prog] at hg
  obtain ⟨t,ht,he⟩ := List.mem_filterMap.mp hg
  obtain ⟨ea,eb,ed,ec⟩ := Box.of_image he
  obtain ⟨hm,hm'⟩ := box_refs ht (n.turn q r).o
  refine ⟨_,ht,ec.trans ha,?_,ed⟩
  rcases hu with hu | hu
  · exact .inl (keep _ (hr.cover _ hm) (hu.symm ▸ ea)).symm
  exact .inr (keep _ (hr.cover _ hm') (hu.symm ▸ eb)).symm

theorem length : 5 < σ.Re.length := by
  have := h.toMainCase.six
  have := phi_le h.fit.inst
  rw [phi11,h.inst.noAux] at this
  omega

theorem moved (hm : Mounted τ k a u x y) :
    ∃ v w, σ.Dom v ∧ σ.Dom w ∧ xor11 (a i) (a j) v = !b ∧
      signBit σ v (a x) = !triple τ u (a x) (a y) ∧ target σ v ≠ target σ w ∧
      n.v v q = n.v w q ∧ ∀ t ∈ n.X, t ≠ y → n.v v t = n.v w t := by
  obtain ⟨v,w,hv,hw,eq,bit,neq,rest⟩ := h.cmp.sensitive hm.direct h.length
  have same (t) (ht : t ∈ n.X) (he : t ≠ y) : n.v v t = n.v w t := by
    apply (h.reads _ ht).2.agree hv hw
    exact rest _ (h.read_real (List.mem_map_of_mem ht))
      (fun e => h.unread hm (List.mem_map.mpr ⟨_,ht,e⟩)) (fun e => he
        (h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) ht (h.before hm.right).1 e))
  have ne := h.outside hm.direct.swap (h.before hm.right).1
  refine ⟨_,_,hv,hw,eq,bit,neq,?_,same⟩
  exact h.signal.agree hv hw (by rw [same _ h.left ne.1.symm,same _ h.right ne.2.1.symm])

theorem contact (hm : Mounted τ k a u x y) : Contact (n.turn q r) q x := by
  apply Classical.byContradiction
  intro nc
  obtain ⟨g,hg,hc,gx,gy⟩ := hm.shared
  obtain ⟨mg,_,dy⟩ := h.old_gate hm hg gx gy
  obtain ⟨t,ht,hc',hit,eq⟩ := h.direct (h.before hm.left).1 mg hc gx nc
  obtain ⟨v,w,hv,hw,_,bit,neq,qeq,unchanged⟩ := h.moved hm
  have ch := h.trace.routed_change h.run h.diff h.zero (h.old.symm ▸ (h.before hm.right).1)
    dy mg gy hv hw qeq (fun l hl => unchanged _ (h.old ▸ hl)) neq
  change n.v v g.dst ≠ n.v w g.dst at ch
  rw [← eq] at ch
  obtain ⟨d,hblock⟩ := Box.blocked_value (h.fit.run.sound _ ht) hc' hit
  obtain ⟨R,hh⟩ := hm.direct.rel.remainder
  have rd : DirectRead τ k a R u x y := ⟨h.eq,by have := h.cmp.price;have := h.big;omega,
    h.later,hm.left,hm.right,hm.direct,hh⟩
  have ne : n.v v x ≠ d := by
    intro e
    exact ch (hblock.eq ⟨hv,e⟩ ⟨hw,(unchanged _ (h.before hm.left).1 rd.ne).symm.trans e⟩)
  apply rd.transmits hg gx
  rw [Net.port,h.total,← eq]
  apply hblock.restrict
  rintro s ⟨hs,es⟩
  refine ⟨h.cmp.sub.dom _ hs,?_⟩
  have e : v (a x) ≠ s (a x) := by
    intro eh
    have hh := (signBit_eq σ (a x)).mpr eh
    rw [bit] at hh
    have es' : signBit σ s (a x) = triple τ u (a x) (a y) := by
      simpa only [signBit,xorDir,h.cmp.sign hm.direct (by simp : a x ∈ [u,a x,a y])] using es
    rw [es'] at hh
    simp at hh
  have e' : n.v v x ≠ n.v s x := fun e' =>
    e ((h.reads _ (h.before hm.left).1).2.symm.agree hv (h.cmp.sub.dom _ hs) e')
  exact (Bool.eq_not_of_ne e'.symm).trans (Bool.eq_not_of_ne ne.symm).symm

end PairTrace

#print axioms PairTrace.contact
end KnuthNet
