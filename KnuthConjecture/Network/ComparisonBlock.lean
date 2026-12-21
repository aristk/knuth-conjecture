import KnuthConjecture.Network.ComparisonDegrees

set_option autoImplicit false

/-! # No blocking conjunction at a comparison with a triangle -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

theorem RowPair.output (h : RowPair σ n a q i j r p) :
    Same σ.Dom (n.port q) (xor11 (a i) (a j)) :=
  h.signal.trans ((h.reads _ h.left).2.xor (h.reads _ h.right).2)

namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem blocks (hg : g ∈ n.G) (ha : g.conj = true) (hq : g.reads q) :
    Fixed (fun v => σ.Dom v ∧ xor11 (a i) (a j) v = !b) (n.port g.dst) := by
  obtain ⟨d,hb⟩ := Box.blocked_value (h.fit.run.sound _ hg) ha hq
  have ne : n.v τ.x0 q ≠ d := by
    intro he
    apply h.trace.no_fix h.run.chain h.apart h.zero
      (h.turn.names.mem_iff.mp (List.mem_append_right _ h.turn.aux)) hg hq List.mem_cons_self
    apply hb.restrict
    intro v hv
    have eq : Fixed τ.Dom (n.port q) := by rw [h.cmp.chart];exact h.fixed b
    exact ⟨h.cmp.sub.dom _ hv,(eq.eq hv (base τ)).trans he⟩
  apply hb.restrict
  rintro v ⟨hv,he⟩
  refine ⟨hv,?_⟩
  have hn : n.v v q ≠ n.v τ.x0 q := by
    intro eq
    have hh := h.toRowPair.output.symm.agree hv (h.cmp.sub.dom _ (base τ)) eq
    rw [he,((h.cmp.dom _).mp (base τ)).2] at hh
    simp at hh
  exact (Bool.eq_not_of_ne hn).trans (Bool.eq_not_of_ne ne.symm).symm

theorem transmits (hm : Mounted τ k a u x y) (hg : g ∈ n.G) (hq : g.reads q) (hx : g.reads x) :
    g.conj = false := by
  apply Bool.eq_false_iff.mpr
  intro ha
  obtain ⟨v,w,hv,hw,eq,_,neq,qeq,rest⟩ := h.moved hm.swap
  have hw' : xor11 (a i) (a j) w = !b := (h.toRowPair.output.symm.agree hw hv qeq.symm).trans eq
  have blocked := (h.blocks hg ha hq).eq ⟨hv,eq⟩ ⟨hw,hw'⟩
  have hn := h.outside hm.direct (h.before hm.left).1
  have hd : n.d x = 1 := by
    have nc : x ∉ r := by simp [h.row.mem_iff,hn.1,hn.2.1,hn.2.2]
    rw [h.turn.count (List.mem_append_left _ (h.before hm.left).1),
      List.count_eq_zero.mpr nc,Nat.zero_add,h.once hm]
  obtain ⟨nr,sole⟩ := Net.private_reader (h.before hm.left).1 hd hg hx
  have keep := h.fit.run.other_wires (h.before hm.left).1 nr hv hw rest
  apply sole.change sole h.fit.run.chain h.fit.run.sound hv hw _
    (fun e => neq (h.fit.run.result.agree hv hw e)) blocked
  exact fun t ht he => .inl (Classical.byContradiction fun n => he (keep _ ht n))

theorem linear (hm : Mounted τ k a u x y) (hg : g ∈ n.G) (hq : g.reads q) :
    g.conj = false := by
  have mem : [g.a,g.b] ∈ (n.turn q r).groups := List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨_,hg,rfl⟩))
  have hr := (h.both hm).groups h.run _ mem
  have pos := List.count_pos_iff.mpr (by simpa [Box.reads] using hq : q ∈ [g.a,g.b])
  by_cases hx : x ∈ [g.a,g.b]
  · exact h.transmits hm hg hq (by simpa [Box.reads] using hx)
  have := List.count_eq_zero.mpr hx
  have hy : y ∈ [g.a,g.b] := List.count_pos_iff.mp (by omega)
  exact h.transmits hm.swap hg hq (by simpa [Box.reads] using hy)

end PairTrace

#print axioms PairTrace.linear
end KnuthNet
