import KnuthConjecture.Network.ComparisonRelays

set_option autoImplicit false

/-! # Two contacts consume every remaining use of a comparison -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

theorem RowPair.solvent (h : RowPair σ n a q i j r p) :
    Solvent (n.turn q r).Y (n.turn q r).R (n.turn q r).P := by
  intro t ht
  change 2 ≤ (n.turn q r).d t
  obtain ⟨nt,ht⟩ := (List.nodup_append.mp h.fit.run.lin.names).2.1.mem_erase_iff.mp ht
  have hn : t ∉ r := by
    intro he
    have := h.row.mem_iff.mp he
    simp [nt,Ne.symm (h.fit.run.lin.sep h.left ht),Ne.symm (h.fit.run.lin.sep h.right ht)] at this
  have hd : 2 ≤ n.d t := h.basic.normal.paid _ ht
  rwa [h.turn.count (List.mem_append_right _ ht),List.count_eq_zero.mpr hn,Nat.zero_add] at hd

theorem BranchRow.twice (h : BranchRow σ n a q i j r p) : (n.turn q r).d q = 2 := by
  have := h.turn.one h.basic q (List.mem_append_right _ h.turn.aux) h.qr
  have := h.three
  omega

namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem once (hm : Mounted τ k a u x y) : (n.turn q r).d x = 1 := by
  have hx := (h.before hm.left).1
  obtain ⟨xi,xj,xq⟩ := h.outside hm.direct hx
  have hn : x ∉ r := by simp [h.row.mem_iff,xq,xi,xj]
  have low := (h.degrees hx).1
  rw [h.turn.count (List.mem_append_left _ hx),List.count_eq_zero.mpr hn,Nat.zero_add] at low
  obtain ⟨t,ht,he⟩ := h.cmp.clean.normal.nonzero _
    (h.cmp.clean.normal.realSub _ hm.direct.rel.pair.left)
  obtain ⟨d,hc⟩ := hm.direct.side h.cmp.clean ht he
  let ρ := cut11 τ (input11 (a x)) t d
  have hs : Sub τ ρ := X11.netCutSub h.cmp.sub.inst (coordinateEvaluation_boolLinear _) ht he _
  have rank : ρ.Fp.length + 1 = τ.Fp.length := cut_dim11 _ ht d
  change phi11 τ - phi11 ρ ≤ 2 at hc
  have := h.cmp.price
  have := h.cmp.rank
  have := h.big
  have := h.price
  have sub := sub_trans h.cmp.sub hs
  have ht' := h.fit.sub sub
  have no := varies_large hs.inst (by omega)
  have fixed (l) (hl : l ∈ [q,x]) : Fixed ρ.Dom ((n.turn q r).port l) := by
    change Fixed ρ.Dom (n.port l)
    simp at hl
    rcases hl with e | e <;> subst l
    · have hq : Fixed τ.Dom (n.port q) := by rw [h.cmp.chart];exact h.fixed b
      exact hq.restrict hs.dom
    exact ((h.reads _ hx).2.restrict sub.dom).fixed
      ⟨d,fun _ e => ((cut_dom11 h.cmp.sub.inst (coordinateEvaluation_boolLinear _) ht he d _).mp e).2⟩
  obtain ⟨l,hr,hl,hv,fee⟩ := (h.turn.run ht'.run).clear_inputs h.basic.live h.solvent no
    (by simp [Net.turn,hx]) (by simp [xq.symm]) fixed
  have values : l.v = n.v := hv
  have mem (w) (hw : w ∈ n.X) (he : x ≠ w) : w ∈ l.X := by
    rw [hl]
    exact mem_omit.mpr ⟨List.mem_cons_of_mem _ hw,by simp [h.fit.run.lin.sep hw h.turn.aux,he.symm]⟩
  have same : Same τ.Dom (n.port i) (n.port j) := by rw [h.cmp.chart];exact h.clash b
  obtain ⟨w,run,id,_⟩ := hr.identify_full (mem _ h.left xi) (mem _ h.right xj)
    h.ne (by rw [Net.port,Net.port,values];exact same.symm.restrict hs.dom) no
  have fit : Fit ρ w := by
    refine ⟨hs.inst,run,?_⟩
    intro t ht
    rw [id.inputs] at ht
    have hm := List.mem_of_mem_erase ht
    rw [hl] at hm
    obtain ⟨htx,htn⟩ := mem_omit.mp hm
    rw [id.values,values]
    exact ht'.atoms _ ((List.mem_cons.mp htx).resolve_left fun e => htn (by simp [e]))
  have := h.lowerIH.large fit (by omega) (by omega)
  have := id.price
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    List.length_cons,List.length_nil,h.turn_price,h.twice] at fee
  omega

theorem both (hm : Mounted τ k a u x y) : TwoContacts (n.turn q r) q x y := by
  have hx := (h.before hm.left).1
  have hy := (h.before hm.right).1
  have ne : x ≠ y := fun e => hm.direct.mobile.distinct.2.2 (congrArg a e)
  exact ⟨by simp [Net.turn,hx,hy],by simp [ne,Ne.symm (h.fit.run.lin.sep hx h.turn.aux),
    Ne.symm (h.fit.run.lin.sep hy h.turn.aux)],h.contact hm,h.contact hm.swap,h.twice,
    h.once hm,h.once hm.swap⟩

end PairTrace

#print axioms PairTrace.both
end KnuthNet
