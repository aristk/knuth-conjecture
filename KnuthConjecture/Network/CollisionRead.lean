import KnuthConjecture.Network.ExtraReading

set_option autoImplicit false

/-! # Each collision at a four-unit pivot has an original reading -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

theorem _root_.KnuthChart.PairAt.form (h : PairAt σ t i j) (hl : BoolLinearForm t) :
    Same σ.Dom t (xor11 i j) := by
  apply Same.of_diff
  intro x hx y hy
  rw [← hl.map_xor]
  unfold xor11
  rw [← (boolLinear_pair114 i j).map_xor]
  exact (h.dir hl (difference_direction hx hy)).symm

namespace AuxFace
variable (h : AuxFace σ n a q t p)
include h

theorem projected (hs : SupportRows n q I J) (hr : r ∈ I) (hc : cost11 σ t p b ≤ 8) :
    ∃ m, Fit (cut11 σ t p b) m ∧ Separates (cut11 σ t p b).Dom m ∧
      m.v = n.v ∧ m.X ⊆ n.X ∧ m.price + saving n q r ≤ n.price := by
  have ht := h.fit.sub (h.sub b)
  obtain ⟨T,S,Q,hm,hc'⟩ := ht.run.lin.pivot_move h.basic.normal ht.run.holds
    h.aux (h.fixed b) hs.perm hs.iso hr
  change cost _ _ _ _ + saving n q r = n.linearCost at hc'
  have := h.big
  unfold cost11 at hc
  obtain ⟨m,_,re,hx,fee⟩ := ht.run.move h.basic (varies_large ht.inst (by omega)) hm
  refine ⟨m,ht.rebuilt re,?_,re.val,re.inputs,by omega⟩
  unfold Separates
  rw [hx,re.val]
  exact hm.determines (h.port_span.sub (h.sub b).dom)

theorem prices (hs : SupportRows n q I J) (hr : r ∈ I) (hw : 3 ≤ saving n q r) (b : Bool) :
    4 ≤ cost11 σ t p b ∧ cost11 σ t p b ≤ 8 := by
  have low (d) : 4 ≤ cost11 σ t p d := by
    apply Int.le_of_not_gt
    intro low
    have := cost_even11 σ t p d
    have := (h.direct (b := d) hs hr (by omega) (by omega)).1
    omega
  have := cost_avg11 h.fit.inst t h.pivot b
  have := low (!b)
  exact ⟨low _,by omega⟩

theorem read (hs : SupportRows n q I J) (hr : r ∈ I) (hw : 3 ≤ saving n q r)
    (pair : PairAt σ t i j) : i ∈ n.X.map a ∨ j ∈ n.X.map a := by
  obtain ⟨b,hm,hn,_,members⟩ := cancelling_phase h.inst h.pivot pair.left pair.right
    (pair.ne h.pivot h.odd) (pair.survives h.inst h.pivot h.odd) (pair.equal h.pivot h.odd)
  have hc := (h.prices hs hr hw b).2
  obtain ⟨m,fit,sep,mv,mx,fee⟩ := h.projected hs hr hc
  let k := rep145 (sect145 σ t p b) i
  have exists_read : ∃ v ∈ n.X, Same (cut11 σ t p b).Dom (n.port v) (coord k) := by
    apply Classical.byContradiction
    intro no
    obtain ⟨ρ,ho,rank,_,_,_,_,price⟩ := fit.refund_separated sep hm hn (by
      intro v hv
      rw [Net.port,mv]
      exact fun he => no ⟨_,mx hv,he⟩)
    have := h.big
    have := h.rank b
    have := h.price
    unfold cost11 at hc
    have := h.lowerIH.large ho (by omega) (by omega)
    omega
  obtain ⟨w,hw,he⟩ := h.col_read h.linear h.pivot h.odd exists_read
  have mem := (mem_cls145 (sect145 σ t p b) k w).mpr
    ⟨h.inst.normal.realSub _ (h.read_real hw),colEq_symm145 he⟩
  rcases members w mem with e|e
  · exact .inl (e ▸ hw)
  exact .inr (e ▸ hw)

theorem one_read (hd : 3 ≤ n.d q) (pair : PairAt σ t i j)
    (hi : i ∈ n.X.map a) (hj : j ∈ n.X.map a) : False := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  exact h.no_pair_sum h.aux hd hx hy (fun e => pair.ne h.pivot h.odd (congrArg _ e))
    ((h.value.trans (pair.form h.linear)).trans ((h.reads _ hx).2.xor (h.reads _ hy).2).symm)

theorem wide (hs : SupportRows n q I J) (hr : r ∈ I) (hd : 3 ≤ n.d q)
    (hw : 4 ≤ r.length) (pair : PairAt σ t i j) : False := by
  have forbid {u v} (hpair : PairAt σ t u v) (hu : u ∈ n.X.map a) : False := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    exact h.no_wide_pair (hs.pivot h.fit.run hr) (.inl hd) hw hi
      (h.inst.normal.realSub _ hpair.right) ((h.value.trans (hpair.form h.linear)).trans
        ((h.reads _ hi).2.xor (Same.refl _ (coord v))).symm)
  exact (h.read hs hr (Nat.le_trans (by omega : 3 ≤ n.d q + 1)
    (hs.full h.basic hr (by unfold rowWeight; omega))) pair).elim (forbid pair) (forbid pair.swap)

end AuxFace
end KnuthNet
