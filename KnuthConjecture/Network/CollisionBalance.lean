import KnuthConjecture.Network.OpenFace

set_option autoImplicit false

/-! # Any collision at a four-unit AND argument forces balance -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}


theorem AuxFace.comparison_balance (h : AuxFace σ n a q (xor11 i j) p)
    (hs : SupportRows n q I J) (hr : r ∈ I) (hw : 4 ≤ saving n q r)
    (ha : AndInput n q) (pair : PairAt σ (xor11 i j) i j) : Balanced σ := by
  obtain ⟨g,hg,hc,gq⟩ := ha
  have hp : q ∈ n.P := mem_ports.mpr ⟨gq.refs hg _,List.mem_append_right _ h.aux⟩
  obtain ⟨b,hb⟩ := h.light_comparison hs hr hw hp pair
  let τ := cut11 σ (xor11 i j) p b
  have hc' : Inst37 τ := (h.direct (b := b) hs hr (by omega) (by omega)).2
  have face := Face.cut h.inst h.free h.linear h.pivot h.odd hc'
  have ht := h.fit.sub (h.sub b)
  obtain ⟨T,S,Q,hm,hcst⟩ := ht.run.lin.pivot_move h.basic.normal ht.run.holds
    h.aux (h.fixed b) hs.perm hs.iso hr
  change cost _ _ _ _ + saving n q r = n.linearCost at hcst
  have := h.big
  have := h.rank b
  change phi11 σ - phi11 τ = 4 at hb
  obtain ⟨m,d,f,sh,_,fee,zero,mark,clear⟩ := h.shadow (τ := τ) face.sub hc' (by omega)
    (by change τ.Fp.length + 1 = σ.Fp.length at this;omega) (by intro;omega) hm (by unfold bill;omega)
  have oface : OpenFace σ τ n a q (xor11 i j) p b m d f :=
    ⟨sh,h,rfl,face,zero,mark,clear⟩
  have pr : phi11 τ = phi11 σ - 4 := by omega
  have diff := pair.pivot h.pivot h.odd
  have and' : AndInput n q := ⟨_,hg,hc,gq⟩
  by_cases hj : j ∈ τ.Re
  · have swap : xor11 j i = xor11 i j := by funext x;exact Bool.xor_comm _ _
    apply oface.balanced (e := j) (c := i) _ fee (h.colliding pair) and'
    refine ⟨by rw [swap];exact face,pair.right,pair.left,h.pivot,diff.symm,by rw [swap],pr,?_⟩
    intro hi
    exact pair.ne h.pivot h.odd ((same_of_col face.sub.inst (pair.equal h.pivot h.odd)).name
      face.sub.inst (hc'.normal.realSub _ hi) (hc'.normal.realSub _ hj))
  exact oface.balanced (e := i) (c := j)
    ⟨face,pair.left,pair.right,h.pivot,diff,rfl,pr,hj⟩ fee (h.colliding pair) and'

theorem MainCase.collision_balance (h : MainCase σ n a) (hs : SupportRows n q I J)
    (hr : r ∈ I) (hw : 4 ≤ saving n q r) (ha : AndInput n q) (sum : Colliding σ n q) :
    Balanced σ := by
  obtain ⟨_,_,_,hf,pr⟩ := h.comparison_form hs.aux sum
  exact hf.comparison_balance hs hr hw ha pr

#print axioms MainCase.collision_balance
end KnuthNet
