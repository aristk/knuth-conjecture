import KnuthConjecture.Network.LinearPrice

set_option autoImplicit false

/-! # The two prices of fixing an auxiliary signal -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

structure AuxFace (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) : Prop extends MainCase σ n a where
  aux : q ∈ n.Y
  linear : BoolLinearForm t
  value : Same σ.Dom (n.port q) t
  pivot : p ∈ σ.Fp
  odd : t (σ.dir p) = true

theorem MainCase.aux_face (h : MainCase σ n a) (hq : q ∈ n.Y) :
    ∃ t p, AuxFace σ n a q t p := by
  obtain ⟨t,hl,hs⟩ := h.opt.affine q (List.mem_append_right _ hq)
  have hv := h.opt.aux_varies (nonconstant h.inst (by have := h.big; omega)) h.basic hq
  obtain ⟨p,hp,ho⟩ := affine_pivot hl (fun e => hv (hs.fixed e))
  exact ⟨_,_,h,hq,hl,hs,hp,ho⟩

namespace AuxFace
variable (h : AuxFace σ n a q t p)
include h

theorem sub (b) : Sub σ (cut11 σ t p b) := X11.netCutSub h.fit.inst h.linear h.pivot h.odd b

theorem rank (b) : (cut11 σ t p b).Fp.length + 1 = σ.Fp.length := cut_dim11 _ h.pivot b

theorem fixed (b) : Fixed (cut11 σ t p b).Dom (n.port q) :=
  (h.value.restrict (h.sub b).dom).fixed
    ⟨b,fun x hx => ((cut_dom11 h.fit.inst h.linear h.pivot h.odd b x).mp hx).2⟩

theorem direct (hs : SupportRows n q I J) (hr : r ∈ I)
    (hc : cost11 σ t p b ≤ 6) (he : cost11 σ t p b ≤ saving n q r) :
    (saving n q r : Int) = cost11 σ t p b ∧ Inst37 (cut11 σ t p b) := by
  have ht := h.fit.sub (h.sub b)
  obtain ⟨T,S,Q,hm,hc'⟩ := ht.run.lin.pivot_move h.basic.normal ht.run.holds
    h.aux (h.fixed b) hs.perm hs.iso hr
  change cost _ _ _ _ + saving n q r = n.linearCost at hc'
  have := h.big
  have := h.rank b
  unfold cost11 at hc he ⊢
  obtain ⟨eq,hi,_⟩ := h.exact_move (h.sub b) hm (by omega) (by omega)
    (by unfold bill; omega)
  unfold bill at eq
  exact ⟨by omega,hi⟩

theorem both (hs : SupportRows n q I J) (hr : r ∈ I) (he : 6 ≤ saving n q r) (b) :
    saving n q r = 6 ∧ cost11 σ t p b = 6 ∧ Inst37 (cut11 σ t p b) := by
  have le (d) : 6 ≤ cost11 σ t p d := by
    apply Int.le_of_not_gt
    intro low
    have := (h.direct hs hr (b := d) (by omega) (by omega)).1
    omega
  have := cost_avg11 h.fit.inst t h.pivot b
  have := le b
  have := le (!b)
  obtain ⟨eq,hi⟩ := h.direct hs hr (b := b) (by omega) (by omega)
  exact ⟨by omega,by omega,hi⟩

end AuxFace

theorem MainCase.six_bound (h : MainCase σ n a) (hs : SupportRows n q I J) (hr : r ∈ I) :
    saving n q r ≤ 6 := by
  obtain ⟨_,_,hf⟩ := h.aux_face hs.aux
  by_cases he : 6 ≤ saving n q r
  · exact Nat.le_of_eq (hf.both hs hr he false).1
  omega

#print axioms MainCase.six_bound
end KnuthNet
