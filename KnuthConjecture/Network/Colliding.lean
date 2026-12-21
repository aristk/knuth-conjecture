import KnuthConjecture.Network.CrossedPrice

set_option autoImplicit false

/-! # A collision with an AND port is private -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}


def Colliding (σ : State145) (n : Net) (q : Nat) : Prop :=
  ∃ i ∈ σ.Re, ∃ j ∈ σ.Re, Same σ.Dom (n.port q) (xor11 i j)

theorem AuxFace.colliding (h : AuxFace σ n a q t p) (pair : PairAt σ t i j) :
    Colliding σ n q := ⟨_,pair.left,_,pair.right,h.value.trans (pair.form h.linear)⟩

theorem MainCase.comparison_form (h : MainCase σ n a) (hq : q ∈ n.Y)
    (sum : Colliding σ n q) : ∃ i j p, AuxFace σ n a q (xor11 i j) p ∧
      PairAt σ (xor11 i j) i j := by
  obtain ⟨i,hi,j,hj,he⟩ := sum
  have hv := h.opt.aux_varies (nonconstant h.inst (by have := h.big;omega)) h.basic hq
  have hl : BoolLinearForm (xor11 i j) := boolLinear_pair114 _ _
  obtain ⟨p,hp,ho⟩ := affine_pivot hl (fun e => hv (he.fixed e))
  exact ⟨_,_,_,⟨h,hq,hl,he,hp,ho⟩,hi,hj,fun _ _ => rfl⟩

theorem MainCase.no_branch_sum (h : MainCase σ n a) (hq : q ∈ n.Y) (hd : 3 ≤ n.d q)
    (ha : AndInput n q) (sum : Colliding σ n q) : False := by
  obtain ⟨g,hg,hc,he⟩ := ha
  obtain ⟨m,hm,pk,_,_,and',mv,keep⟩ := h.pack_keep
  obtain ⟨hy,deg⟩ := keep _ hq hd
  have port : q ∈ m.P :=
    mem_ports.mpr ⟨he.refs ((and'.mem hc).mpr hg) _,List.mem_append_right _ hy⟩
  have sum' : Colliding σ m q := by
    unfold Colliding Net.port at *
    rw [mv]
    exact sum
  obtain ⟨_,_,_,hf,pr⟩ := hm.comparison_form hy sum'
  exact hf.no_collision pk (by omega) port pr

theorem MainCase.private_end (h : MainCase σ n a) (hq : q ∈ n.Y) (hp : q ∈ n.P)
    (hd : n.d q ≤ 2) : ∃ r, PrivateEnd n q r := by
  have hr := h.fit.run.lin.square.det.mem hq
  obtain ⟨r,he,hm⟩ := List.mem_flatten.mp hr
  have := List.count_pos_iff.mpr hr
  have := List.count_pos_iff.mpr hp
  rw [Net.d,Net.L,List.count_append] at hd
  exact ⟨_,hq,he,hm,by omega,by omega⟩

theorem MainCase.private_sum (h : MainCase σ n a) (hq : q ∈ n.Y)
    (ha : AndInput n q) (sum : Colliding σ n q) : ∃ r, PrivateEnd n q r := by
  obtain ⟨g,hg,hc,he⟩ := ha
  exact h.private_end hq (mem_ports.mpr ⟨he.refs hg _,List.mem_append_right _ hq⟩)
    (Nat.le_of_not_gt (fun hd => h.no_branch_sum hq hd ⟨g,hg,hc,he⟩ sum))

theorem AuxFace.light_comparison (h : AuxFace σ n a q (xor11 i j) p)
    (hs : SupportRows n q I J) (hr : r ∈ I) (hw : 4 ≤ saving n q r)
    (hp : q ∈ n.P) (pair : PairAt σ (xor11 i j) i j) :
    ∃ b, cost11 σ (xor11 i j) p b = 4 := by
  apply Classical.byContradiction
  intro hn
  have low (b) : 6 ≤ cost11 σ (xor11 i j) p b := by
    have := (h.prices hs hr (by omega) b).1
    have := cost_even11 σ (xor11 i j) p b
    have ne : cost11 σ (xor11 i j) p b ≠ 4 := fun e => hn ⟨_,e⟩
    omega
  have both (b) : cost11 σ (xor11 i j) p b = 6 := by
    have := low b
    have := low (!b)
    have := cost_avg11 h.fit.inst (xor11 i j) h.pivot b
    omega
  obtain ⟨_,_,_,_,_,hc⟩ := h.crossed hs hr (.inl hw) hp pair both
  exact hc.impossible

end KnuthNet
