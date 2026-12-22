import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.InnerBlock

set_option autoImplicit false

/-! # Two comparisons at a first AND have one common primary -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

variable {z w : Nat} {c : Bool}

structure Triad (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (l : Sig) (g : Box)
    (i j : Nat) (r s : Row) (K : Rows) (x y z : Nat) : Prop
    extends PaidDuo σ n a q l g i j r s K where
  center : x ∈ n.X
  left : y ∈ n.X
  right : z ∈ n.X
  first : r.Perm [i,x,y]
  second : s.Perm [j,x,z]

namespace PaidDuo
variable (h : PaidDuo σ n a q l g i j r s K)
include h


theorem shared : ∃ x ∈ n.X, x ∈ r ∧ x ∈ s := by
  obtain ⟨x,hx,y,hy,hr⟩ := h.pair
  obtain ⟨u,hu,v,hv,hs⟩ := h.swap.pair
  apply Classical.byContradiction
  intro hn
  have nr : ¬(x ∈ s ∨ y ∈ s) := fun e => e.elim
    (fun e => hn ⟨_,hx,hr.mem_iff.mpr (by simp),e⟩)
    (fun e => hn ⟨_,hy,hr.mem_iff.mpr (by simp),e⟩)
  have ns : ¬(u ∈ r ∨ v ∈ r) := fun e => e.elim
    (fun e => hn ⟨_,hu,e,hs.mem_iff.mpr (by simp)⟩)
    (fun e => hn ⟨_,hv,e,hs.mem_iff.mpr (by simp)⟩)
  apply ns
  apply (h.swap.compared hu hv hs).2.2
  exact ((h.compared hx hy hr).2.1.resolve_left (not_or.mp nr).1).resolve_left (not_or.mp nr).2

theorem order (hx : x ∈ n.X) (hr : x ∈ r) : ∃ y ∈ n.X, r.Perm [i,x,y] := by
  obtain ⟨u,hu,v,hv,hp⟩ := h.pair
  have ne := h.opt.run.lin.sep hx h.ends.left.aux
  rcases (show x = u ∨ x = v by simpa [ne] using hp.mem_iff.mp hr) with rfl | rfl
  · exact ⟨_,hv,hp⟩
  exact ⟨_,hu,hp.trans ((List.Perm.swap _ _ _).cons i)⟩

theorem triad : ∃ x y z, Triad σ n a q l g i j r s K x y z := by
  obtain ⟨x,hx,hr,hs⟩ := h.shared
  obtain ⟨y,hy,hp⟩ := h.order hx hr
  obtain ⟨z,hz,hq⟩ := h.swap.order hx hs
  exact ⟨_,_,_,h,hx,hy,hz,hp,hq⟩

theorem signal (hr : r.Perm [i,x,y]) :
    Same σ.Dom (n.port i) (fun u => xor (n.v u x) (n.v u y)) := by
  have he := h.opt.run.holds _ h.ends.left.row
  rw [show par n.v r = par n.v [i,x,y] from funext (fun z => par_perm hr (n.v z))] at he
  change Fixed σ.Dom (fun z => xor (n.v z i) (xor (n.v z x) (xor (n.v z y) false))) at he
  simp only [Bool.xor_false] at he
  exact he

theorem signed (hx : x ∈ n.X) (hy : y ∈ n.X) (hr : r.Perm [i,x,y])
    (hd : ∃ e, ∀ w, σ.Dom w → xor c (n.v w i) = false → n.v w g.dst = e) :
    ∀ w, σ.Dom w → xor c (n.v w i) = (signBit σ w (a x) == signBit σ w (a y)) := by
  have nx := h.ordinary h.external h.ends.left.row (hr.mem_iff.mpr (by simp)) hx
  have ny := h.ordinary h.external h.ends.left.row (hr.mem_iff.mpr (by simp)) hy
  have val : Same σ.Dom (n.port i) (xor11 (a x) (a y)) :=
    (h.signal hr).trans ((h.reads _ nx).2.xor (h.reads _ ny).2)
  have lin := boolLinear_pair114 (a x) (a y)
  obtain ⟨p,hp,ho⟩ := affine_pivot lin (fun e => h.opt.aux_varies h.varies h.basic h.ends.left.aux (val.fixed e))
  obtain ⟨d,hv⟩ := val.phase
  let b := xor c d
  let τ := cut11 σ (xor11 (a x) (a y)) p b
  have off (w) (hw : τ.Dom w) : σ.Dom w ∧ xor c (n.v w i) = false := by
    obtain ⟨hs,he⟩ := (cut_dom11 h.grant.inst lin hp ho b w).mp hw
    refine ⟨hs,?_⟩
    change xor c (n.port i w) = _
    rw [hv w hs,xor11,he]
    rw [← Bool.xor_assoc];exact Bool.xor_self _
  obtain ⟨e,he⟩ := hd
  have cut : AndFace σ n g i (xor11 (a x) (a y)) p b :=
    ⟨h.grant.inst,h.ends.gate,h.ends.one,lin,val,hp,ho,⟨e,fun w hw => he w (off w hw).1 (off w hw).2⟩⟩
  obtain ⟨_,_,rows⟩ := h.opt.run.support h.ends.left.aux
  obtain ⟨_,_,pair,canc⟩ := (PrivateFace.mk h cut rows).comparison hx hy hr
  have ne := (pair.cancels h.inst hp ho (base τ)).mp canc
  have h0 := (off _ (base τ)).2
  intro w hw
  change xor c (n.port i w) = _
  change xor c (n.port i τ.x0) = _ at h0
  rw [hv w hw]
  rw [hv _ (off _ (base τ)).1] at h0
  have rule : ∀ (c d x y x' y' u v : Bool), xor c (xor d (xor x y)) = false →
      xor u x ≠ xor v y → xor c (xor d (xor x' y')) = (xor u x' == xor v y') := by
    intro c d x y x' y' u v hz diff
    rw [← Bool.xor_assoc] at hz ⊢
    have ne' : xor x y ≠ xor u v := fun h => diff ((xor_balance _ _ _ _).mp h)
    rw [bxor_false145 hz, Bool.eq_not_of_ne ne', Bool.not_xor,xor_exchange,
      xor_test]
  exact rule c d _ _ _ _ _ _ h0 ne

end PaidDuo

namespace Triad
variable (h : Triad σ n a q l g i j r s K x y z)
include h

theorem swap : Triad σ n a q l g j i s r K x z y :=
  ⟨h.toPaidDuo.swap,h.center,h.right,h.left,h.second,h.first⟩

theorem names : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have l := h.first.nodup_iff.mp (h.basic.normal.distinct _ h.ends.left.row)
  have r := h.second.nodup_iff.mp (h.basic.normal.distinct _ h.ends.right.row)
  simp at l r
  exact ⟨l.2,r.2,fun e => l.2 (h.no_two
    (h.first.mem_iff.mpr (by simp)) (h.first.mem_iff.mpr (by simp))
    (h.second.mem_iff.mpr (by simp)) (h.second.mem_iff.mpr (by simp [e])))⟩

theorem cx : x ∈ n.X.erase q :=
  h.ordinary h.external h.ends.left.row (h.first.mem_iff.mpr (by simp)) h.center

theorem ly : y ∈ n.X.erase q :=
  h.ordinary h.external h.ends.left.row (h.first.mem_iff.mpr (by simp)) h.left

theorem center_used : n.d x = 2 ∧ x ∉ Duo.rest n i j K := by
  have := h.ends.count h.opt.run h.center
  have := h.degree h.cx
  have := List.count_pos_iff.mpr (show x ∈ r from h.first.mem_iff.mpr (by simp))
  have := List.count_pos_iff.mpr (show x ∈ s from h.second.mem_iff.mpr (by simp))
  exact ⟨by omega,List.count_eq_zero.mp (by omega)⟩

#print axioms names
end Triad
end KnuthNet
