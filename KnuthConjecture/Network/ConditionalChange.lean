import KnuthConjecture.Network.PassCount

set_option autoImplicit false

/-! # Sensitivity at an accepting point and a free choice at a selector -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {η : State145} {f : Wiring} {g A B C : Box} {u w c d e : Nat} {s : Row} {K : Rows} {W : List Nat}

variable {l v w' : Nat} {T J : Box}

namespace Conditional
variable (h : Conditional σ ρ n a W u i j q e d g r s K)
include h

theorem change (hx : ρ.Dom x) (ht : target ρ x = true) :
    ∃ y, σ.Dom y ∧ target σ y = false ∧ ∀ l ∈ omitNames [i,j] n.X, n.v x l = n.v y l := by
  obtain ⟨_,hm⟩ := h.mobile
  obtain ⟨z,hz⟩ := hm.left
  have hy := dom_translate (h.sub x hx) hz.shift
  have eq := ((h.equal.dom _).mp hx).2.1
  refine ⟨_,hy,hz.reject h.inst hm.real.2.1 hm.real.1 hm.distinct.1 eq
    ((h.equal.answer _ hx).symm.trans ht),?_⟩
  intro l hl
  obtain ⟨old,ne⟩ := mem_omit.mp hl
  have li : a l ≠ a i := fun e => ne (by simp [h.reads.injective h.opt
    (nonconstant h.inst (by have := h.big; omega)) old h.first.input e])
  have lu : a l ≠ u := fun e => h.unread (List.mem_map.mpr ⟨_,old,e⟩)
  apply (h.reads _ old).2.agree (h.sub x hx) hy
  simp [coord,xorDir,hz.rest _ (h.read_real (List.mem_map_of_mem old)) li lu]

end Conditional

theorem VisibleSelector.accepted (sel : VisibleSelector ρ k a v c l w w' A B)
    (he : Equality ρ k a) :
    ∃ x y, ρ.Dom x ∧ ρ.Dom y ∧ target ρ x = true ∧ target ρ y = true ∧
      k.v x c ≠ k.v y c ∧ k.v x w' ≠ k.v y w' ∧
      ∀ t ∈ k.X, t ≠ c → k.v x t = k.v y t := by
  obtain ⟨p,hp,hacc⟩ := (accepts_point he.fit.inst).mp he.inst.accepting
  let d := sides ρ p (a l) (a w) (a c)
  obtain ⟨x,hx,xl,xw,xc,ox⟩ := sel.group.choose he.inst hp d d false
  obtain ⟨y,hy,yl,yw,yc,oy⟩ := sel.group.choose he.inst hp d d true
  have ans (z) (hz : ρ.Dom z) (zl : signBit ρ z (a l) = d) (zw : signBit ρ z (a w) = d)
      (oz : ∀ t ∈ ρ.Re, t ∉ [v,a l,a w,a c] → z t = p t) : target ρ z = true := by
    refine (sel.group.answer he.inst hp hz oz ?_).symm.trans hacc
    change d = major _ _ _
    rw [zl,zw]
    cases d <;> simp [major]
  have diff : k.v x c ≠ k.v y c := by
    intro eq
    have := (signBit_eq ρ (a c)).mpr ((he.reads _ sel.input).2.symm.agree hx hy eq)
    simp [xc,yc] at this
  have same (t) (ht : t ∈ k.X) (ne : t ≠ c) : k.v x t = k.v y t := by
    apply (he.reads _ ht).2.agree hx hy
    by_cases tl : a t = a l
    · exact (signBit_eq ρ (a t)).mp (by rw [tl,xl,yl])
    by_cases tw : a t = a w
    · exact (signBit_eq ρ (a t)).mp (by rw [tw,xw,yw])
    have tv : a t ≠ v := fun e => sel.unread (List.mem_map.mpr ⟨_,ht,e⟩)
    have tc : a t ≠ a c := fun e => ne (he.reads.injective he.opt
      (nonconstant he.inst (by have := he.large;omega)) ht sel.input e)
    have out : a t ∉ [v,a l,a w,a c] := by simp [tv,tl,tw,tc]
    have old := he.read_real (List.mem_map_of_mem ht)
    exact (ox _ old out).trans (oy _ old out).symm
  refine ⟨x,y,hx,hy,ans _ hx xl xw ox,ans _ hy yl yw oy,diff,?_,same⟩
  intro eq
  have hh := sel.linear.symm.agree hx hy eq
  simp [same _ sel.left sel.qi.symm,diff] at hh

end KnuthNet
