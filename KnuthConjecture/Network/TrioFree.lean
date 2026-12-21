import KnuthConjecture.Network.TrioSignal

set_option autoImplicit false

/-! # Excluding every triangle in the projection -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


namespace TrioProjection
variable (h : TrioProjection σ τ ρ n a q i j u r t b m k l f)
include h

theorem tested (hm : Mounted ρ l a w y₁ y₂)
    (hg : g ∈ k.G) (gi : g.reads y₁) (gj : g.reads y₂)
    (ha : A ∈ m.G) (hc : A.conj = true) (ae : A.reads e) (ac : A.reads c)
    (ne : e ≠ c) (ad : A.dst = g.dst) (he : ArmSource m u y₁ e) (hs : ArmSource m u y₂ c)
    (tx : PairTrial τ w (a y₁) (a y₂) x) (ty : PairTrial τ w (a y₁) (a y₂) y) :
    m.v x e = m.v y e ∧ Driven τ.Dom m u e x ∧ Driven τ.Dom m u e y := by
  obtain ⟨b,hb⟩ := Box.blocked_value (h.res.run.sound _ ha) hc ae
  have act {x} (test : PairTrial τ w (a y₁) (a y₂) x) :
      m.v x e ≠ b ∧ Driven τ.Dom m u e x := by
    obtain ⟨z,hz,_,eq,diff⟩ := h.trial_change hm.swap hg gj test.swap he
    obtain ⟨v,hv,same,vc,vne⟩ := h.trial_change hm hg gi test hs
    rw [← ad] at diff vne
    refine ⟨Driven.not_blocked (n := m) ⟨_,hz,eq,diff⟩ test.dom hb,_,hv,same,?_⟩
    obtain ⟨_,_,_,hp⟩ := Box.and_phases (h.res.run.sound _ ha) hc ae ac ne
    intro eq
    exact vne (by rw [hp x test.dom,hp v hv,eq,vc])
  exact ⟨(Bool.eq_not_of_ne (act tx).1).trans (Bool.eq_not_of_ne (act ty).1).symm,
    (act tx).2,(act ty).2⟩

theorem impossible (hm : Mounted ρ l a w y₁ y₂) : False := by
  have hh := h.mount hm
  obtain ⟨g,hg,hc,gi,gj⟩ := hh.shared
  obtain ⟨A,ha,im⟩ := List.mem_filterMap.mp (show g ∈ rewrite f m.G from h.trace.prog ▸ hg)
  obtain ⟨e,ae,ei⟩ := Box.reads.preimage im gi
  obtain ⟨c,ac,cj⟩ := Box.reads.preimage im gj
  have he := h.mark.source hh.left (h.res.run.chain.cover _ (ae.refs ha m.o)) ei
  have hs := h.mark.source hh.right (h.res.run.chain.cover _ (ac.refs ha m.o)) cj
  obtain ⟨_,_,ad,ah⟩ := Box.of_image im
  have ne : y₁ ≠ y₂ := fun e => hm.direct.mobile.distinct.2.2 (congrArg a e)
  have ec : e ≠ c := fun eq => ne (Option.some.inj (ei.symm.trans (eq.symm ▸ cj)))
  obtain ⟨x,y,tx,ty,nu,rel⟩ := h.both hm
  obtain ⟨same₁,dx,dy⟩ := h.tested hm hg gi gj ha (ah.trans hc) ae ac ec ad he hs tx ty
  obtain ⟨same₂,dx',dy'⟩ := h.tested hm.swap hg gj gi ha (ah.trans hc) ac ae ec.symm ad
    hs he tx.swap ty.swap
  have eq (v) (hv : v ∈ k.X) : m.v x v = m.v y v ↔ x (a v) = y (a v) := by
    have read := (h.res.reads _ (h.trace.marked_off hv).1).2
    exact ⟨read.symm.agree tx.dom ty.dom,read.agree tx.dom ty.dom⟩
  have iff' : x (a y₁) = y (a y₁) ↔ x (a y₂) = y (a y₂) := by
    rw [← signBit_eq τ,← signBit_eq τ (a y₂),tx.same,ty.same]
  have first : x (a y₁) = y (a y₁) := by
    rcases h.mark.at_least_one hh.left hh.right ne he hs with rfl | rfl
    · exact (eq _ hh.left).mp same₁
    exact iff'.mpr ((eq _ hh.right).mp same₂)
  have du : m.v x u ≠ m.v y u := fun e => nu
    ((h.res.reads _ (h.res.inputs.symm ▸ h.third)).2.symm.agree tx.dom ty.dom e)
  have off {v} (hv : v ∈ k.X) : u ≠ v := fun e => (h.trace.marked_off hv).2 (by simp [e])
  have ex := he.direct h.res.run (off hh.left) tx.dom ty.dom du ((eq _ hh.left).mpr first) same₁ dx dy
  have cy := hs.direct h.res.run (off hh.right) tx.dom ty.dom du ((eq _ hh.right).mpr
    (iff'.mp first)) same₂ dx' dy'
  apply h.direct hm (rel first) hg hc gi gj
  subst e c
  have eq : A = g := by
    rcases Box.inputs ae ac ne with ⟨a,b⟩ | ⟨a,b⟩ <;>
      simp [Box.image,a,b,ei,cj] at im <;> rw [← a,← b] at im <;> exact im
  exact eq ▸ ha

theorem free' : TriangleFree ρ := by
  apply Classical.byContradiction
  intro no
  obtain ⟨w,_,_,hr⟩ := exists_triple h.clean no
  obtain ⟨_,_,_,hm,_⟩ := h.locations _ (hr.real _ List.mem_cons_self) hr.not_isolated
  exact h.impossible hm

end TrioProjection
end KnuthNet
