import KnuthConjecture.Network.SoloTail

set_option autoImplicit false

/-! # The blocking sign of a primary with a private partner -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


theorem GateSlice.free_after (h : GateSlice σ τ n m l k a q g p b f)
    (main : MainCase σ n a) : TriangleFree τ := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,_,_,hr⟩ := exists_triple h.slice.clean hn
  obtain ⟨u,i,j,hm,_⟩ := (h.eq.classify hn).2 _ (hr.real _ List.mem_cons_self) hr.not_isolated
  obtain ⟨t,ht,tc,ti,tj,_⟩ := h.pair hm
  obtain ⟨_,_,_,_,ex,_,free⟩ := main.paired (h.old hm.left).1 (h.old hm.right).1
    (fun e => hm.direct.mobile.distinct.2.2 (congrArg _ e)) ht tc ti tj
  obtain ⟨z,hz,zi,other⟩ := (ex.sign free).flip
  have hd := hm.direct
  have eq := h.face.frequency (h.face.old _ hd.rel.pair.left) (h.face.old _ hd.rel.pair.right)
    (h.face.old _ (hd.rel.real _ List.mem_cons_self))
    (fun _ hz => hd.rel.pair.dir (coordinateEvaluation_boolLinear _) hz) hz
  have vj := other _ (h.face.old _ hd.rel.pair.right) hd.mobile.distinct.2.2.symm
  have vu := other _ (h.face.old _ (hd.rel.real _ List.mem_cons_self)) hd.mobile.distinct.1.symm
  have vb := other _ h.prim.real (h.face.outside hd.rel.pair.left).symm
  simp [input11,zi,vj,vu,vb] at eq

theorem GateSlice.sign_of_block (h : GateSlice σ τ n m l k a q g p b f)
    (main : MainCase σ n a) : BlockingSign σ (a q) (xor (σ.sign (a q)) b) := by
  have hb : Balanced τ := by
    apply Classical.byContradiction
    intro hn
    have := h.slice.price
    have := main.big
    have := h.eq.price
    have bound := main.below.sharp τ h.slice.clean (Nat.le_of_eq h.slice.rank)
      (by omega) (h.free_after main) hn k (h.eq.opt.fit h.face.sub.inst)
    omega
  obtain ⟨z,hz,hf⟩ := balanced_flip h.face.sub.inst hb
  obtain ⟨hz',eq⟩ := h.slice.cut.shift.mp hz
  refine ⟨h.prim.real,?_,_,hz',eq,fun t ht hn => hf t ((h.slice.real t).mpr ⟨ht,hn⟩)⟩
  have hc : bias τ % 3 = (bias σ + wt37 σ.sign (a q) * signZ b) % 3 := by
    rw [h.chart]
    exact primary_coefficient h.fit.inst h.prim.real h.prim.pivot h.prim.odd b
  have : bias τ % 3 = 0 := hb.1
  cases b <;> cases hs : σ.sign (a q) <;> simp [wt37,hs,signZ] at hc ⊢ <;> omega

namespace MainCase
variable (h : MainCase σ n a)
include h

theorem primary_block (hq : q ∈ n.X) (hg : g ∈ n.G) (hc : g.conj = true)
    (gq : g.reads q) (tight : n.d q = 2 ∨ ∃ e, g.reads e ∧ e ≠ q ∧ (e ∈ n.X ∨ PrivateWire n e)) :
    ∃ c, BlockingSign σ (a q) c ∧
      Fixed (fun x => σ.Dom x ∧ signBit σ x (a q) = c) (n.port g.dst) := by
  by_cases hd : n.d q = 2
  · obtain ⟨_,_,_,ha⟩ := h.repeated hq hd hg hc gq
    exact ⟨_,ha.sign,ha.fixed.restrict (fun x hx => (ha.cut.cut x).mpr hx)⟩
  obtain ⟨e,he,ne,kind⟩ := tight.resolve_left hd
  rcases kind with hx | hw
  · obtain ⟨_,_,_,_,ex,hf,free⟩ := h.paired hq hx ne.symm hg hc gq he
    exact ⟨_,ex.sign free,hf.restrict (fun x hv => (ex.cut.cut x).mpr hv)⟩
  obtain ⟨m,tail⟩ := h.solo_tail hq (by have := h.degrees hq;omega) hg gq he hw
  obtain ⟨p,hp⟩ := h.reads.primary h.inst h.opt h.basic hq
  obtain ⟨b,hb⟩ := hp.blocking_side hg hc gq
  obtain ⟨_,_,_,slice⟩ := tail.slice (.inl h) hp hb
  exact ⟨_,slice.sign_of_block h,hb.restrict (fun x hv => (slice.slice.cut x).mpr hv)⟩

theorem partner_large (hb : Balanced σ) (hq : q ∈ n.X) (hg : g ∈ n.G) (hc : g.conj = true)
    (gq : g.reads q) (ge : g.reads e) (ne : e ≠ q) :
    n.d q = 1 ∧ e ∉ n.X ∧ ¬PrivateWire n e := by
  have he := h.ports hb _ hg hc _ hq gq
  refine ⟨he.1,fun hx => ne (he.2 _ hx ge),fun hw => ?_⟩
  obtain ⟨_,hs,_⟩ := h.primary_block hq hg hc gq (.inr ⟨_,ge,ne,.inr hw⟩)
  exact hs.nonzero hb.1

end MainCase
#print axioms MainCase.partner_large
end KnuthNet
